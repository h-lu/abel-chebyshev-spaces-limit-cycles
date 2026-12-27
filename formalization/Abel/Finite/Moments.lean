module

public import Abel.Finite.Base
public import Abel.Finite.Orders

/-!
# The orthogonality consequence of Hermite interpolation (Lemma 3.1)

Divide off one linear factor at a time, including when the sites coincide.
Each division adds one reciprocal factor to the positive weight. The new
highest moment is zero by construction, then the old moment identities
recover all lower ones in descending order.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace AbelChebyshev.Finite.Scale
open Arc
variable {T : ℝ} (C : Scale T)

def first (β : ℝ) (p : Arc T) (r : ℝ) : ℝ :=
  T * β + total C.ht (p * C.base r)

def moment (p w : Arc T) (k : ℕ) : ℝ :=
  total C.ht (p * w * C.profile ^ k)

def transform (p w : Arc T) (k : ℕ) (r : ℝ) : ℝ :=
  total C.ht (p * w * C.profile ^ k * C.kernel r)

theorem first_regular (β : ℝ) (p : Arc T) : AnalyticOnNhd ℝ (C.first β p) C.good :=
  fun _ hr => analyticAt_const.add
    (((total C.ht).analyticAt _).comp (analyticAt_const.mul (base_regular hr)))

theorem transform_regular (p w : Arc T) (k : ℕ) :
    AnalyticOnNhd ℝ (C.transform p w k) C.good :=
  fun _ hr => ((total C.ht).analyticAt _).comp (analyticAt_const.mul (kernel_regular hr))

variable {C} {β q r : ℝ} {p w : Arc T} {k n : ℕ}

theorem first_sub (hr : r ∈ C.good) (hq : q ∈ C.good) :
    C.first β p r - C.first β p q = (r-q) * C.transform p (C.kernel q) 0 r := by
  rw [first,first,add_sub_add_left_eq_sub,← map_sub, ← mul_sub, base_diff hr hq,
    mul_smul_comm, map_smul, smul_eq_mul,transform,pow_zero,mul_one,mul_assoc]

theorem transform_sub (hr : r ∈ C.good) (hq : q ∈ C.good) :
    C.transform p w k r - C.transform p w k q =
      (r-q) * -C.transform p (w * C.kernel q) (k+1) r := by
  rw [transform,transform,← map_sub,← mul_sub,kernel_diff hr hq,mul_smul_comm,
    map_smul,smul_eq_mul,mul_neg,map_neg, transform, pow_succ]
  congr 3
  ring

theorem moment_change (hq : q ∈ C.good) :
    C.moment p w k = C.moment p (w*C.kernel q) k +
      q * C.moment p (w*C.kernel q) (k+1) := by
  have e : p*w*C.profile^k =
      p*(w*C.kernel q)*C.profile^k + q • (p*(w*C.kernel q)*C.profile^(k+1)) := by
    calc
      _ = p*w*C.profile^k * (C.kernel q + q • (C.profile * C.kernel q)) := by
        rw [kernel_mul hq,mul_one]
      _ = _ := by
        rw [mul_add,mul_smul_comm,pow_succ]
        congr 1
        · ring
        · congr 1; ring
  unfold moment
  rw [e,map_add,map_smul,smul_eq_mul]

theorem moments_step (hq : q ∈ C.good) (h : C.transform p w k q = 0)
    (hm : ∀ i < k, C.moment p w i = 0) :
    ∀ i < k+1, C.moment p (w*C.kernel q) i = 0 := by
  intro i hi
  refine Nat.decreasingInduction (n := k)
    (motive := fun j _ => C.moment p (w*C.kernel q) j = 0) ?_ ?_ (Nat.le_of_lt_succ hi)
  · intro j hj ih
    have eq := hm j hj
    rwa [moment_change hq,ih,mul_zero,add_zero] at eq
  · have he : p*(w*C.kernel q)*C.profile^k = p*w*C.profile^k*C.kernel q := by ring
    rw [moment, he]
    exact h

theorem transform_moments (h : ManyOrders C.good (C.transform p w k) n)
    (hw : ∀ t, 0 < w t) (hm : ∀ i < k, C.moment p w i = 0) :
    ∃ v : Arc T, (∀ t, 0 < v t) ∧ ∀ i < k+n, C.moment p v i = 0 := by
  induction n generalizing w k with
  | zero => exact ⟨w,hw,hm⟩
  | succ n ih =>
    obtain ⟨q,hq,he,hnext⟩ := h.divide C.good_isOpen
    have hz : ManyOrders C.good (-(C.transform p (w*C.kernel q) (k+1))) n := by
      apply hnext _ (C.transform_regular _ _ _).neg
      intro r hr
      simpa only [he,sub_zero,Pi.neg_apply] using
        (transform_sub (w := w) (p := p) (k := k) hr hq)
    have hz' := hz.neg
    rw [neg_neg] at hz'
    have hg (t) : 0 < (w*C.kernel q) t := mul_pos (hw t) (kernel_pos hq t)
    rw [show k + n.succ = k+1+n by omega]
    exact ih hz' hg (moments_step hq he hm)

theorem orthogonal_weight (h : ManyOrders C.good (C.first β p) (n+1)) :
    ∃ w : Arc T, (∀ t, 0 < w t) ∧ ∀ i < n, C.moment p w i = 0 := by
  obtain ⟨q,hq,he,hnext⟩ := h.divide C.good_isOpen
  have hz : ManyOrders C.good (C.transform p (C.kernel q) 0) n := by
    apply hnext _ (C.transform_regular _ _ _)
    intro r hr
    simpa only [he,sub_zero] using (first_sub (β := β) (p := p) hr hq)
  simpa only [zero_add] using transform_moments hz (kernel_pos hq) (by simp)

end AbelChebyshev.Finite.Scale
end

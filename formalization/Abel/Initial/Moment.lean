module

public import Abel.Initial.Quadratic
public import Abel.Finite.Interpolate

/-!
# Full rank of the Cauchy responses on a short quadratic interval

The division argument for finite interpolation now starts with a
Cauchy transform and no free constant. It works for any quadratic
coefficient. Strict positivity is used on the interior of the support
of the directions, not on the entire time interval.
-/

@[expose] public noncomputable section
open Set Filter Polynomial
open scoped Topology Polynomial
set_option autoImplicit false
namespace AbelChebyshev.Initial.Quadratic
open Arc AbelChebyshev.Finite

variable (C : Arc 1)
def moment (p w : Arc 1) (k : ℕ) : ℝ :=
  total one_pos (p * w * σ C ^ k)

def transform (p w : Arc 1) (k : ℕ) (r : ℝ) : ℝ :=
  total one_pos (p * w * σ C ^ k * kernel C r)

theorem transform_regular (p w : Arc 1) (k : ℕ) :
    AnalyticOnNhd ℝ (transform C p w k) (domainQ C) :=
  fun _ hr => ((total one_pos).analyticAt _).comp (analyticAt_const.mul (kernel_analytic hr))

variable {C} {q r : ℝ} {p w : Arc 1} {k n : ℕ}

theorem transform_sub (hr : r ∈ (domainQ C)) (hq : q ∈ (domainQ C)) :
    transform C p w k r - transform C p w k q =
      (r-q) * -transform C p (w * kernel C q) (k+1) r := by
  rw [transform,transform,← map_sub,← mul_sub,kernel_diff hr hq,mul_smul_comm,
    map_smul,smul_eq_mul,mul_neg,map_neg, transform, pow_succ]
  congr 3
  ring

theorem moment_change (hq : q ∈ (domainQ C)) :
    moment C p w k = moment C p (w*kernel C q) k +
      q * moment C p (w*kernel C q) (k+1) := by
  have e : p*w*σ C^k =
      p*(w*kernel C q)*σ C^k + q • (p*(w*kernel C q)*σ C^(k+1)) := by
    calc
      _ = p*w*σ C^k * (kernel C q + q • (σ C * kernel C q)) := by
        rw [kernel_mul hq,mul_one]
      _ = _ := by
        rw [mul_add,mul_smul_comm,pow_succ]
        congr 1
        · ring
        · congr 1; ring
  unfold moment
  rw [e,map_add,map_smul,smul_eq_mul]

theorem moments_step (hq : q ∈ (domainQ C)) (h : transform C p w k q = 0)
    (hm : ∀ i < k, moment C p w i = 0) :
    ∀ i < k+1, moment C p (w*kernel C q) i = 0 := by
  intro i hi
  refine Nat.decreasingInduction (n := k)
    (motive := fun j _ => moment C p (w*kernel C q) j = 0) ?_ ?_ (Nat.le_of_lt_succ hi)
  · intro j hj ih
    have eq := hm j hj
    rwa [moment_change hq,ih,mul_zero,add_zero] at eq
  · have he : p*(w*kernel C q)*σ C^k = p*w*σ C^k*kernel C q := by ring
    rw [moment, he]
    exact h

theorem transform_moments (h : ManyOrders (domainQ C) (transform C p w k) n)
    (hw : ∀ t, 0 < w t) (hm : ∀ i < k, moment C p w i = 0) :
    ∃ v : Arc 1, (∀ t, 0 < v t) ∧ ∀ i < k+n, moment C p v i = 0 := by
  induction n generalizing w k with
  | zero => exact ⟨w,hw,hm⟩
  | succ n ih =>
    obtain ⟨q,hq,he,hnext⟩ := h.divide (domain_open C)
    have hz : ManyOrders (domainQ C) (-(transform C p (w*kernel C q) (k+1))) n := by
      apply hnext _ (transform_regular C _ _ _).neg
      intro r hr
      simpa only [he,sub_zero,Pi.neg_apply] using
        (transform_sub (w := w) (p := p) (k := k) hr hq)
    have hz' := hz.neg
    rw [neg_neg] at hz'
    have hg (t) : 0 < (w*kernel C q) t := mul_pos (hw t) (kernel_pos hq t)
    rw [show k + n.succ = k+1+n by omega]
    exact ih hz' hg (moments_step hq he hm)

theorem response_reg (C P : Arc 1) : AnalyticOnNhd ℝ (response C P) (domainQ C) :=
  fun _ h => ((total one_pos).analyticAt _).comp (analyticAt_const.mul (kernel_analytic h))

theorem orthogonal (h : ManyOrders (domainQ C) (response C p) n) :
    ∃ w : Arc 1, (∀ t, 0 < w t) ∧ ∀ i < n, moment C p w i = 0 := by
  have he : transform C p 1 0 = response C p := by ext; simp [transform,response]
  rw [← he] at h
  simpa using transform_moments h (fun _ => one_pos) (by simp)

abbrev liftPoly (C : Arc 1) : ℝ[X] →ₐ[ℝ] Arc 1 := aeval (σ C)

theorem lift_apply (C : Arc 1) (p : ℝ[X]) (t : Icc (0:ℝ) 1) :
    liftPoly C p t = p.eval (σ C t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial i a =>
    rw [liftPoly,aeval_monomial,ContinuousMap.mul_apply,ContinuousMap.pow_apply,eval_monomial]
    rfl

theorem integrate_polynomial (hm : ∀ i < n, moment C p w i = 0)
    {q : ℝ[X]} (hq : q.natDegree < n) : total one_pos (p*w*liftPoly C q) = 0 := by
  rw [q.as_sum_range_C_mul_X_pow' hq, map_sum, Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  unfold moment at hm
  rw [map_mul (liftPoly C), map_pow (liftPoly C), liftPoly, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,mul_smul_comm,map_smul,
    hm i (Finset.mem_range.mp hi),smul_zero]

theorem force_zero {c : ℝ} (hc : 0 < c) {v : Arc 1} (hv : ∀ t, 0 ≤ v t)
    (hv' : ∀ t : Icc (0:ℝ) 1, t.val ∈ Ioo 0 1 → 0 < v t)
    {q : ℝ[X]} (hq : q.natDegree < n)
    (h : ManyOrders (domainQ (scalar 1 (-c)))
      (response (scalar 1 (-c)) (v * liftPoly (scalar 1 (-c)) q)) n) : q = 0 := by
  obtain ⟨w,hw,hm⟩ := orthogonal h
  by_contra hn
  have hns : ¬ Ioo 0 c ⊆ {r | q.IsRoot r} := fun hsub =>
    Ioo_infinite hc ((finite_setOfPred_isRoot hn).subset hsub)
  obtain ⟨r,hr,hr'⟩ := not_subset.mp hns
  have ht : r/c ∈ Ioo (0:ℝ) 1 := ⟨div_pos hr.1 hc,(div_lt_one hc).mpr hr.2⟩
  let t : Icc (0:ℝ) 1 := ⟨_,ht.1.le,ht.2.le⟩
  have he : liftPoly (scalar 1 (-c)) q t ≠ 0 := by
    rw [lift_apply,σ_const,show t.val = r/c from rfl,mul_div_cancel₀ _ hc.ne']
    exact hr'
  have e := integrate_polynomial hm hq
  rw [show v * liftPoly (scalar 1 (-c)) q * w * liftPoly (scalar 1 (-c)) q =
      v * (liftPoly (scalar 1 (-c)) q)^2 * w by ring] at e
  apply e.symm.not_lt
  apply total_pos
  · intro t
    simp only [ContinuousMap.mul_apply,ContinuousMap.pow_apply]
    exact mul_nonneg (mul_nonneg (hv t) (sq_nonneg _)) (hw t).le
  refine ⟨t,?_⟩
  simp only [ContinuousMap.mul_apply,ContinuousMap.pow_apply]
  exact mul_pos (mul_pos (hv' t ht) (sq_pos_of_ne_zero he)) (hw t)

end AbelChebyshev.Initial.Quadratic
end

module

public import Abel.Global.Close

/-!
# Coalescing k even rows at a new positive node

The last k coordinates are chosen in the basis (z−1)^j. This makes
the model interpolation matrix triangular at the node x=1, z=x².
-/
@[expose] public noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Polynomial
set_option autoImplicit false
namespace AbelChebyshev.Unfold
open Global

variable {k m : ℕ} {c : ℝ}

def bin (j i : ℕ) := ((X-1 : ℝ[X])^j).coeff i

theorem bin_degree (j : ℕ) : ((X-1 : ℝ[X])^j).natDegree = j := by
  rw [natDegree_pow,show (X-1 : ℝ[X]).natDegree = 1 from natDegree_X_sub_C (1:ℝ),mul_one]

theorem bin_sum (j k : ℕ) (hj : j < k) (z : ℝ) :
    ∑ i : Fin k, bin j i.val * z^i.val = (z-1)^j := by
  have hn : ((X-1 : ℝ[X])^j).natDegree < k := by simpa only [bin_degree] using! hj
  have he := congrArg (eval z) (as_sum_range_C_mul_X_pow' _ hn)
  rw [eval_finsetSum] at he
  rw [Fin.sum_univ_eq_sum_range (fun i => bin j i * z^i)]
  simpa [bin] using he.symm

theorem bin_self (k : ℕ) : bin k k = 1 := by
  have hm : ((X-1 : ℝ[X])^k).Monic := (monic_X_sub_C (1:ℝ) |>.pow k)
  simpa only [bin,bin_degree] using hm.coeff_natDegree

theorem bin_top (k : ℕ) (z : ℝ) :
    z^k + ∑ i : Fin k, bin k i.val * z^i.val = (z-1)^k := by
  have ht := bin_sum k (k+1) (Nat.lt_succ_self _) z
  rw [Fin.sum_univ_castSucc] at ht
  simpa [bin_self,add_comm] using ht

def coeffs (c : ℝ) (v : Vec k) : Vec k :=
  fun i => c * bin k i.val + ∑ j : Fin k, v j * bin j.val i.val

theorem coeffs_reg (k : ℕ) (c : ℝ) : ContDiff ℝ ω (coeffs (k:=k) c) := by
  apply contDiff_pi.mpr
  intro i; unfold coeffs; fun_prop

theorem coeffs_zero (hc : c ≠ 0) (hk : 0 < k) : coeffs c (0:Vec k) ⟨0,hk⟩ ≠ 0 := by
  simp [coeffs,bin,coeff_zero_eq_eval_zero,hc]

theorem coeffs_sum (c : ℝ) (v : Vec k) (z : ℝ) :
    z^k * c + (∑ i : Fin k, coeffs c v i * z^i.val) =
      c*(z-1)^k + ∑ j : Fin k, v j * (z-1)^j.val := by
  simp only [coeffs,add_mul,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun i j : Fin k => v j * (bin j.val i.val * z^i.val))]
  simp_rw [← Finset.mul_sum,bin_sum _ k (Fin.isLt _) z]
  rw [← bin_top k z]
  ring

def raised (m : ℕ) (c : ℝ) (v : Vec k) : Vec (m+k) :=
  Fin.append (0:Vec m) (coeffs c v)

def model (m : ℕ) (c : ℝ) (v : Vec k) (x : ℝ) :=
  x^(2*m) * (c*(x^2-1)^k + ∑ j : Fin k, v j * (x^2-1)^j.val)

theorem model_eq (m : ℕ) (c : ℝ) (v : Vec k) (x : ℝ) :
    form c (raised m c v) x = model m c v x := by
  rw [form,Fin.sum_univ_add,model,← coeffs_sum c v (x^2)]
  simp only [raised,Fin.append_left,Fin.append_right,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
    zero_add,Fin.val_natAdd,mul_add,pow_add,← pow_mul,Finset.mul_sum]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem raised_reg (m k : ℕ) (c : ℝ) : ContDiff ℝ ω (raised (k:=k) m c) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.addCases (m:=m) (n:=k) (motive:=fun i =>
    ContDiff ℝ ω (fun v : Vec k => raised m c v i)) ?_ ?_ i
  · intro j
    simp only [raised,Fin.append_left,Pi.zero_apply]
    exact contDiff_const
  intro j
  simp only [raised,Fin.append_right]
  exact contDiff_pi.mp (coeffs_reg k c) j

def basis (m j : ℕ) (x : ℝ) := x^(2*m) * (x^2-1)^j

theorem basis_reg (m j : ℕ) (x : ℝ) : AnalyticAt ℝ (basis m j) x :=
  (show ContDiff ℝ ω (basis m j) by unfold basis; fun_prop).contDiffAt.analyticAt

theorem basis_order (m j : ℕ) : analyticOrderAt (basis m j) 1 = j := by
  have ha : AnalyticAt ℝ (fun x : ℝ => x^2-1) 1 :=
    (analyticAt_id.pow 2).sub analyticAt_const
  have hn : deriv (fun x : ℝ => x^2-1) 1 ≠ 0 := by
    rw [deriv_sub_const,((hasDerivAt_id' (1:ℝ)).fun_pow 2).deriv]; norm_num
  have hb : AnalyticAt ℝ (fun x : ℝ => x^(2*m)) 1 := analyticAt_id.pow _
  change analyticOrderAt ((fun x : ℝ => x^(2*m)) * (fun x : ℝ => x^2-1)^j) 1 = _
  rw [analyticOrderAt_mul hb (ha.pow _),hb.analyticOrderAt_eq_zero.mpr (by simp),zero_add,
    analyticOrderAt_pow ha,ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by norm_num) hn]; simp

theorem model_zero (m k : ℕ) (c x : ℝ) : model m c (0:Vec k) x = c * basis m k x := by
  simp [model,basis]; ring

theorem model_hit_one (hc : c ≠ 0) (m k : ℕ) : Hit k (model m c (0:Vec k)) 1 := by
  rw [funext (model_zero m k c)]
  have ha := basis_reg m k 1
  change Hit k ((fun _ => c) * basis m k) 1
  rw [hit_iff (analyticAt_const.mul ha),analyticOrderAt_mul analyticAt_const ha,
    analyticAt_const.analyticOrderAt_eq_zero.mpr hc,zero_add,basis_order]

theorem model_hit_zero (hc : c ≠ 0) (m k : ℕ) : Hit (2*m) (model m c (0:Vec k)) 0 := by
  let q := fun x : ℝ => c*(x^2-1)^k
  have he : model m c (0:Vec k) = (id : ℝ → ℝ)^(2*m) * q := by
    ext; simp [model,q]
  have ha : AnalyticAt ℝ q 0 := (show ContDiff ℝ ω q by unfold q; fun_prop).contDiffAt.analyticAt
  rw [he,hit_iff ((analyticAt_id.pow _).mul ha),analyticOrderAt_mul (analyticAt_id.pow _) ha,
    ha.analyticOrderAt_eq_zero.mpr (by simp [q,hc]),add_zero,analyticOrderAt_pow analyticAt_id,
    analyticOrderAt_id]; simp

theorem model_nonzero (hc : c ≠ 0) (m k : ℕ) {x : ℝ} (hx : 0 < x) (he : x ≠ 1) :
    model m c (0:Vec k) x ≠ 0 := by
  rw [model_zero,basis]
  have hn : x^2-1 ≠ 0 := by
    rw [show x^2-1=(x-1)*(x+1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr he) (by positivity)
  exact mul_ne_zero hc (mul_ne_zero (pow_ne_zero _ hx.ne') (pow_ne_zero _ hn))
end AbelChebyshev.Unfold
end

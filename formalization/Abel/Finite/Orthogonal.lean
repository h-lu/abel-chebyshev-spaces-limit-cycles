module

public import Abel.Finite.Moments
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite

/-!
# Nondegeneracy and endpoint tests for the Cauchy interpolation

Only the nonvanishing of the density at the two extreme values of s
is needed at escape. Testing against a factored polynomial proves this
directly, without enumerating its other roots.
-/

@[expose] public noncomputable section
open Set Filter Polynomial
open scoped Topology Polynomial
namespace AbelChebyshev.Finite.Scale
open Arc
variable {T : ℝ} (C : Scale T)

abbrev liftPoly : ℝ[X] →ₐ[ℝ] Arc T := aeval C.profile

theorem lift_apply (p : ℝ[X]) (t : Icc (0:ℝ) T) :
    C.liftPoly p t = p.eval (C.s t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial i a =>
    rw [liftPoly,aeval_monomial,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
      profile_apply,eval_monomial]
    rfl

theorem some_nonzero {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ t : Icc (0:ℝ) T, C.s t ∈ Ioo 0 C.peak ∧ C.liftPoly p t ≠ 0 := by
  have h : ¬ Ioo 0 C.peak ⊆ {r | p.IsRoot r} := fun hsub =>
    Ioo_infinite C.peak_pos ((finite_setOfPred_isRoot hp).subset hsub)
  obtain ⟨r,hr,hn⟩ := not_subset.mp h
  have hmid := half_pos C.ht
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo hmid.le C.s_cont.continuousOn
    (show r ∈ Ioo (C.s 0) (C.s (T/2)) by simpa)
  refine ⟨⟨t,ht.1.le,ht.2.le.trans (half_lt_self C.ht).le⟩,?_,?_⟩
  · exact he.symm ▸ hr
  · rw [lift_apply]
    change p.eval (C.s t) ≠ 0
    rw [he]
    exact hn

variable {C} {p : ℝ[X]} {w : Arc T} {n : ℕ} {β : ℝ}

theorem integrate_polynomial {z : Arc T} (hm : ∀ i < n, C.moment z w i = 0)
    {q : ℝ[X]} (hq : q.natDegree < n) : total C.ht (z*w*C.liftPoly q) = 0 := by
  rw [q.as_sum_range_C_mul_X_pow' hq, map_sum, Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  unfold moment at hm
  rw [map_mul C.liftPoly, map_pow C.liftPoly, liftPoly, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul,mul_smul_comm,map_smul,hm i (Finset.mem_range.mp hi),
    smul_zero]

theorem square_pos (hp : p ≠ 0) (hw : ∀ t, 0 < w t)
    {v : Arc T} (hv : ∀ t, 0 ≤ v t)
    (hv' : ∀ t : Icc (0:ℝ) T, C.s t ∈ Ioo 0 C.peak → 0 < v t) :
    0 < total C.ht (v * C.liftPoly p * w * C.liftPoly p) := by
  rw [show v * C.liftPoly p * w * C.liftPoly p =
      v * (C.liftPoly p)^2 * w by ring]
  apply total_pos
  · intro t
    simp only [ContinuousMap.mul_apply,ContinuousMap.pow_apply]
    exact mul_nonneg (mul_nonneg (hv t) (sq_nonneg _)) (hw t).le
  obtain ⟨t,ht,he⟩ := C.some_nonzero hp
  refine ⟨t,?_⟩
  simp only [ContinuousMap.mul_apply,ContinuousMap.pow_apply]
  exact mul_pos (mul_pos (hv' t ht) (sq_pos_of_ne_zero he)) (hw t)

/-- A first variation with more interpolation conditions than the number
of lower coefficients forces the polynomial to vanish. -/
theorem force_zero (hp : p.natDegree < n)
    (hz : ManyOrders C.good (C.first β (C.liftPoly p)) (n+1)) : p = 0 := by
  obtain ⟨w,hw,hm⟩ := orthogonal_weight hz
  by_contra hn
  have hpos := square_pos (C := C) hn hw (v := 1) (fun _ => zero_le_one) (fun _ _ => one_pos)
  rw [one_mul, integrate_polynomial hm hp] at hpos
  exact hpos.false

theorem order_bound (hp : p.natDegree ≤ n) (hne : p ≠ 0) :
    ¬ManyOrders C.good (C.first β (C.liftPoly p)) ((n+1)+1) :=
  fun hz => hne (force_zero (Nat.lt_succ_of_le hp) hz)

theorem endpoint_test (hp : p.natDegree ≤ n) (hne : p ≠ 0)
    (hz : ManyOrders C.good (C.first β (C.liftPoly p)) (n+1))
    {e : ℝ} (he : e = 0 ∨ e = C.peak) : p.eval e ≠ 0 := by
  intro h0
  obtain ⟨q,rfl⟩ := (dvd_iff_isRoot.mpr (show p.IsRoot e from h0))
  have hq : q ≠ 0 := right_ne_zero_of_mul hne
  rw [natDegree_mul (X_sub_C_ne_zero _) hq,natDegree_X_sub_C] at hp
  obtain ⟨w,hw,hm⟩ := orthogonal_weight hz
  have heq := integrate_polynomial hm (q := q) (by omega)
  rw [map_mul C.liftPoly] at heq
  let v := C.liftPoly (X - Polynomial.C e)
  have hv (t : Icc (0:ℝ) T) : v t = C.s t - e := by simp [v]
  rcases he with he | he
  · have hpos := square_pos (C := C) hq hw (v := v)
      (fun t => by rw [hv,he,sub_zero]; exact C.s_nonneg t.property)
      (fun t ht => by rw [hv,he,sub_zero]; exact ht.1)
    exact hpos.ne' heq
  · have hpos := square_pos (C := C) hq hw (v := -v)
      (fun t => by rw [ContinuousMap.neg_apply,hv,he,neg_sub]; exact sub_nonneg.mpr (C.s_le _))
      (fun t ht => by rw [ContinuousMap.neg_apply,hv,he,neg_sub]; exact sub_pos.mpr ht.2)
    rw [neg_mul,neg_mul,neg_mul,map_neg,show total C.ht (v * C.liftPoly q * w * C.liftPoly q) = 0 from heq,neg_zero] at hpos
    exact hpos.false

end AbelChebyshev.Finite.Scale
end

module

public import Abel.Unfold.Basis

/-!
# The jet matrix at the new node
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global

theorem iter_sum {ι : Type} (s : Finset ι) {F : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i, AnalyticAt ℝ (F i) x) (n : ℕ) :
    iteratedDeriv n (fun t => ∑ i ∈ s, F i t) x =
      ∑ i ∈ s, iteratedDeriv n (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha : AnalyticAt ℝ (fun t => ∑ j ∈ s, F j t) x :=
      Finset.analyticAt_fun_sum _ fun j _ => hf j
    simp only [Finset.sum_insert hi]
    rw [iteratedDeriv_fun_add (hf i).contDiffAt ha.contDiffAt,ih]

variable {k : ℕ}

def columns (u : Fin k → Vec k) : Vec k →L[ℝ] Vec k :=
  ∑ j, (ContinuousLinearMap.proj j).smulRight (u j)

theorem columns_apply (u : Fin k → Vec k) (v : Vec k) (j : Fin k) :
    columns u v j = ∑ i : Fin k, v i * u i j := by
  simp [columns,Finset.sum_apply]

theorem column_rank (u : Fin k → Vec k) (hd : ∀ i, u i i ≠ 0)
    (hl : ∀ i j, j < i → u i j = 0) : Function.Bijective (columns u) := by
  suffices h : Function.Injective (columns u) from
    ⟨h,(LinearMap.injective_iff_surjective (f:=(columns u).toLinearMap)).mp h⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  ext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hh := congrFun hv j
    rw [columns_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),Pi.zero_apply] at hh
    · exact (mul_eq_zero.mp hh).resolve_right (hd j)
    intro i _ hn
    rcases hn.lt_or_gt with h|h
    · rw [ih i h,Pi.zero_apply,zero_mul]
    · rw [hl i j h,mul_zero]

end AbelChebyshev.Global

namespace AbelChebyshev.Unfold
open Global

variable {k m : ℕ} {c : ℝ}

theorem model_sum (m : ℕ) (c : ℝ) (v : Vec k) (x : ℝ) :
    model m c v x = c * basis m k x + ∑ i, v i * basis m i.val x := by
  simp only [model,basis,mul_add,Finset.mul_sum]
  congr 1
  · ring
  exact Finset.sum_congr rfl fun i _ => by ring

def matrix (m k : ℕ) : Vec k →L[ℝ] Vec k :=
  columns fun i => pin k (basis m i.val) 1

theorem model_pin (m : ℕ) (c : ℝ) (v : Vec k) :
    pin k (model m c v) 1 = matrix m k v := by
  have ha (i : Fin k) : AnalyticAt ℝ (fun x => v i * basis m i.val x) 1 :=
    analyticAt_const.mul (basis_reg _ _ _)
  have hh : AnalyticAt ℝ (fun x => ∑ i : Fin k, v i * basis m i.val x) 1 :=
    Finset.analyticAt_fun_sum _ fun i _ => ha i
  have h₀ := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (basis_reg m k 1)).mp
    (basis_order m k)).1
  ext j
  rw [pin,funext (model_sum m c v),iteratedDeriv_fun_add
    (show ContDiffAt ℝ j.val (fun x => c * basis m k x) 1 from
      contDiffAt_const.mul (basis_reg _ _ _).contDiffAt) hh.contDiffAt,
    iteratedDeriv_const_mul_field,h₀ j.val j.isLt,mul_zero,zero_add,
    iter_sum _ ha,matrix,columns_apply]
  exact Finset.sum_congr rfl fun _ _ => iteratedDeriv_const_mul_field _ _

theorem model_rank (m k : ℕ) (c : ℝ) :
    Function.Bijective (fderiv ℝ (fun v : Vec k => pin k (model m c v) 1) 0) := by
  rw [funext (model_pin m c), (matrix m k).hasFDerivAt.fderiv]
  have h (j : ℕ) :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (basis_reg m j 1)).mp (basis_order m j)
  exact column_rank _ (fun i => (h i.val).2) (fun i j hj => (h i.val).1 j.val hj)

end AbelChebyshev.Unfold
end

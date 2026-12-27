module

public import Abel.Raise.Model

/-!
# The linear system on even coefficients

The additional unknown controls the last equation by a nonzero moment.
All lower rows are independent coordinates. At a fixed positive scale,
multiplication by the physical powers of the scale is an isomorphism.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Raise
open Global Intercept Smooth Inward

variable {m n : ℕ} {c A : ℝ}

def matrix (m n : ℕ) (A : ℝ) : Controls m →L[ℝ] Controls m :=
  let d := ContinuousLinearMap.snd ℝ (Vec m) ℝ
  ((ContinuousLinearMap.fst ℝ (Vec m) ℝ) +
    d.smulRight (fun i : Fin m => coeff n A i.val)).prod (d.smulRight (coeff n A m))

theorem matrix_apply (n : ℕ) (A : ℝ) (u : Controls m) :
    matrix m n A u = (fun i => u.1 i + u.2 * coeff n A i.val,u.2 * coeff n A m) := rfl

theorem matrix_rank (hA : A ≠ 0) (m n : ℕ) : Function.Bijective (matrix m n A) := by
  constructor
  · intro u v h
    rw [matrix_apply,matrix_apply,Prod.mk.injEq] at h
    have he := mul_right_cancel₀ (coeff_ne hA n m) h.2
    refine Prod.ext (funext fun i => ?_) he
    have hh := congrFun h.1 i
    rw [he] at hh
    exact add_right_cancel hh
  rintro ⟨v,e⟩
  let r := e / coeff n A m
  refine ⟨((fun i => v i - r * coeff n A i.val),r),?_⟩
  rw [matrix_apply]
  exact Prod.ext (funext fun _ => sub_add_cancel _ _) (div_mul_cancel₀ _ (coeff_ne hA n m))

theorem rows_profile (n : ℕ) (c A : ℝ) (u : Controls m) :
    rows m (profile n c A u) = (0,c) + matrix m n A u := by
  rw [matrix_apply]
  refine Prod.ext (funext fun i => ?_) ?_
  · change taylor (2*i.val) (fun x => model n c A u (x^2)) =
      0 + (u.1 i + u.2 * coeff n A i.val)
    rw [taylor_sq (model_smooth n c A u le_rfl),model_low n c A u i,zero_add]
  change taylor (2*m) (fun x => model n c A u (x^2)) = c + u.2 * coeff n A m
  rw [taylor_sq (model_smooth n c A u le_rfl),model_top]

theorem rows_rank (hA : A ≠ 0) (m n : ℕ) (c : ℝ) (u : Controls m) :
    Function.Bijective (fderiv ℝ (fun v : Controls m => rows m (profile n c A v)) u) := by
  simp_rw [rows_profile]
  rw [((matrix m n A).hasFDerivAt.const_add (0,c)).fderiv]
  exact matrix_rank hA m n

theorem rows_zero (hA : A ≠ 0) (m n : ℕ) (c : ℝ) :
    rows m (profile n c A (solve m n c A)) = 0 := by
  rw [rows_profile,matrix_apply,solve_last hA]
  refine Prod.ext (funext fun i => ?_) (add_neg_cancel _)
  simp [solve]

def pack (m : ℕ) : Controls m →L[ℝ] Vec (m+1) :=
  ContinuousLinearMap.pi (Fin.snoc (α:=fun _ => Controls m →L[ℝ] ℝ)
    (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Vec m) ℝ))
    (ContinuousLinearMap.snd ℝ (Vec m) ℝ))

@[simp] theorem pack_low (u : Controls m) (i : Fin m) : pack m u i.castSucc = u.1 i := by
  simp [pack]

@[simp] theorem pack_top (u : Controls m) : pack m u (Fin.last m) = u.2 := by
  simp [pack]

theorem pack_rank (m : ℕ) : Function.Bijective (pack m) := by
  constructor
  · intro u v h
    refine Prod.ext (funext fun i => ?_) ?_
    · simpa using congrFun h i.castSucc
    simpa using congrFun h (Fin.last m)
  intro v
  refine ⟨(fun i => v i.castSucc,v (Fin.last m)),funext fun i => ?_⟩
  cases i using Fin.lastCases <;> simp

theorem pack_rows (m : ℕ) (f : ℝ → ℝ) (i : Fin (m+1)) :
    pack m (rows m f) i = taylor (2*i.val) f := by
  cases i using Fin.lastCases <;> simp [rows]

variable {β : Line} {ρ : ℝ} {f : ℝ → ℝ}

theorem physical_rows (hb : Prepared n β) (hf : Blown β ρ (ρ^(2*m)) f (m+1)) :
    (fun i : Fin (m+1) => row i.val β) =
      diagonal (fun i => ρ^(2*m)/ρ^(2*i.val)) (pack m (rows m f)) := by
  ext i
  rw [diagonal_apply,pack_rows,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hf.pos.ne'),
    mul_comm,hf.rows hb i.isLt.le]

end AbelChebyshev.Raise
end

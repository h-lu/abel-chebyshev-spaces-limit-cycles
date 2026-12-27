module

public import Abel.Intercept.Scale
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The intercept is a first integral of the reciprocal equation
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Intercept
open Arc Inward

def Invariant (a : ℝ) (g : ℝ → ℝ) (Z : ℝ × ℝ → ℝ) (t y : ℝ) :=
  DifferentiableAt ℝ Z (t,y) ∧ fderiv ℝ Z (t,y) (1,den a g t y / y) = 0

theorem field {a t y : ℝ} {g : ℝ → ℝ} {H : Arc 1} {Z : ℝ × ℝ → ℝ}
    (hy : y ≠ 0) (hd : DifferentiableAt ℝ Z (t,y)) (he : Equation a g t y H)
    (hi : ∀ᶠ s : Time in 𝓝 (stop one_pos), Z (curve t y H s,y*s.val) = Z (t,y)) :
    Invariant a g Z t y := by
  let X := extend one_pos (curve t y H)
  let F := fun s : ℝ => (X s,y*s)
  have h₁ : (1:ℝ) ∈ Icc 0 1 := (stop one_pos).property
  have hx : HasDerivWithinAt X (y^2 * H (stop one_pos)) (Icc 0 1) 1 := by
    have h := curve_deriv t y H 1 h₁
    rw [extend_stop,ContinuousMap.mul_apply,scalar_apply,ContinuousMap.mul_apply,
      arg_val,show (stop one_pos).val = 1 from rfl,one_mul] at h
    exact h
  have hF : HasDerivWithinAt F (y^2 * H (stop one_pos),y) (Icc 0 1) 1 :=
    HasDerivWithinAt.prodMk hx (by simpa using! ((hasDerivAt_id' 1).const_mul y).hasDerivWithinAt)
  have hF₁ : F 1 = (t,y) := by simp only [F,X,extend_stop,curve_end,mul_one]
  have hZ : HasFDerivAt Z (fderiv ℝ Z (t,y)) (F 1) := hF₁.symm ▸ hd.hasFDerivAt
  have hh : Z ∘ F =ᶠ[𝓝[Icc 0 1] 1] (fun _ => Z (t,y)) := by
    have ht : Tendsto (projIcc 0 1 zero_le_one) (𝓝[Icc 0 1] 1) (𝓝 (stop one_pos)) := by
      have h : projIcc 0 1 zero_le_one 1 = stop one_pos := projIcc_of_mem _ h₁
      rw [← h]
      exact continuous_projIcc.continuousWithinAt
    filter_upwards [ht.eventually hi,self_mem_nhdsWithin] with s hs hs'
    rw [projIcc_of_mem _ hs'] at hs
    simp only [Function.comp_apply,F,X,extend_at _ _ hs']
    exact hs
  have hu := uniqueDiffOn_Icc one_pos 1 h₁
  have hk := (hZ.comp_hasDerivWithinAt 1 hF).derivWithin hu
  rw [((hasDerivWithinAt_const 1 (Icc 0 1) (Z (t,y))).congr_of_eventuallyEq_of_mem hh h₁).derivWithin hu] at hk
  have hH := he (stop one_pos)
  rw [curve_end,show (stop one_pos).val = 1 from rfl,mul_one] at hH
  have hn : y^2*H (stop one_pos) ≠ 0 := mul_ne_zero (pow_ne_zero _ hy)
    (left_ne_zero_of_mul (hH.trans_ne one_ne_zero))
  have hw : (y^2*H (stop one_pos)) • ((1,den a g t y / y) : ℝ × ℝ) =
      (y^2*H (stop one_pos),y) := by
    ext
    · simp
    · simp only [Prod.smul_snd,smul_eq_mul]
      field_simp
      exact hH
  rw [← hw,map_smul,smul_eq_mul] at hk
  exact ⟨hd,(mul_eq_zero.mp hk.symm).resolve_left hn⟩

namespace Frame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E → ℝ} {g : E → ℝ → ℝ} {p : E} (C : Frame a g p)

theorem field_near :
    ∀ᶠ v : Pack E in 𝓝 (base p), v.2.2 ≠ 0 →
      Invariant (a v.1) (g v.1) (C.Z v.1) v.2.1 v.2.2 := by
  filter_upwards [C.along_near,C.eqn,C.Z_reg.eventually_analyticAt] with v hi he hd hy
  exact field hy (hd.differentiableAt.comp v.2 (f:=fun z => (v.1,z)) (by fun_prop)) he hi

theorem vertical :
    ∀ᶠ v : Pack E in 𝓝 (base p), 0 < v.2.2 →
      0 < deriv (fun y => C.Z v.1 (v.2.1,y)) v.2.2 := by
  let D := fun v => fderiv ℝ C.Q v (0,0,1)
  have hd : ContinuousAt D (base p) :=
    ((C.Q_reg.contDiffAt (n:=ω)).fderiv_right (m:=ω) (by simp)).continuousAt.clm_apply
      continuousAt_const
  have hc : ContinuousAt (fun v : Pack E => 2*C.Q v + v.2.2*D v) (base p) :=
    (continuousAt_const.mul C.Q_reg.continuousAt).add (continuousAt_snd.snd.mul hd)
  have hp : 0 < 2*C.Q (base p) + (base p).2.2*D (base p) := by
    rw [C.Q_zero]; norm_num [base]
  filter_upwards [hc.eventually (lt_mem_nhds hp),C.Q_reg.eventually_analyticAt] with v hv hq hy
  have h₁ : HasDerivAt (fun y => (v.1,v.2.1,y)) ((0,0,1):Pack E) v.2.2 :=
    HasDerivAt.prodMk (hasDerivAt_const _ _) (HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id' _))
  have h₂ : HasDerivAt (fun y => C.Q (v.1,v.2.1,y)) (D v) v.2.2 :=
    hq.differentiableAt.hasFDerivAt.comp_hasDerivAt (l:=C.Q) (l':=fderiv ℝ C.Q v) _ h₁
  have hz : HasDerivAt (fun y => C.Z v.1 (v.2.1,y))
      (v.2.2 * (2*C.Q v + v.2.2*D v)) v.2.2 := by
    convert! ((((hasDerivAt_id' v.2.2).pow 2).mul h₂).const_add (-v.2.1)) using 1
    simp only [Nat.cast_ofNat,Pi.pow_apply,show 2-1 = (1:ℕ) from rfl,pow_one]
    ring
  rw [hz.deriv]
  exact mul_pos hy hv

end Frame
end AbelChebyshev.Intercept
end

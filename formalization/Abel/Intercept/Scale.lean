module

public import Abel.Intercept.Path

/-!
# Restriction of the inverse trajectory
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Intercept
open Arc Inward

def mulTime (s t : Time) : Time :=
  ⟨s.val*t.val,mul_nonneg s.property.1 t.property.1,
    (mul_le_of_le_one_left t.property.1 s.property.2).trans t.property.2⟩

def shrink (H : Arc 1) : C(Time,Arc 1) :=
  (show C(Time × Time,ℝ) from
    ⟨fun p => H (mulTime p.1 p.2),by unfold mulTime; fun_prop⟩).curry

@[simp] theorem shrink_val (H : Arc 1) (s t : Time) :
    shrink H s t = H (mulTime s t) := rfl

@[simp] theorem mul_start (s : Time) : mulTime s (start one_pos) = start one_pos :=
  Subtype.ext (mul_zero _)
@[simp] theorem mul_stop (s : Time) : mulTime s (stop one_pos) = s :=
  Subtype.ext (mul_one _)
@[simp] theorem stop_mul (s : Time) : mulTime (stop one_pos) s = s :=
  Subtype.ext (one_mul _)
@[simp] theorem shrink_stop (H : Arc 1) : shrink H (stop one_pos) = H := by ext; simp

theorem shrink_deriv (t y : ℝ) (H : Arc 1) (s : Time) :
    Arc.D one_pos (shrink (curve t y H) s)
      (scalar 1 ((y*s.val)^2) * (arg * shrink H s)) := by
  have hm : MapsTo (fun u => s.val*u) (Icc 0 1) (Icc 0 1) :=
    fun u h => (mulTime s ⟨u,h⟩).property
  have he (u : ℝ) (hu : u ∈ Icc 0 1) :
      extend one_pos (shrink (curve t y H) s) u =
        extend one_pos (curve t y H) (s.val*u) := by
    rw [extend_at _ _ hu,extend_at _ _ (hm hu)]; rfl
  intro u hu
  have hd : HasDerivWithinAt (fun z => s.val*z) s.val (Icc 0 1) u := by
    simpa using! ((hasDerivAt_id' u).const_mul s.val).hasDerivWithinAt
  have hx := (curve_deriv t y H _ (hm hu)).comp u hd hm
  convert! hx.congr (fun z hz => he z hz) (he u hu) using 1
  rw [extend_at _ _ hu,extend_at _ _ (hm hu)]
  simp only [ContinuousMap.mul_apply,scalar_apply,arg_val,shrink_val]
  change _ = y^2 * (s.val*u*H (mulTime s ⟨u,hu⟩)) * s.val
  ring

theorem shrink_curve (t y : ℝ) (H : Arc 1) (s : Time) :
    curve (curve t y H s) (y*s.val) (shrink H s) = shrink (curve t y H) s := by
  have h := (curve_deriv (curve t y H s) (y*s.val) (shrink H s)).sub
    (shrink_deriv t y H s)
  have he := h.congr (sub_self _)
  have h₀ := he.integral (stop one_pos)
  rw [map_zero,ContinuousMap.zero_apply,ContinuousMap.sub_apply,curve_end,
    shrink_val,mul_stop,sub_self] at h₀
  have h₁ := sub_eq_zero.mp h₀.symm
  ext u
  have hu := he.integral u
  rw [map_zero,ContinuousMap.zero_apply,← h₁,sub_zero,ContinuousMap.sub_apply] at hu
  exact sub_eq_zero.mp hu.symm

theorem Equation.shrink {a t y : ℝ} {g : ℝ → ℝ} {H : Arc 1}
    (h : Equation a g t y H) (s : Time) :
    Equation a g (curve t y H s) (y*s.val) (shrink H s) := by
  intro u
  rw [shrink_curve,shrink_val,shrink_val,mul_assoc]
  exact h (mulTime s u)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E → ℝ} {g : E → ℝ → ℝ} {p : E}

namespace Frame
variable (C : Frame a g p)

def Q (v : Pack E) := total one_pos (arg*C.H v)
def Z (q : E) (z : ℝ × ℝ) := -z.1 + z.2^2 * C.Q (q,z)

theorem Q_reg : AnalyticAt ℝ C.Q (base p) :=
  ((total one_pos).analyticAt _).comp (analyticAt_const.mul C.reg)

theorem Q_zero : C.Q (base p) = 1/2 := by simp [Q,C.center,moment]

theorem Z_reg : AnalyticAt ℝ (Function.uncurry C.Z) (base p) := by
  have := C.Q_reg.contDiffAt (n:=ω)
  exact (show ContDiffAt ℝ ω (Function.uncurry C.Z) (base p) from by
    unfold Function.uncurry Z; fun_prop).analyticAt

@[simp] theorem Z_zero (q : E) (t : ℝ) : C.Z q (t,0) = -t := by simp [Z]

theorem Z_eq (v : Pack E) :
    C.Z v.1 v.2 = -curve v.2.1 v.2.2 (C.H v) (start one_pos) := by
  simp [Z,Q]; ring

theorem along_near :
    ∀ᶠ v : Pack E in 𝓝 (base p), ∀ᶠ s : Time in 𝓝 (stop one_pos),
      C.Z v.1 (curve v.2.1 v.2.2 (C.H v) s, v.2.2*s.val) = C.Z v.1 v.2 := by
  have ht : Tendsto (fun v => (v,C.H v)) (𝓝 (base p)) (𝓝 (base p,1)) :=
    C.center ▸ (tendsto_id.prodMk_nhds C.reg.continuousAt.tendsto)
  filter_upwards [C.eqn,ht.eventually C.unique.eventually_nhds] with v hv hu
  let f := fun s : Time =>
    ((v.1,curve v.2.1 v.2.2 (C.H v) s,v.2.2*s.val),shrink (C.H v) s)
  have hc : Continuous f := by unfold f; fun_prop
  have hl : f (stop one_pos) = (v,C.H v) := by simp [f,show (stop one_pos).val = 1 from rfl]
  have hf : Tendsto f (𝓝 (stop one_pos)) (𝓝 (v,C.H v)) := hl ▸ hc.tendsto _
  filter_upwards [hf.eventually hu] with s hs
  have he : C.H (v.1,curve v.2.1 v.2.2 (C.H v) s,v.2.2*s.val) = shrink (C.H v) s :=
    hs (hv.shrink s)
  rw [C.Z_eq (v.1,curve v.2.1 v.2.2 (C.H v) s,v.2.2*s.val),C.Z_eq v]
  dsimp only
  rw [he,shrink_curve,shrink_val,mul_start]

end Frame
end AbelChebyshev.Intercept
end

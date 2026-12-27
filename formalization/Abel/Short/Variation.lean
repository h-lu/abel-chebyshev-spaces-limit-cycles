module

public import Abel.Short.Base

/-!
# First variation through a short interval

The reciprocal path can be written as a primitive, so it is analytic
in the damping amplitude without any division operator on the path space.
The derivative of half its square integrates the desired moment.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Short
open Arc Intercept Inward Raise

variable {x μ : ℝ} {P B : Arc 1}

def reciprocal (x : ℝ) (B : Arc 1) :=
  scalar 1 x - prim one_pos (-B + plain 1 * flow one_pos (1/x,plain 1,-B))

theorem reciprocal_mul (hx : 0 < x) (h : ExistsOn one_pos (1/x,plain 1,-B)) (t : Time) :
    reciprocal x B t * flow one_pos (1/x,plain 1,-B) t = 1 := by
  have hh := h.flow_ivp.identity t
  rw [reciprocal,ContinuousMap.sub_apply,scalar_apply]
  field_simp at hh
  linear_combination hh

theorem reciprocal_val (hx : 0 < x) (h : ExistsOn one_pos (1/x,plain 1,-B)) (t : Time) :
    reciprocal x B t = 1 / flow one_pos (1/x,plain 1,-B) t :=
  (eq_div_iff (h.flow_ivp.nonzero (one_div_pos.mpr hx).ne' t)).mpr (reciprocal_mul hx h t)

theorem reciprocal_init (hx : 0 < x) (t : Time) :
    reciprocal x 0 t = Real.sqrt (x^2+2*t.val) := by
  have hh : ExistsOn one_pos (1/x,plain 1,-(0:Arc 1)) := by
    rw [neg_zero]; exact plain_exists _ hx
  rw [reciprocal_val hx hh,neg_zero,plain_val _ hx,reference]
  simp

theorem reciprocal_sq (hx : 0 < x)
    (h : ExistsOn one_pos (1/x,plain 1,-(μ • P))) :
    outgoing (plain 1) (μ • P) x ^ 2 / 2 =
      x^2/2 + 1 + μ * total one_pos (P * reciprocal x (μ • P)) := by
  let W := reciprocal x (μ • P)
  let X := flow one_pos (1/x,plain 1,-(μ • P))
  have hd : Arc.D one_pos W (0 - (-(μ • P) + plain 1 * X)) :=
    (D_scalar one_pos x).sub (D_prim _ _)
  have he : Arc.D one_pos (W*W) (scalar 1 2 + (2*μ) • (P*W)) := by
    apply (hd.mul hd).congr
    ext t
    have hw : W t * X t = 1 := reciprocal_mul hx h t
    simp only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.zero_apply,
      ContinuousMap.neg_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      plain,scalar_apply]
    linear_combination 2 * hw
  have ht : total one_pos (scalar 1 2 + (2*μ) • (P*W)) =
      W (stop one_pos) * W (stop one_pos) - W (start one_pos) * W (start one_pos) := he.integral _
  have h₀ : W (start one_pos) = x := by simp [W,reciprocal]
  have h₁ : W (stop one_pos) = outgoing (plain 1) (μ • P) x := reciprocal_val hx h _
  rw [h₀,h₁,map_add,map_smul,total_scalar,smul_eq_mul] at ht
  change _ = x^2/2 + 1 + μ * total one_pos (P * W)
  linarith

theorem variation (hx : 0 < x) (P : Arc 1) :
    deriv (fun μ : ℝ => outgoing (plain 1) (μ • P) x ^ 2 / 2) 0 =
      total one_pos (P * reciprocal x 0) := by
  let d := fun μ : ℝ => (1/x,plain 1,-(μ • P))
  have hd : ContDiffAt ℝ ω d 0 := by unfold d; fun_prop
  have h : ExistsOn one_pos (d 0) := by simpa [d] using plain_exists 1 hx
  have hc : ContDiffAt ℝ ω (fun μ => flow one_pos (d μ)) 0 := h.analytic.contDiffAt.comp 0 hd
  have hr : ContDiffAt ℝ ω (fun μ : ℝ => reciprocal x (μ • P)) 0 :=
    contDiffAt_const.sub ((prim one_pos).contDiff.contDiffAt.comp 0
      (ContDiffAt.add (by fun_prop) (contDiffAt_const.mul hc)))
  have hv := (total one_pos).contDiff.contDiffAt.comp 0
    (contDiffAt_const (c:=P) |>.mul hr)
  have he := ((hasDerivAt_id' (0:ℝ)).mul
    (hv.differentiableAt (by simp)).hasDerivAt).const_add (x^2/2+1)
  have hf : (fun μ : ℝ => outgoing (plain 1) (μ • P) x ^ 2 / 2) =ᶠ[𝓝 0]
      fun μ : ℝ => x^2/2+1 + μ * total one_pos (P * reciprocal x (μ • P)) :=
    (hd.continuousAt.eventually h.local_solution.2).mono fun _ hu => reciprocal_sq hx hu
  exact hf.deriv_eq.trans (he.deriv.trans (by simp))

end AbelChebyshev.Short
end

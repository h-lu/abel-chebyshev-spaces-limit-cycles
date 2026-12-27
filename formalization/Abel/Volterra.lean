module

public import Abel.Path
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Analytic inversion of the path equation

The linearized operator on the whole interval is invertible even when
the primitive has large operator norm. Its inverse follows from solving
a scalar inhomogeneous linear equation by an integrating factor.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff
namespace AbelChebyshev

section Implicit
variable {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Implicit function theorem in partial derivative notation. -/
theorem implicitAnalytic {f : P × E → F} {p : P} {x : E}
    (h : ContDiffAt ℝ ω f (p,x))
    (hi : Function.Bijective (fderiv ℝ (fun y => f (p,y)) x)) :
    ∃ ψ : P → E, AnalyticAt ℝ ψ p ∧ ψ p = x ∧
      ∀ᶠ q in 𝓝 p, f (q, ψ q) = f (p,x) := by
  have hinv : (fderiv ℝ f (p,x) ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible := by
    have eq := ((h.differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right p x)).fderiv
    rw [← eq]
    exact ⟨ContinuousLinearEquiv.ofBijective _
      (LinearMap.ker_eq_bot.mpr hi.1) (LinearMap.range_eq_top.mpr hi.2), rfl⟩
  have hp : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨h.implicitFunction hp hinv, (h.contDiffAt_implicitFunction hp hinv).analyticAt,
    h.implicitFunction_apply_self hp hinv, h.eventually_apply_implicitFunction hp hinv⟩

end Implicit

namespace Arc
variable {T : ℝ} (h : 0 < T)

theorem exp_mul_neg (f : Arc T) : exp f * exp (-f) = 1 := by
  ext t
  simp [← Real.exp_add]

theorem linear_inhomogeneous (g u : Arc T) :
    ∃ z : Arc T, z (start h) = 0 ∧ D h z (g * z + u) := by
  let v := exp (prim h g)
  let w := exp (-prim h g)
  let y := prim h (w * u)
  refine ⟨v * y, by simp [y], ?_⟩
  have dv : D h v (v*g) := (D_prim h g).exp
  have vw : v*w = 1 := exp_mul_neg _
  apply (dv.mul (D_prim h (w * u))).congr
  change v*g*y+v*(w*u) = _
  rw [← mul_assoc v w, vw]
  ring

theorem volterra_bijective (g : Arc T) :
    Function.Bijective (fun y => y - prim h (g * y)) := by
  constructor
  · intro x y he
    have e : x-y = prim h (g*(x-y)) := by
      rw [mul_sub, map_sub]; linear_combination he
    have hd : D h (x-y) (g*(x-y)) := by
      nth_rw 1 [e]; exact D_prim h _
    have hs : (x-y) (start h) = 0 := by rw [e, prim_start]
    apply sub_eq_zero.mp
    ext t
    rw [hd.homogeneous t, hs, zero_mul]; rfl
  · intro u
    obtain ⟨z,hz,dz⟩ := linear_inhomogeneous h g (g*u)
    refine ⟨z+u, ?_⟩
    change z + u - prim h (g * (z+u)) = u
    rw [mul_add]
    ext t
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, dz.integral, hz]; ring

abbrev Data (T : ℝ) := ℝ × Arc T × Arc T

/-- Residual of the integral equation, with both coefficient paths as parameters. -/
def residual (v : Data T × Arc T) : Arc T :=
  v.2 - prim h (v.1.2.1 * v.2 ^ 3 + v.1.2.2 * v.2 ^ 2) - scalar T v.1.1

theorem residual_regular : ContDiff ℝ ω (residual h) := by
  unfold residual
  fun_prop

theorem residual_partial (p : Data T) (x y : Arc T) :
    fderiv ℝ (fun z => residual h (p,z)) x y =
      y - prim h ((3 * p.2.1 * x ^ 2 + 2 * p.2.2 * x) * y) := by
  have dx := hasFDerivAt_id (𝕜 := ℝ) x
  have dh := (dx.sub ((prim h).hasFDerivAt.comp x
    (((dx.pow 3).const_mul p.2.1).add ((dx.pow 2).const_mul p.2.2)))).sub_const
      (scalar T p.1)
  change fderiv ℝ (fun z => z - prim h (p.2.1 * z ^ 3 + p.2.2 * z ^ 2) - scalar T p.1) x y = _
  rw [show fderiv ℝ (fun z => z - prim h (p.2.1 * z ^ 3 + p.2.2 * z ^ 2) - scalar T p.1) x =
    _ from dh.fderiv]
  simp [nsmul_eq_mul, -map_add]
  ring_nf
  rw [map_add]

theorem local_path {p : Data T} {x : Arc T} (hx : residual h (p,x) = 0) :
    ∃ ψ : Data T → Arc T, AnalyticAt ℝ ψ p ∧ ψ p = x ∧
      ∀ᶠ q in 𝓝 p, residual h (q, ψ q) = 0 := by
  have hi : Function.Bijective (fderiv ℝ (fun y => residual h (p,y)) x) := by
    rw [funext (residual_partial h p x)]
    exact volterra_bijective h _
  simpa only [hx] using implicitAnalytic (residual_regular h).contDiffAt hi

end Arc
end AbelChebyshev
end

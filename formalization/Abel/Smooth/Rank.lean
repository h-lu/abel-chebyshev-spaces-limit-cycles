module

public import Abel.Smooth.Implicit
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Recovering a regular parameter arbitrarily close to the base

Along an analytic deformation the determinant is scalar and analytic.
A single nonsingular test at the far end of the deformation is enough.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Smooth

variable {n : ℕ}
local notation "V" => (Fin n → ℝ)

theorem analytic_det {L : ℝ → V →ₗ[ℝ] V} {x : ℝ}
    (h : ∀ v i, AnalyticAt ℝ (fun t => L t v i) x) :
    AnalyticAt ℝ (fun t => LinearMap.det (L t)) x := by
  simp only [← LinearMap.det_toMatrix',Matrix.det_apply,LinearMap.toMatrix'_apply,
    Units.smul_def]
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact (Finset.analyticAt_fun_prod _ (fun i _ => h (Pi.single i 1) (σ i))).const_smul (c:=(Equiv.Perm.sign σ:ℤ))

theorem rank_near {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {H : ℝ → V → F}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ω (Function.uncurry H) (t,0))
    (hi : Function.Bijective (fderiv ℝ (H 1) 0)) :
    ∃ᶠ t in 𝓝 (0:ℝ), Function.Bijective (fderiv ℝ (H t) 0) := by
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ (H 1) 0)
    (LinearMap.ker_eq_bot.mpr hi.1) (LinearMap.range_eq_top.mpr hi.2)
  let L := fun t => e.symm.toLinearEquiv.toLinearMap.comp
    (fderiv ℝ (H t) 0).toLinearMap
  have hdet : AnalyticOnNhd ℝ (fun t => LinearMap.det (L t)) (Icc 0 1) := by
    intro t ht
    apply analytic_det
    intro v i
    have hc := (h t ht).fderiv (g:=fun _ => 0) (m:=ω) contDiffAt_const (by simp)
    have hu : ContDiffAt ℝ ω (fun t => e.symm (fderiv ℝ (H t) 0 v)) t :=
      e.symm.contDiff.contDiffAt.comp t (hc.clm_apply contDiffAt_const)
    exact (contDiffAt_pi.mp hu i).analyticAt
  have hr (t) : LinearMap.det (L t) ≠ 0 ↔ Function.Bijective (fderiv ℝ (H t) 0) := by
    rw [← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,Module.End.isUnit_iff]
    exact e.symm.bijective.of_comp_iff' _
  intro hn
  have hz : (fun t => LinearMap.det (L t)) =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) :=
    hn.mono fun t ht => not_ne_iff.mp (mt (hr t).mp ht)
  exact (hr 1).mpr hi (hdet.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Icc ⟨le_rfl,zero_le_one⟩ hz (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩))

end AbelChebyshev.Smooth
end

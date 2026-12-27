module

public import Abel.Intercept.Jets

/-!
# Transfer of vanishing orders through the path equation
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Intercept
open Inward

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {n : ℕ}

theorem Same.implicit {R : ℝ × E → E} {x : E} {u v : ℝ → E}
    (hr : ContDiffAt ℝ ω R (0,x)) (he : ∀ y, R (0,y) = y)
    (ha : AnalyticAt ℝ u 0) (hb : AnalyticAt ℝ v 0) (hu : u 0 = x) (hv : v 0 = x)
    (h : Same n (fun t => R (t,u t)) (fun t => R (t,v t))) :
    Same n u v := by
  let G := fun w : (ℝ × E) × E => R (w.1.1,w.2) - w.1.2
  have hg : ContDiffAt ℝ ω G ((0,x),x) :=
    (hr.comp (f:=fun w : (ℝ × E) × E => (w.1.1,w.2)) ((0,x),x) (by fun_prop)).sub (by fun_prop)
  have hi : Function.Bijective (fderiv ℝ (fun z => G ((0,x),z)) x) := by
    simp only [G,he]
    erw [((hasFDerivAt_id (𝕜:=ℝ) x).sub_const x).fderiv]
    exact Function.bijective_id
  obtain ⟨L,hL,_,_,hk⟩ := solve_unique hg hi
  have hinv {w : ℝ → E} (hw : AnalyticAt ℝ w 0) (hw₀ : w 0 = x) :
      w =ᶠ[𝓝 0] L ∘ (fun t => (t,R (t,w t))) := by
    have hc : ContinuousAt (fun t => ((t,R (t,w t)),w t)) 0 := by
      have h₀ : ContinuousAt R (0,w 0) := hw₀.symm ▸ hr.continuousAt
      exact (continuousAt_id.prodMk
        (h₀.comp (f:=fun t => (t,w t)) (continuousAt_id.prodMk hw.continuousAt))).prodMk
          hw.continuousAt
    have ht := hc.tendsto
    rw [hw₀,he] at ht
    filter_upwards [ht.eventually hk] with t ht
    exact (ht (by simp [G,he])).symm
  have hpair := (Same.refl (analyticAt_id (𝕜:=ℝ) (z:=0)) n).pair h
  have hcomp := hpair.comp (L:=L) (by simp [he,hu,hv]) (by simp only [he,hu,id]; exact hL)
  exact hcomp.congr (hinv ha hu) (hinv hb hv)

theorem Same.eval {u v : ℝ → Arc 1} (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0)
    (he : ∀ s : Time, Same n (fun t => u t s) (fun t => v t s)) :
    Same n u v := by
  refine ⟨hu,hv,fun j hj => ?_⟩
  ext s
  exact (clm_iterated (ContinuousMap.evalCLM (M:=ℝ) ℝ s) hu j).symm.trans
    (((he s).eq j hj).trans (clm_iterated (ContinuousMap.evalCLM (M:=ℝ) ℝ s) hv j))

theorem Same.ramify {f g T : ℝ → ℝ} (h : Same n f g) (hT : AnalyticAt ℝ T 0)
    (h₀ : T 0 = 0) (ho : 2 ≤ analyticOrderAt T 0) :
    Same (2*n) (f ∘ T) (g ∘ T) := by
  have h₁ : AnalyticAt ℝ f (T 0) := h₀.symm ▸ h.l
  have h₂ : AnalyticAt ℝ g (T 0) := h₀.symm ▸ h.r
  rw [Same.iff_order (h₁.comp hT) (h₂.comp hT),show f ∘ T - g ∘ T = (f-g) ∘ T from rfl,
    (h₁.sub h₂).analyticOrderAt_comp hT,h₀]
  simp only [sub_zero,mul_comm (2:ℕ),Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul' h.order ho

theorem curve_order {H : ℝ → Arc 1} (hH : AnalyticAt ℝ H 0) (s : Time) :
    AnalyticAt ℝ (fun h => curve 0 h (H h) s) 0 ∧
      2 ≤ analyticOrderAt (fun h => curve 0 h (H h) s) 0 := by
  let f := fun h => -tail (H h) s
  have hf : AnalyticAt ℝ f 0 := by
    have hr : ContDiffAt ℝ ω (fun h => tail (H h)) 0 := by
      have := hH.contDiffAt (n:=ω)
      unfold tail
      fun_prop
    exact (((ContinuousMap.evalCLM ℝ s).analyticAt _).comp hr.analyticAt).neg
  have he : (fun h => curve 0 h (H h) s) = (id : ℝ → ℝ)^2 * f := by
    ext h
    simp [f]
  rw [he]
  have hq : AnalyticAt ℝ ((id:ℝ → ℝ)^2) 0 := analyticAt_id.pow _
  refine ⟨hq.mul hf,?_⟩
  rw [analyticOrderAt_mul hq hf,analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]
  simp

end AbelChebyshev.Intercept
end

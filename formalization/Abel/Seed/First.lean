module

public import Abel.Seed.Tuned

/-!
# First variation of the adjusted compact comparison
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Arc Inward Intercept

def comparison (l e : ℝ) := contrast (line (tuned l e))
def M (l : ℝ) := response (l • G) (evenArc (dir l))

theorem comparison_reg : AnalyticAt ℝ (Function.uncurry comparison) (0,0) := by
  have h : AnalyticAt ℝ contrast (line (tuned 0 0)) := by
    rw [tuned_zero,line_zero]; exact small_zero.contrast_reg
  exact h.comp (f:=fun w : ℝ × ℝ => line (tuned w.1 w.2))
    (line_reg.contDiffAt.analyticAt.comp (f:=Function.uncurry tuned) tuned_reg.analyticAt)

theorem comparison_zero : ∀ᶠ l : ℝ in 𝓝 0, comparison l 0 = 0 := by
  filter_upwards [odd_near] with l h
  simp [comparison,h,contrast,left_eq,right_eq]

theorem comparison_high :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (0,0), comparison w.1 w.2 high = 0 := by
  filter_upwards [tuned_rows,tuned_near.eventually prepared] with v hv hp
  exact hp.high.mp (hv 0 (by decide))

theorem first_variation :
    ∀ᶠ l : ℝ in 𝓝 0, HasDerivAt (comparison l) (M l + M l) 0 := by
  have hg : Tendsto (fun l : ℝ => l • G) (𝓝 0) (𝓝 0) := by
    simpa using! (show Continuous (fun l : ℝ => l • G) by fun_prop).tendsto 0
  filter_upwards [hg.eventually valid_near,tuned_deriv,odd_near] with l hv hd he
  have h : HasDerivAt (fun e => evenArc (tuned l e).2) (evenArc (dir l)) 0 :=
    evenArc.hasFDerivAt.comp_hasDerivAt _ ((ContinuousLinearMap.snd ℝ ℝ Weight).hasFDerivAt.comp_hasDerivAt _ hd)
  let v := fun e => l • G + evenArc (tuned l e).2
  let u := fun e => l • G - evenArc (tuned l e).2
  have he₁ : v 0 = l • G := by simp [v,he]
  have he₂ : u 0 = l • G := by simp [u,he]
  have hK := (K_reg hv).differentiableAt.hasFDerivAt
  have hr : HasFDerivAt K (fderiv ℝ K (l • G)) (v 0) := by rw [he₁]; exact hK
  have hl : HasFDerivAt K (fderiv ℝ K (l • G)) (u 0) := by rw [he₂]; exact hK
  have hdv := hr.comp_hasDerivAt (f:=v) 0 (h.const_add _)
  have hdu := hl.comp_hasDerivAt (f:=u) 0 (h.const_sub _)
  have e : comparison l = K ∘ v - K ∘ u := by
    ext e r
    simp only [comparison,contrast,right_eq,left_eq,Pi.sub_apply,Function.comp_def,v,u]
    rfl
  rw [e]
  simpa only [map_neg,sub_neg_eq_add,M,response] using hdv.sub hdu

theorem M_high : ∀ᶠ l : ℝ in 𝓝 0, M l high = 0 := by
  have he := comparison_high
  rw [nhds_prod_eq] at he
  filter_upwards [first_variation,he.curry] with l hd he
  have h₁ : HasDerivAt (fun e => comparison l e high) ((M l + M l) high) 0 :=
    (ContinuousMap.evalCLM (M:=ℝ) ℝ high).hasFDerivAt.comp_hasDerivAt _ hd
  have h₂ := (h₁.congr_of_eventuallyEq (f₁:=fun _ => 0) (EventuallyEq.symm he)).deriv
  rw [deriv_const',ContinuousMap.add_apply] at h₂
  linarith

theorem M_zero (r : Coord) : M 0 r = integral 5 r := by
  rw [M,dir_zero,last,evenArc_unit,zero_smul,response_zero]
  rfl

theorem apply_curve {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : ℝ → E →L[ℝ] F}
    {b : ℝ → E} {v : E} {w : F} (hL : DifferentiableAt ℝ L 0)
    (hb : HasDerivAt b v 0) (hw : HasDerivAt (fun l => L l (b 0)) w 0) :
    HasDerivAt (fun l => L l (b l)) (w + L 0 v) 0 := by
  have he := hw.unique (hL.hasDerivAt.clm_apply (hasDerivAt_const 0 (b 0)))
  rw [map_zero,add_zero] at he
  rw [he]; exact hL.hasDerivAt.clm_apply hb

theorem M_deriv :
    HasDerivAt M (Inward.mixed G (P 5) + response 0 (evenArc (deriv dir 0))) 0 := by
  let L := fun l : ℝ => fderiv ℝ K (l • G)
  have hL : DifferentiableAt ℝ L 0 := by
    have h : DifferentiableAt ℝ (fderiv ℝ K) ((0:ℝ) • G) := by
      rw [zero_smul]
      exact (K_reg valid_zero).fderiv.differentiableAt
    exact h.comp 0 (f:=fun l : ℝ => l • G) (by fun_prop)
  have hb : HasDerivAt (fun l => evenArc (dir l)) (evenArc (deriv dir 0)) 0 :=
    evenArc.hasFDerivAt.comp_hasDerivAt 0 (dir_reg.differentiableAt (by simp)).hasDerivAt
  have hw : HasDerivAt (fun l => L l (evenArc (dir 0))) (Inward.mixed G (P 5)) 0 := by
    rw [dir_zero,last,evenArc_unit]
    exact mixed_deriv G (P 5)
  have h₀ : L 0 = fderiv ℝ K 0 := by unfold L; rw [zero_smul]
  have h := apply_curve hL hb hw
  rw [h₀] at h
  exact h

theorem M_slope : 0 < deriv M 0 low := by
  have he : (fun l => M l high) =ᶠ[𝓝 0] fun _ => 0 := M_high
  have h := ((ContinuousMap.evalCLM (M:=ℝ) ℝ high).hasFDerivAt.comp_hasDerivAt 0 M_deriv).deriv
  change deriv (fun l => M l high) 0 = (_ + _ : Line) high at h
  rw [he.deriv_eq,deriv_const',ContinuousMap.add_apply,response_zero] at h
  have heq : atCoord low w = atCoord high w := by ext; simp
  rw [M_deriv.deriv,ContinuousMap.add_apply,response_zero,heq]
  linarith [separated]

end AbelChebyshev.Seed
end

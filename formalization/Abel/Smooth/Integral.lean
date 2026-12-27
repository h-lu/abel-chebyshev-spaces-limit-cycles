module

public import Abel.Smooth.Division

/-!
# Derivatives under the integral sign on a fixed compact interval

Time is the first argument, and the differentiated variable is the second.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Smooth

variable {a b x : ℝ} {F : ℝ → ℝ → ℝ}

theorem integral_deriv (hf : ∀ t ∈ uIcc a b,
    ContDiffAt ℝ ∞ (Function.uncurry F) (t,x)) :
    deriv (fun y => ∫ t in a..b, F t y) =ᶠ[𝓝 x] fun y => ∫ t in a..b, deriv (F t) y := by
  have he : ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc a b,
      ContDiffAt ℝ 1 (Function.uncurry F) (t,y) := by
    apply isCompact_uIcc.eventually_forall_of_forall_eventually
    intro t ht
    have hc : ContinuousAt (fun v : ℝ × ℝ => (v.2,v.1)) (x,t) := by fun_prop
    exact hc.eventually (((hf t ht).of_le (m:=1) (by simp)).eventually (by simp))
  obtain ⟨u,hs,ho,hx⟩ := mem_nhds_iff.mp he
  have hu : ContDiffOn ℝ 1 (Function.uncurry (fun y t => F t y)) (u ×ˢ uIcc a b) := by
    intro v hv
    exact ((hs hv.1 _ hv.2).comp (f:=fun w : ℝ × ℝ => (w.2,w.1)) v
      (by fun_prop)).contDiffWithinAt
  filter_upwards [ho.eventually_mem hx] with y hy
  have hi : IntervalIntegrable (fun t => fderiv ℝ (F t) y) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have hd := (show ContDiffAt ℝ 1 (Function.uncurry F) (t,y) from hs hy _ ht).fderiv
      (m:=0) (g:=fun _ => y) contDiffAt_const (by simp)
    exact hd.continuousAt.continuousWithinAt
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ:=MeasureTheory.volume) (f:=fun y t => F t y) (ho.mem_nhds hy) hu
  rw [hd.hasDerivAt.deriv,ContinuousLinearMap.intervalIntegral_apply hi]
  rfl

theorem integral_jet (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (Function.uncurry F) (t,x)) (n : ℕ) :
    iteratedDeriv n (fun y => ∫ t in a..b, F t y) x =
      ∫ t in a..b, iteratedDeriv n (F t) x := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',(integral_deriv hf).iteratedDeriv_eq n,
      ih (F:=fun t => deriv (F t)) (fun t ht => joint_d (hf t ht))]
    simp only [iteratedDeriv_succ']

/-- Local uniformity on the true interval is enough for a continuous
parameter integral. There is no smoothness required in time. -/
theorem integral_cont {E : Type} [TopologicalSpace E] {G : E → ℝ → ℝ} {p : E}
    (hc : ∀ t ∈ uIcc a b, ContinuousAt (Function.uncurry G) (p,t))
    (hi : ∀ᶠ v in 𝓝 p, ContinuousOn (G v) (uIcc a b)) :
    ContinuousAt (fun v => ∫ t in a..b, G v t) p := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (|b-a|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : ∀ᶠ v in 𝓝 p, ∀ t ∈ uIcc a b, ‖G v t - G p t‖ ≤ δ := by
    apply isCompact_uIcc.eventually_forall_of_forall_eventually
    intro t ht
    have hs := (hc t ht).comp (f:=fun u : E × ℝ => (p,u.2)) (x:=(p,t))
      (continuousAt_const.prodMk_nhds continuousAt_snd)
    have h := ((hc t ht).sub hs).norm
    exact h.eventually (ge_mem_nhds (a:=δ) (by simpa using hδ))
  filter_upwards [hi,he] with v hv he
  rw [dist_eq_norm,← intervalIntegral.integral_sub hv.intervalIntegrable
    hi.self_of_nhds.intervalIntegrable]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t => G v t - G p t) (a:=a) (b:=b) (fun t ht => he t (uIoc_subset_uIcc ht))
  apply hh.trans_lt
  have h₀ : δ * (|b-a|+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

theorem integral_diff {f g : ℝ → ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t) (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) : (∫ t in a..b, g t) = f b - f a := by
  have hc : ContinuousOn f (Icc a b) := fun t ht => (h t ht).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
  · intro t ht
    exact (h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact hg.intervalIntegrable_of_Icc hab

end AbelChebyshev.Smooth
end

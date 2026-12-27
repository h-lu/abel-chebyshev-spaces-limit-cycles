module

public import Abel.Pulse.Proxy

/-!
# Recovery of a local analytic chart

The auxiliary parameters can approach the central parameter by any
continuous path. The target coordinates in each slice are analytic.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Pulse
open Global Inward Intercept

variable {E P Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace E] [CompleteSpace P] [CompleteSpace Y] {S : Sites} {O : Line → Y}
  {K : Set ℂ} {m n : ℕ} {x : E}

theorem Proxy.restore {G : P × E → Coeff} {b : P × E → Line}
    {U : P × E → ℝ → ℝ} {w : ℝ → P}
    (h : Proxy G b U (w 0,x)) (ho : Observe S O) (hm : m+2 ≤ n)
    (ht : Tendsto w (𝓝 0) (𝓝 (w 0))) (he : ∀ η q, b (w η,q) = arc (G (w η,q)))
    (hs : ∀ᶠ z in 𝓝 (w 0,x), Same n (lower (G z)) (upper (G z)))
    (hg : ∀ᶠ z : ℝ × E in 𝓝 (0,x), 0 < z.1 → Plot K (fun q => G (w z.1,q)) z.2)
    (hw : Window S (b (w 0,x)) 0) (hn : row m (b (w 0,x)) ≠ 0)
    (hr : Root (fun q => readings O m (b (w 0,q))) x) :
    ∃ r : ℝ → E, Tendsto r (𝓝 0) (𝓝 x) ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      ∃ Q : Stage K S m, Q.base = G (w η,r η) := by
  let H := fun v : P => fun q : E => system O m b U (v,q)
  have hc : ContDiffAt ℝ ω (Function.uncurry H) (w 0,x) := h.system_reg ho hw.tiny m
  have hp : ∀ᶠ q in 𝓝 (w 0,x), b q = arc (G q) → Prepared n (b q) := by
    filter_upwards [hs,h.arcs.continuousAt.eventually hw.tiny] with q hq hv he
    refine ⟨hv,lower (G q),upper (G q),?_,?_,hq⟩ <;> rw [he]
    · exact lower_fits _
    exact upper_fits _
  have henv := h.preserve ho (by omega) hp hw hr.zero hn
  have h₁ := h.system_eq O m
  have h₀ : Root (H (w 0)) x := by
    apply hr.congr
    have hq : ContinuousAt (fun q => (w 0,q)) x := by fun_prop
    exact (hq.eventually h₁).mono fun _ e => e (he _ _)
  obtain ⟨R,hR,hRx,hf⟩ := solve_analytic hc h₀.bij
  rw [h₀.zero] at hf
  let r := fun η => R (w η,0)
  have hr' : Tendsto r (𝓝 0) (𝓝 x) := by
    rw [← hRx]
    exact hR.continuousAt.tendsto.comp (ht.prodMk_nhds tendsto_const_nhds)
  have hq : Tendsto (fun η => (w η,r η)) (𝓝 0) (𝓝 (w 0,x)) := ht.prodMk_nhds hr'
  have h₂ : ∀ᶠ z : P × Args Y m in 𝓝 (w 0,0),
      b (z.1,R z) = arc (G (z.1,R z)) → ContDiffAt ℝ ω R z ∧ readings O m (b (z.1,R z)) = z.2 := by
    have hq' : Tendsto (fun z : P × Args Y m => (z.1,R z)) (𝓝 (w 0,0)) (𝓝 (w 0,x)) := by
      rw [← hRx]
      exact continuousAt_fst.prodMk_nhds hR.continuousAt
    filter_upwards [hR.eventually_analyticAt,hf,hq'.eventually h₁] with z ha hz hh ht
    exact ⟨ha.contDiffAt,(hh ht).symm.trans (hz.trans (zero_add _))⟩
  have ht₀ : Tendsto (fun η => (w η,(0:Args Y m))) (𝓝 0) (𝓝 (w 0,0)) :=
    ht.prodMk_nhds tendsto_const_nhds
  have ht₁ : Tendsto (fun η => (η,r η)) (𝓝 0) (𝓝 (0,x)) := tendsto_id.prodMk_nhds hr'
  refine ⟨r,hr',?_⟩
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [ht₀.eventually h₂.eventually_nhds,hq.eventually henv,
    hq.eventually hs.eventually_nhds,ht₁.eventually hg] with η hsol hen hs' hg' hpos
  have h₃ : ∀ᶠ v in 𝓝 (0:Args Y m),
      ContDiffAt ℝ ω R (w η,v) ∧ readings O m (b (w η,R (w η,v))) = v :=
    ((show ContinuousAt (fun v => (w η,v)) (0:Args Y m) by fun_prop).eventually hsol).mono
      fun _ hv => hv (he _ _)
  let ψ := fun v : Args Y m => R (w η,v)
  have hψ : ContDiffAt ℝ ω ψ 0 :=
    h₃.self_of_nhds.1.comp (f:=fun v => (w η,v)) 0 (by fun_prop)
  obtain ⟨hw',hn'⟩ := hen (he _ _) h₃.self_of_nhds.2
  rw [he] at hw' hn'
  let A := fun q => G (w η,q)
  have hm' : Matched K n A (r η) :=
    ⟨hg' hpos,hw'.tiny,(show ContinuousAt (fun q => (w η,q)) (r η) by fun_prop).eventually hs'⟩
  have hj : Chart K S n O (A ∘ ψ) := by
    refine ⟨hm,ho,hm'.comp hψ rfl,?_,hw',hn'⟩
    filter_upwards [h₃] with v hv
    rw [← show b (w η,ψ v) = arc ((A ∘ ψ) v) from he _ _]
    exact hv.2
  exact ⟨⟨_,_,_,_,hj⟩,rfl⟩

end AbelChebyshev.Pulse
end

module

public import Abel.Unfold.Section

/-!
# Inserting a prescribed contact from excess order at infinity
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global
open Unfold Inward Intercept Smooth

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {m k n : ℕ} {G : Args Y (m+k) → Coeff} {O : Line → Y}
  {K : Set ℂ} {S : Sites} {ε : ℝ}

theorem Chart.insert_contact (h : Chart K S n O G) (hk : 0 < k) (hK : IsCompact K)
    (l : ℕ) (he : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ Q : Stage K (insert (ρ,k) S) m, Close K l ε Q.base (G 0) := by
  let b := arc ∘ G
  let c := row (m+k) (b 0)
  have hc : c ≠ 0 := h.leading
  let A : Expansion b := h.expansion
  obtain ⟨v,hv,hr⟩ := solution (m:=m) (k:=k) A
  let z := fun ρ => (ρ,v ρ)
  let q := fun ρ => point (Y:=Y) m c ρ (v ρ)
  let γ := fun ρ => b (q ρ)
  have hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
  have hv' := hv.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have hr' := hr.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (0,0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hv'
  have hq : Tendsto q (𝓝[>] 0) (𝓝 0) := (point_near m c).comp hz
  have hg : Tendsto γ (𝓝[>] 0) (𝓝 (b 0)) := h.family.plot.reg.continuousAt.tendsto.comp hq
  have ho : ∀ᶠ ρ in 𝓝[>] 0, analyticOrderAt (Inward.D (γ ρ)) ρ = k := by
    filter_upwards [hz.eventually (actual_order A hc),hp,hg.eventually h.window.tiny.near,hr']
      with ρ ht hp hg hr
    exact ht hp hg hr
  have hj : ∀ᶠ ρ in 𝓝[>] 0, Pins S (γ ρ) := by
    filter_upwards [hq.eventually h.ordinary] with ρ hr
    exact (h.obs.zero _).mp hr
  have hu : ∀ᶠ ρ in 𝓝[>] 0, pin (2*m) (inner A (ρ,v ρ)) 0 = 0 := by
    filter_upwards [hz.eventually (blown A),hp,hq.eventually h.free,hq.eventually h.same_ends]
      with ρ ht hp hr he
    apply ((ht hp).vanish_iff he (by have := h.le; omega)).mp
    have h₀ : readings O m (γ ρ) = 0 :=
      read_lower (c:=c) (ρ:=ρ) (v:=v ρ) (q:=(0:Args Y m)) hr
    exact fun i hi => congrFun (congrArg Prod.snd h₀) ⟨i,hi⟩
  have hw : ∀ᶠ ρ in 𝓝[>] 0, Window (insert (ρ,k) S) (γ ρ) 0 :=
    h.window.insert h.obs.finite hg hj hp (scaled_exclusion A hc hv' hu hr')
      (far_region A hv' hc) hk ho
  have hn : ∀ᶠ ρ in 𝓝[>] 0, coeffs c (v ρ) ⟨0,hk⟩ ≠ 0 :=
    hv'.eventually (((contDiff_pi.mp (coeffs_reg k c) ⟨0,hk⟩).continuous.continuousAt).eventually_ne
      (coeffs_zero hc hk))
  filter_upwards [hw,hp,hz.eventually (actual_root A),hr',hq.eventually h.family.near,
    hq.eventually h.free.eventually_nhds,hq.eventually h.free,hn,
    hq.eventually (h.family.plot.close hK l he)] with ρ hw hp ha hr hm ht hh hn hu
  obtain ⟨Q,hQ⟩ := rechart (m:=m) h hp (ha hp hr) hm ht hw (read_leading hk hp hh hn)
  exact ⟨Q,by rw [hQ]; exact hu⟩

attribute [local instance] Stage.add Stage.mod Stage.complete

theorem Stage.insert_contact (P : Stage K S (m+k)) (hk : 0 < k) (hK : IsCompact K)
    (l : ℕ) (he : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ Q : Stage K (insert (ρ,k) S) m, Close K l ε Q.base P.base :=
  P.chart.insert_contact hk hK l he

end AbelChebyshev.Global
end

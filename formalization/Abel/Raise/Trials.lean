module

public import Abel.Raise.System

/-!
# Uniform root exclusion and exact end order

First obtain regular zeros of the actual observations. These give the
vanishing Taylor rows needed for one-sided stability. The three amplitude
ranges then give a window on the whole positive half-line.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Raise
open Global Intercept Smooth Inward Pulse

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {K : Set ℂ} {S : Sites} {O : Line → Y} {m n : ℕ} {G : Args Y m → Coeff}
  {u : Controls m} {A : ℝ} {r : ℝ → State Y m}

local notation "c₀" => row m (arc (G 0))

namespace Response
variable (H : Response n G A u)
include H

theorem outer (hr : Tendsto r (𝓝[>] 0) (𝓝 (0,u))) :
    ClearFar (𝓝[>] 0) (fun ρ => curve n G (ρ,r ρ)) id := by
  let l := (𝓝[>] (0:ℝ)) ×ˢ (𝓝 ((0:ℝ),(0:ℝ)))
  have ha : Tendsto (fun z : ℝ × ℝ × ℝ => z.2) l (𝓝 (0,0)) := tendsto_snd
  have ht : Tendsto (fun z : ℝ × ℝ × ℝ => ((z.2.1,r z.1),z.2.2)) l (𝓝 ((0,0,u),0)) :=
    ((continuousAt_fst.tendsto.comp ha).prodMk_nhds (hr.comp tendsto_fst)).prodMk_nhds
      (continuousAt_snd.tendsto.comp ha)
  have hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
  filter_upwards [ht.eventually H.far,tendsto_fst.eventually hp] with z hz hp h he
  change z.1 = z.2.1*z.2.2 at he
  have ha : 0 < z.2.2 := pos_of_mul_pos_right (he ▸ hp) h.le
  have hh := hz h ha
  rw [← he] at hh
  exact hh

theorem inner (hr : Tendsto r (𝓝[>] 0) (𝓝 (0,u))) (hh : Hit (2*(m+1)) (H.F (0,0,u)) 0)
    (hj : ∀ᶠ ρ in 𝓝[>] 0, pin (2*(m+1)) (H.F (ρ,r ρ)) 0 = 0) :
    ∀ x, 0 ≤ x → CheckAt (𝓝[>] 0) (fun ρ => curve n G (ρ,r ρ)) id ∅ x := by
  intro x hx
  have ht := ((locations hr).comp (tendsto_fst (g:=𝓝 x))).prodMk_nhds tendsto_snd
  have hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
  rcases hx.eq_or_lt with rfl|hx
  · refine CheckAt.hit (c:=fun ρ => ρ^(2*m)) (locations hr) H.reg hh hj
      (hp.mono fun _ h => pow_ne_zero _ h.ne') ?_ (fun h => (lt_irrefl _ h).elim)
    filter_upwards [ht.eventually H.eq,tendsto_fst.eventually hp] with z hz hp
    exact hz hp
  filter_upwards [ht.eventually (H.middle x hx),tendsto_fst.eventually hp] with z hz hp hx he
  exact (hz hp hx he).elim

theorem trials [CompleteSpace Y] (hK : Region K) (h : Chart K S n O G) (hm : 5 ≤ m)
    (ha : A ≠ 0) (hu : u = solve m n c₀ A) :
    ∃ r : ℝ → State Y m, Tendsto r (𝓝[>] 0) (𝓝 (0,u)) ∧
      ∀ᶠ ρ in 𝓝[>] 0, Trial S n O G ρ (r ρ) := by
  obtain ⟨r,hr,he⟩ := H.scaled_root h hm ha hu
  have ht := H.actual_root hK h hm hr he
  let b := fun ρ => curve n G (ρ,r ρ)
  have hn : m ≤ n := by have := h.le; omega
  have hc : Tendsto b (𝓝[>] 0) (𝓝 (arc (G 0))) := curve_limit h.family.plot hm hn hr
  have hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
  have hq : ∀ᶠ ρ in 𝓝[>] 0, Prepared (n+1) (b ρ) :=
    (curve_ready hK h.family hm hn hr).mono fun _ hv => hv.self_of_nhds
  have hb : ∀ᶠ ρ in 𝓝[>] 0, Blown (b ρ) ρ (ρ^(2*m)) (H.F (ρ,r ρ)) (m+1) :=
    (((locations hr).eventually H.blown).and hp).mono fun _ hh => hh.1 hh.2
  have hj : ∀ᶠ ρ in 𝓝[>] 0, Pins S (b ρ) :=
    ht.mono fun _ hv => (h.obs.zero _).mp (congrArg Prod.fst hv.zero)
  have hz : ∀ᶠ ρ in 𝓝[>] 0, pin (2*(m+1)) (H.F (ρ,r ρ)) 0 = 0 := by
    filter_upwards [hb,hq,ht] with ρ hb hq ht
    exact (hb.vanish_iff hq (by omega)).mp
      (fun i hi => congrFun (congrArg Prod.snd ht.zero) ⟨i,hi⟩)
  have hh := H.hit h.leading ha hu
  have hw := h.window.keep h.obs.finite hc hj hp (H.inner hr hh hz) (H.outer hr)
  refine ⟨r,hr,?_⟩
  filter_upwards [hw,ht,hb,hq,hz,(locations hr).eventually (hh.near H.reg)]
    with ρ hw ht hb hq hz hh
  exact ⟨hw,hb.leading hq (hh hz),ht⟩

theorem extend_stage [CompleteSpace Y] (hK : Region K) (h : Chart K S n O G) (hm : 5 ≤ m)
    (ha : A ≠ 0) (hu : u = solve m n c₀ A) {l : ℕ} (hl : l+2 ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : Stage K S (m+1), Close K l ε Q.base (G 0) := by
  obtain ⟨_,hr,ht⟩ := H.trials hK h hm ha hu
  exact from_trials hK h hl he hr ht

end Response
end AbelChebyshev.Raise
end

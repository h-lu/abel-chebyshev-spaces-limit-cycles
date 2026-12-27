module

public import Abel.Pulse.Budget

/-!
# A sufficient condition for the one-row extension

The remaining equations use the compactly supported real profiles at
regularization parameter zero. All errors are controlled jointly in
the smoothing parameter and the unknown coordinates.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Pulse
open Global Inward Intercept

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {K : Set ℂ} {S : Sites} {m n l : ℕ} {ε ρ : ℝ} {O : Line → Y}
  {G : Args Y m → Coeff} {r : State Y m}

structure Trial (S : Sites) (n : ℕ) (O : Line → Y) (G : Args Y m → Coeff)
    (ρ : ℝ) (r : State Y m) : Prop where
  window : Window S (arc (trial n G ρ 0 r)) 0
  leading : row (m+1) (arc (trial n G ρ 0 r)) ≠ 0
  root : Root (readings O (m+1) ∘ arc ∘ trial n G ρ 0) r

theorem Trial.restore (t : Trial S n O G ρ r) (h : Chart K S n O G)
    (hρ : localized K ρ) (hg : Matched K n G (point ρ r))
    (hb : ∀ᶠ z : ℝ × State Y m in 𝓝 (0,r), 0 < z.1 →
      Close K l ε (trial n G ρ z.1 z.2) (G 0)) :
    ∃ Q : Stage K S (m+1), Close K l ε Q.base (G 0) := by
  obtain ⟨ψ,hψ,hq⟩ := smooth_stage (E:=State Y m) (G:=G ∘ point ρ) (p:=r) (m:=m) (n:=n) hρ (hg.comp (point_at ρ).contDiffAt rfl)
    (e:=fun q : State Y m => q.2.2) (by fun_prop) h.obs h.le t.window t.leading t.root
  have ht : Tendsto (fun η => (η,ψ η)) (𝓝 0) (𝓝 (0,r)) := tendsto_id.prodMk_nhds hψ
  obtain ⟨η,⟨Q,he⟩,hp,hc⟩ :=
    (hq.and (eventually_mem_nhdsWithin.and ((ht.eventually hb).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨Q,by rw [he]; exact hc hp⟩

theorem from_trials (hK : Region K) (h : Chart K S n O G)
    (hl : l+2 ≤ m) (he : 0 < ε) {v : Vec m} {e : ℝ} {u : ℝ → State Y m}
    (hu : Tendsto u (𝓝[>] 0) (𝓝 (0,v,e)))
    (ht : ∀ᶠ ρ in 𝓝[>] (0:ℝ), Trial S n O G ρ (u ρ)) :
    ∃ Q : Stage K S (m+1), Close K l ε Q.base (G 0) := by
  have hn : m ≤ n := by have := h.le; omega
  have hp : Tendsto (fun ρ => point ρ (u ρ)) (𝓝[>] 0) (𝓝 0) :=
    (point_lim v e).comp ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hu)
  obtain ⟨ρ,t,hρ,hg,hb⟩ := (ht.and ((localized_near hK).and
    ((hp.eventually h.family.near).and (trial_near hK h.family.plot hn hl he hu)))).exists
  exact t.restore h hρ hg hb

end AbelChebyshev.Pulse
end

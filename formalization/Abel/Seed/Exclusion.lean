module

public import Abel.Seed.Positive

/-!
# Global zero exclusion for the initial family
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Inward Intercept

theorem end_pos :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), 0 < z.2 →
      0 < row 5 (line (tuned z.1 z.2)) ∧
      ∀ h ∈ Ioc 0 d, 0 < Inward.D (line (tuned z.1 z.2)) h := by
  have ht : Tendsto (fun v : (ℝ × ℝ) × ℝ => (tuned v.1.1 v.1.2,v.2))
      (𝓝 ((0,0),0)) (𝓝 (0,0)) :=
    (tuned_near.comp (continuous_fst.tendsto ((0,0),(0:ℝ)))).prodMk_nhds
      (continuous_snd.tendsto _)
  have he := top_pos.and (ht.eventually (chart.eq.and (chart.reg.eventually (by simp))))
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨a,b,hab,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨d,hd,hb⟩ := exists_between hab.2
  refine ⟨d,hd,?_⟩
  filter_upwards [hU,tuned_near.eventually prepared,tuned_rows,tuned_near.eventually chart.near]
    with z hz hp hr ht he
  let f := difference (tuned z.1 z.2)
  have hv' (t : ℝ) (h₁ : t ∈ Icc 0 d) :=
    h (a:=(z,t)) ⟨hz,hv ⟨hab.1.trans_le h₁.1,h₁.2.trans_lt hb⟩⟩
  have ha : AnalyticOnNhd ℝ f (Icc 0 d) :=
    fun t h₁ => regular_slice (hv' t h₁).2.2
  have hn : ∀ t ∈ Icc 0 d, 0 < iteratedDeriv 10 f t :=
    fun t h₁ => (hv' t h₁).1 h₁.1 he
  have hh := positive_from_jet hd ha (hp.vanish_of_extends (m:=5) (by decide) hr ht) hn
  constructor
  · erw [row,ht.jet,taylor]
    exact div_pos (hn 0 (left_mem_Icc.mpr hd.le)) (by positivity)
  · intro t h₁
    rw [(hv' t (Ioc_subset_Icc_self h₁)).2.1 h₁.1]
    exact hh t h₁

structure Initial (β : Line) : Prop where
  prep : Prepared 8 β
  vanishes : ∀ i < 5, row i β = 0
  pos : 0 < row 5 β
  strict : ∀ r : Coord, r.val < 1 → 0 < contrast β r

theorem initial_near :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), Initial (line (tuned l e)) := by
  obtain ⟨d,hd,he⟩ := end_pos
  have h := he.and (tuned_rows.and (tuned_near.eventually prepared))
  rw [nhds_prod_eq] at h
  filter_upwards [comparison_pos (rim_lt hd),h.curry.filter_mono nhdsWithin_le_nhds] with l hc hl
  filter_upwards [hc,hl.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with e hc h he
  obtain ⟨hp,hr,hs⟩ := h
  obtain ⟨hn,hq⟩ := hp he
  refine ⟨hs,hr,hn,fun r h₁ => ?_⟩
  rcases le_or_gt r.val (rim d).val with h|h
  · exact hc r h
  have h₀ : 0 < (rim d).val := by simp only [rim]; positivity
  obtain ⟨y,hy,rfl⟩ := above hd (r:=r) ⟨by linarith,h₁⟩ h
  have hm := hq y (Ioo_subset_Ioc_self hy)
  erw [Inward.D,hs.small.compare] at hm
  have hu := (div_pos_iff_of_pos_right (hs.small.den_pos _)).mp hm
  exact pos_of_mul_pos_right hu (by positivity)

theorem Initial.no_other {β : Line} (h : Initial β) {x : ℝ} :
    gap β x = 0 ↔ x = 0 := by
  rw [h.prep.small.gap_zero]
  exact or_iff_left (h.strict (coord x) (inside_coord x).2).ne'

end AbelChebyshev.Seed
end

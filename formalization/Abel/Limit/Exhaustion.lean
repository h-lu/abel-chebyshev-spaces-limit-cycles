module

public import Abel.Limit.Chain

/-!
# The complete zero set in the limit

On each fixed range h ≥ 2^(-n) the limiting coefficient is within
the stability radius of stage n. To apply that stability statement,
first pass each prescribed vanishing jet to the limit.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global.Chain
open Inward Intercept Smooth

variable {k : ℕ → ℕ} {L : ℕ → ℝ} (P : Chain k L)
  {β : Line} {g : Profile} {x T : ℝ}

def values (n : ℕ) := 1/P.node n

theorem values_pos (n : ℕ) : 0 < P.values n := one_div_pos.mpr (P.pos _)
theorem values_large (n : ℕ) : L n < P.values n := (P.next n).large

theorem values_mono : StrictMono P.values :=
  fun _ _ hij => one_div_lt_one_div_of_lt (P.pos _) (P.decreases.1 hij)

theorem values_limit : Tendsto P.values atTop atTop := by
  unfold values; simp only [one_div]
  exact tendsto_inv_nhdsGT_zero.comp P.decreases.2

variable (ht : Tendsto P.lines atTop (𝓝 β))
include ht

theorem tiny : Tiny β := ((P.p 0).guard β (P.in_radius ht 0)).1

theorem vanishes (n : ℕ) : Pins (P.sites n) β := by
  intro v hv
  have hp := ((P.window n).exact v hv).1
  have hd := (pin_reg ((P.tiny ht).reg hp) v.2).continuousAt.tendsto.comp ht
  refine tendsto_nhds_unique hd (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with i hi
  exact ((P.window i).tiny.pins (P.window i).exact v (P.sites_mono hi hv)).symm

theorem window_limit (n : ℕ) : Window (P.sites n) β (border n) :=
  ((P.p n).guard β (P.in_radius ht n)).2 (P.vanishes ht n)

theorem sep : Separate β := (P.window_limit ht 0).sep

theorem matched : InwardMatch β := by
  have hb := (P.tiny ht).small
  have hc := (hb.contrast_reg.continuousAt.tendsto.comp ht)
  have he := (ContinuousMap.evalCLM ℝ high).continuous.tendsto (contrast β)
  refine ⟨hb,P.sep ht low (by norm_num [low]),?_⟩
  exact tendsto_nhds_unique (he.comp hc) (tendsto_const_nhds.congr fun i => (P.high_eq i).symm)

theorem exact (n : ℕ) : analyticOrderAt (gap β) (P.values n) = k n := by
  rw [values,← (P.tiny ht).order_eq (P.pos n)]
  exact ((P.window_limit ht (n+1)).exact _ (P.member n)).2.2

theorem no_extra {h : ℝ} (hp : 0 < h) (hz : Inward.D β h = 0) : h ∈ range P.node := by
  obtain ⟨n,hn⟩ := (border_limit.eventually (gt_mem_nhds hp)).exists
  obtain ⟨j,hj⟩ := (P.window_limit ht n).clear h hp hn.le hz
  exact P.known n hj

theorem all_zeros (hx : gap β x = 0) : x ∈ insert (0:ℝ) (range P.values) := by
  rcases le_or_gt x 0 with h|h
  · have hs : (coord x).val ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _)
    exact .inl ((((P.tiny ht).small.gap_zero _).mp hx).resolve_right (P.sep ht _ hs).ne')
  have hp := one_div_pos.mpr h
  obtain ⟨n,hn⟩ := P.no_extra ht hp (by rw [(P.tiny ht).small.D_eq hp,one_div_one_div,hx])
  exact .inr ⟨n,by rw [values,hn,one_div_one_div]⟩

omit ht in
theorem physical (hT : 0 < T) (hg : Tendsto P.lines atTop (𝓝 (Inward.restrict g)))
    (hk : ∀ n, 1 ≤ k n) :
    domain T (A T) (B T g) = univ ∧ AtOrder T (A T) (B T g) 0 2 ∧
    closed T (A T) (B T g) = insert 0 (range P.values) ∧
    ∀ n, Cycle T (A T) (B T g) (P.values n) (k n) ∧
      leadingSign T (A T) (B T g) (P.values n) (k n) =
        (-1:ℝ)^(∑ j ∈ Finset.range (n+1), k j) := by
  have hm := P.matched hg
  have hd := hm.domain_eq hT
  have ho (n) := (hm.order hT (hk n) (P.exact hg n)).1
  obtain ⟨hz,hs⟩ := hm.origin hT (P.sep hg zero le_rfl)
  have hc : closed T (A T) (B T g) = insert 0 (range P.values) := by
    ext x
    constructor
    · exact fun hx => P.all_zeros hg ((hm.closed_iff hT x).mp hx)
    rintro (rfl|⟨n,rfl⟩)
    · exact hz.1.1
    exact (ho n).1.1
  exact ⟨hd,hz,hc,fun n => ⟨⟨(P.values_pos n).ne',ho n⟩,
    sequence_signs (facts hT g) hd hz hs P.values_mono P.values_pos hc ho n⟩⟩

end AbelChebyshev.Global.Chain
end

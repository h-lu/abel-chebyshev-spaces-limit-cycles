module

public import Abel.Inward.Flow

/-!
# Exact open range of either inward endpoint map
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Inward
open Arc

theorem neg_coord (x : ℝ) : (coord (-x)).val = -(coord x).val := by
  simp [coord,neg_div]

theorem positive_limit : Tendsto (fun h : ℝ => coord (1/h)) (𝓝[>] 0) (𝓝 high) := by
  have ht : Tendsto rim (𝓝[>] 0) (𝓝 high) := by
    simpa only [rim_zero] using rim_cont.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  exact ht.congr' (eventually_mem_nhdsWithin.mono (fun _ h => rim_eq h))

theorem negative_limit : Tendsto (fun h : ℝ => coord (-(1/h))) (𝓝[>] 0) (𝓝 low) := by
  apply tendsto_subtype_rng.mpr
  simp only [neg_coord]
  exact (continuous_subtype_val.tendsto high |>.comp positive_limit).neg

variable {g : Arc 1}

theorem Valid.continuous (hg : Valid g) : Continuous (terminal g) := by
  rw [funext hg.output_eq]; exact hg.output_cont.comp coord_cont

theorem Valid.output_finite (hg : Valid g) {r : Coord} (hr : Inside r) :
    output g r = terminal g (amp r) := by rw [hg.output_eq,coord_amp hr]

theorem Valid.limits (hg : Valid g) :
    Tendsto (fun h : ℝ => terminal g (-(1/h))) (𝓝[>] 0) (𝓝 (output g low)) ∧
    Tendsto (fun h : ℝ => terminal g (1/h)) (𝓝[>] 0) (𝓝 (output g high)) := by
  simp only [hg.output_eq]
  exact ⟨(hg.output_cont.tendsto _).comp negative_limit,
    (hg.output_cont.tendsto _).comp positive_limit⟩

theorem Valid.between (hg : Valid g) (x : ℝ) :
    terminal g x ∈ Ioo (output g low) (output g high) := by
  have ht : Tendsto (fun h : ℝ => 1/h) (𝓝[>] 0) atTop := by
    simpa only [one_div] using! (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝[>] 0) from tendsto_id).inv_tendsto_nhdsGT_zero
  refine ⟨lt_of_le_of_lt ?_ (hg.mono (sub_one_lt x)),
    lt_of_lt_of_le (hg.mono (lt_add_one x)) ?_⟩
  · exact le_of_tendsto hg.limits.1 ((ht.eventually (eventually_ge_atTop (-(x-1)))).mono
      fun _ h => hg.mono.monotone (neg_le.mp h))
  · exact ge_of_tendsto hg.limits.2 ((ht.eventually (eventually_ge_atTop (x+1))).mono
      fun _ h => hg.mono.monotone h)

theorem Valid.range (hg : Valid g) :
    Set.range (terminal g) = Ioo (output g low) (output g high) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact hg.between x
  intro y hy
  obtain ⟨h,hh⟩ := (hg.limits.1.eventually (gt_mem_nhds hy.1)).exists
  obtain ⟨t,ht⟩ := (hg.limits.2.eventually (lt_mem_nhds hy.2)).exists
  exact intermediate_value_univ (-(1/h)) (1/t) hg.continuous ⟨le_of_lt hh,le_of_lt ht⟩

end AbelChebyshev.Inward
end

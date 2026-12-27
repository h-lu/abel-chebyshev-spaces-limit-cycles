module

public import Abel.Seed.First

/-!
# Positivity through the negative end and on ordinary compact ranges
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Arc Inward Intercept

theorem enter {F : ℝ → Line} {v : Line} {K : Set Coord}
    (hK : IsCompact K) (hd : HasDerivAt F v 0)
    (hn : ∀ r ∈ K, 0 ≤ F 0 r) (hp : ∀ r ∈ K, 0 < F 0 r ∨ 0 < v r) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ r ∈ K, 0 < F e r := by
  have he : ∀ᶠ w : Line × Line in 𝓝 (F 0,v), ∀ r ∈ K, 0 < w.1 r ∨ 0 < w.2 r := by
    apply hK.eventually_forall_of_forall_eventually
    intro r hr
    rcases hp r hr with h|h
    · have hc : ContinuousAt (fun w : (Line × Line) × Coord => w.1.1 w.2) ((F 0,v),r) := by
        fun_prop
      exact (hc.eventually (lt_mem_nhds h)).mono fun _ h => .inl h
    · have hc : ContinuousAt (fun w : (Line × Line) × Coord => w.1.2 w.2) ((F 0,v),r) := by
        fun_prop
      exact (hc.eventually (lt_mem_nhds h)).mono fun _ h => .inr h
  have ht := (hd.continuousAt.continuousWithinAt (s:=Ioi 0)).tendsto.prodMk_nhds
    hd.tendsto_slope_zero_right
  filter_upwards [ht.eventually he,self_mem_nhdsWithin] with e he he'
  change 0 < e at he'
  intro r hr
  rcases he r hr with h|h
  · exact h
  simp only [zero_add,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply] at h
  exact (hn r hr).trans_lt (sub_pos.mp (pos_of_mul_pos_right h (inv_pos.mpr he').le))

def core (c : ℝ) := {r : Coord | r.val ≤ c}

theorem compact_core (c : ℝ) : IsCompact (core c) :=
  (isClosed_le continuous_subtype_val continuous_const).isCompact

theorem core_pos {c : ℝ} (hc : c < 1) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ r ∈ core c, 0 < M l r := by
  have h₀ : M 0 low = 0 := by
    rw [M_zero,integral_low,← M_zero]; exact M_high.self_of_nhds
  have he (r : Coord) (hr : r ∈ core c) : r = low ∨ 0 < M 0 r := by
    rcases r.property.1.eq_or_lt with h|h
    · exact Or.inl (Subtype.ext h.symm)
    exact .inr (by rw [M_zero]; exact integral_pos (by decide) ⟨h,lt_of_le_of_lt hr hc⟩)
  apply enter (compact_core c) M_deriv.differentiableAt.hasDerivAt
  · intro r hr
    rcases he r hr with rfl|h
    · exact h₀.ge
    · exact h.le
  intro r hr
  rcases he r hr with rfl|h
  · exact .inr M_slope
  · exact .inl h

theorem comparison_pos {c : ℝ} (hc : c < 1) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ r ∈ core c, 0 < comparison l e r := by
  filter_upwards [core_pos hc,first_variation.filter_mono nhdsWithin_le_nhds,
    comparison_zero.filter_mono nhdsWithin_le_nhds] with l hl hd hz
  apply enter (compact_core c) hd
  · intro r _; rw [hz]; exact le_rfl
  exact fun r hr => .inr (add_pos (hl r hr) (hl r hr))

theorem rim_lt {d : ℝ} (hd : 0 < d) : (rim d).val < 1 := by
  rw [rim_eq hd]
  exact (inside_coord _).2

theorem above {d : ℝ} (hd : 0 < d) {r : Coord} (hr : Inside r)
    (hh : (rim d).val < r.val) :
    ∃ h ∈ Ioo 0 d, r = rim h := by
  have hp : 0 < r.val := lt_trans (show 0 < (rim d).val by unfold rim; dsimp; positivity) hh
  have hx : 0 < amp r := div_pos hp (Real.sqrt_pos.mpr (sub_pos.mpr (inside_iff.mp hr)))
  let h := 1/amp r
  have h₁ : 0 < h := one_div_pos.mpr hx
  have he : rim h = r := by rw [rim_eq h₁,show 1/h = amp r by simp [h],coord_amp hr]
  refine ⟨h,⟨h₁,?_⟩,he.symm⟩
  by_contra! h₂
  rw [← he] at hh
  exact hh.not_ge (one_div_le_one_div_of_le (by positivity : 0 < Real.sqrt (1+d^2))
    (Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ hd.le h₂ _))))

end AbelChebyshev.Seed
end

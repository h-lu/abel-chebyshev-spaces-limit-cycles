module

public import Abel.Return
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.Compact

/-!
# Strict barriers and uniqueness of a transverse crossing

Only inward derivatives are needed. This also applies at the ends of a
restricted solution segment.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace AbelChebyshev
variable {f : ℝ → ℝ} {a b : ℝ}

theorem barrier (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (ha : 0 ≤ f a)
    (hd : ∀ t ∈ Ico a b, f t = 0 → ∃ v, 0 < v ∧ HasDerivWithinAt f v (Icc a b) t) :
    0 ≤ f b := by
  by_contra! hb
  obtain ⟨x,hx,hx0⟩ := intermediate_value_Icc' hab hc (show (0:ℝ) ∈ Icc (f b) (f a) from ⟨hb.le,ha⟩)
  have hk : IsCompact (Icc a b ∩ f ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t,⟨⟨hat,htb⟩,ht⟩,hmax⟩ := hk.exists_isGreatest ⟨x,hx,hx0⟩
  change f t = 0 at ht
  have htb' := htb.lt_of_ne (fun e => hb.ne (e ▸ ht))
  obtain ⟨v,hv,hdv⟩ := hd t ⟨hat,htb'⟩ ht
  have hd' : HasDerivWithinAt f v (Ioi t) t := by
    apply hdv.mono_of_mem_nhdsWithin
    exact mem_of_superset (Ioo_mem_nhdsGT htb') fun _ h => ⟨hat.trans h.1.le,h.2.le⟩
  have he := ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd').eventually
    (lt_mem_nhds hv)
  -- Take the point on the right, where the local slope is positive.
  have hm : ∀ᶠ s in 𝓝[>] t, s ∈ Ioo t b := Ioo_mem_nhdsGT htb'
  obtain ⟨s,hs,hv'⟩ := (hm.and he).exists
  change 0 < slope f t s at hv'
  rw [slope_def_field,ht, sub_zero,lt_div_iff₀ (sub_pos.mpr hs.1),zero_mul] at hv'
  obtain ⟨z,hz,heq⟩ := intermediate_value_Icc' hs.2.le
    (hc.mono (Icc_subset_Icc (hat.trans hs.1.le) le_rfl))
    (show (0:ℝ) ∈ Icc (f b) (f s) from ⟨hb.le,hv'.le⟩)
  exact (hs.1.trans_le hz.1).not_ge (hmax ⟨⟨hat.trans (hs.1.le.trans hz.1),hz.2⟩,heq⟩)

theorem strict_barrier (hab : a < b) (hc : ContinuousOn f (Icc a b)) (ha : 0 ≤ f a)
    (hd : ∀ t ∈ Icc a b, f t = 0 → ∃ v, 0 < v ∧ HasDerivWithinAt f v (Icc a b) t) :
    0 < f b := by
  have hn (t) (ht : t ∈ Icc a b) : 0 ≤ f t := by
    have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    apply barrier ht.1 (hc.mono hs) ha
    intro u hu he
    obtain ⟨v,hv,hdv⟩ := hd u (hs (Ico_subset_Icc_self hu)) he
    exact ⟨v,hv,hdv.mono hs⟩
  refine (hn b (right_mem_Icc.mpr hab.le)).lt_of_ne ?_
  intro hb
  obtain ⟨v,hv,hdv⟩ := hd b (right_mem_Icc.mpr hab.le) hb.symm
  have hd' : HasDerivWithinAt f v (Iio b) b :=
    hdv.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Icc_self)
  have he := ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl b)).mp hd').eventually
    (lt_mem_nhds hv)
  have hm : ∀ᶠ s in 𝓝[<] b, s ∈ Ioo a b := Ioo_mem_nhdsLT hab
  obtain ⟨s,hs,hv'⟩ := (hm.and he).exists
  change 0 < slope f b s at hv'
  rw [slope_def_field,← hb,sub_zero,lt_div_iff_of_neg (sub_neg.mpr hs.2),zero_mul] at hv'
  exact hv'.not_ge (hn s (Ioo_subset_Icc_self hs))

theorem crossing_unique (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Icc a b, f t = 0 → ∃ v, 0 < v ∧ HasDerivWithinAt f v (Icc a b) t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (es : f s = 0) (et : f t = 0) :
    s = t := by
  have haux {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (ex : f x = 0)
      (ey : f y = 0) : ¬x < y := by
    intro hxy
    have hi := Icc_subset_Icc hx.1 hy.2
    refine ey.not_gt (strict_barrier hxy (hc.mono hi) ex.ge ?_)
    intro z hz he
    obtain ⟨v,hv,hdv⟩ := hd z (hi hz) he
    exact ⟨v,hv,hdv.mono hi⟩
  exact le_antisymm (not_lt.mp (haux ht hs et es)) (not_lt.mp (haux hs ht es et))

end AbelChebyshev
end

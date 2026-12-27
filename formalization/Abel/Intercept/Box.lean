module

public import Abel.Intercept.Field

/-!
# Positive trajectories crossing a small fixed time section

A first-exit argument keeps the entire segment in the intercept
chart. In particular the value at the section is determined by a
single scalar equation.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Intercept
open Arc Inward

structure Box (a : ℝ) (g : ℝ → ℝ) (Z : ℝ × ℝ → ℝ) (d b : ℝ) : Prop where
  pos : 0 < b
  time : d ∈ Ioo (0:ℝ) 1
  wall : ∀ t ∈ Icc 0 d, b^2/8 < Z (t,b)
  along : ∀ t ∈ Icc 0 d, ∀ y ∈ Ioc 0 b, Invariant a g Z t y
  zero : Z (d,0) = -d
  cont : ContinuousOn (fun y => Z (d,y)) (Icc 0 b)
  slope : ∀ y ∈ Ioc 0 b, 0 < deriv (fun z => Z (d,z)) y

variable {a d b t u : ℝ} {g y : ℝ → ℝ} {Z : ℝ × ℝ → ℝ}

theorem Box.mono (h : Box a g Z d b) : StrictMonoOn (fun z => Z (d,z)) (Icc 0 b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cont
  rw [interior_Icc]
  exact fun _ hz => h.slope _ (Ioo_subset_Ioc_self hz)

theorem Box.root (h : Box a g Z d b) : ∃ z ∈ Ioo 0 b, Z (d,z) = 0 := by
  have hp := h.wall d (right_mem_Icc.mpr h.time.1.le)
  exact intermediate_value_Ioo h.pos.le h.cont (show (0:ℝ) ∈ Ioo (Z (d,0)) (Z (d,b)) by
    rw [h.zero]
    exact ⟨neg_neg_of_pos h.time.1,lt_of_le_of_lt (by positivity) hp⟩)

def Reciprocal (a : ℝ) (g : ℝ → ℝ) (t d : ℝ) (y : ℝ → ℝ) :=
  ∀ s ∈ Icc t d, 0 < y s ∧ HasDerivWithinAt y (den a g s (y s)/y s) (Icc t d) s

theorem Box.conserve (h : Box a g Z d b) (ht : t ∈ Icc 0 d) (hy : Reciprocal a g t d y)
    (hu : u ∈ Icc t d) (hb : ∀ s ∈ Icc t u, y s ≤ b) :
    Z (u,y u) = Z (t,y t) := by
  have hd (s : ℝ) (hs : s ∈ Icc t u) :
      HasDerivWithinAt (fun v => Z (v,y v)) 0 (Icc t u) s := by
    obtain ⟨hp,hv⟩ := hy s (Icc_subset_Icc_right hu.2 hs)
    obtain ⟨hd,he⟩ := h.along s ⟨ht.1.trans hs.1,hs.2.trans hu.2⟩ (y s) ⟨hp,hb s hs⟩
    have hq := HasDerivWithinAt.prodMk ((hasDerivAt_id' s).hasDerivWithinAt (s:=Icc t d)) hv
    rw [← he]
    exact (hd.hasFDerivAt.comp_hasDerivWithinAt (l:=Z) (l':=fderiv ℝ Z (s,y s)) s hq).mono
      (Icc_subset_Icc_right hu.2)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f':=fun _ => (0:ℝ)) hd (C:=0) (by simp) u (right_mem_Icc.mpr hu.1)
  rw [zero_mul] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

theorem Box.transport (h : Box a g Z d b) (ht : t ∈ Icc 0 d) (hy : Reciprocal a g t d y)
    (hb : y t < b) (hz : Z (t,y t) < b^2/8) :
    y d ∈ Ioc 0 b ∧ Z (d,y d) = Z (t,y t) := by
  have hc : ContinuousOn y (Icc t d) := fun s hs => (hy s hs).2.continuousWithinAt
  have hall : ∀ u ∈ Icc t d, y u ≤ b := by
    intro u hu
    by_contra! hh
    obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hu.1 (hc.mono (Icc_subset_Icc_right hu.2))
      (show b ∈ Icc (y t) (y u) from ⟨hb.le,hh.le⟩)
    have hk : IsCompact (Icc t d ∩ y ⁻¹' {b}) :=
      isCompact_Icc.of_isClosed_subset
        (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨s,⟨hs,he⟩,hm⟩ := hk.exists_isLeast ⟨v,Icc_subset_Icc_right hu.2 hv,hv'⟩
    change y s = b at he
    have hb' : ∀ w ∈ Icc t s, y w ≤ b := by
      intro w hw
      by_contra! hn
      have hwd := hw.2.trans hs.2
      obtain ⟨l,hl,hl'⟩ := intermediate_value_Ioo hw.1 (hc.mono (Icc_subset_Icc_right hwd))
        (show b ∈ Ioo (y t) (y w) from ⟨hb,hn⟩)
      exact (hl.2.trans_le hw.2).not_ge (hm ⟨⟨hl.1.le,hl.2.le.trans hwd⟩,hl'⟩)
    have he' := h.conserve ht hy hs hb'
    rw [he] at he'
    exact (h.wall s ⟨ht.1.trans hs.1,hs.2⟩).not_ge (he'.trans_lt hz).le
  have hd := right_mem_Icc.mpr ht.2
  exact ⟨⟨(hy d hd).1,hall d hd⟩,h.conserve ht hy hd hall⟩

theorem reciprocal_of_segment {X A B : ℝ → ℝ}
    (hX : Segment A B (Icc t d) X) (hp : ∀ s ∈ Icc t d, 0 < X s)
    (hA : ∀ s ∈ Icc t d, A s = a*s-1) (hB : ∀ s ∈ Icc t d, B s = -g s) :
    Reciprocal a g t d (fun s => 1/X s) := by
  intro s hs
  refine ⟨one_div_pos.mpr (hp s hs),?_⟩
  have hn := (hp s hs).ne'
  convert! (hasDerivWithinAt_const s (Icc t d) (1:ℝ)).div (hX s hs) hn using 1
  rw [hA s hs,hB s hs,den]
  field_simp
  ring

end AbelChebyshev.Intercept
end

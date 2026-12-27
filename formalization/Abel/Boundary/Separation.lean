module

public import Abel.Boundary.Log

/-!
# No matching endpoints at arbitrarily small starting height

Only the track with larger g at time zero needs to be estimated. At
contact with the comparison function the second height is determined
by the first one.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace AbelChebyshev.Boundary

variable {H : ℝ} {E : Type} [TopologicalSpace E]
  {P : Ramp H} {F G : Force E} {z : E} {y : ℝ × E} {X Y : ℝ → ℝ}

def Strict (B : Test P F G z) (y : ℝ × E) (u : ℝ) : Prop :=
  (∀ t ∈ Icc 0 B.d,
    0 < (F.a y.2 - G.a y.2)*(P.p t + u) + (F.g y.2 t - G.g y.2 t)) ∧
  ∀ t ∈ Icc B.d H,
    B.db t < F.a y.2 + F.g y.2 t / (P.p t + u) -
      (G.a y.2 + G.g y.2 t / (P.p t + u - y.1 * B.b t))

theorem Test.stable (B : Test P F G z) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y : ℝ × E in 𝓝 (0,z), ∀ u : ℝ, |u| < r → Strict B y u := by
  have he : ∀ᶠ w : (ℝ × E) × ℝ in 𝓝 ((0,z),0), ∀ t ∈ Icc 0 B.d,
      0 < (F.a w.1.2 - G.a w.1.2)*(P.p t + w.2) + (F.g w.1.2 t - G.g w.1.2 t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc : Continuous (fun v : ((ℝ × E) × ℝ) × ℝ =>
        (F.a v.1.1.2 - G.a v.1.1.2)*(P.p v.2 + v.1.2) +
          (F.g v.1.1.2 v.2 - G.g v.1.1.2 v.2)) := by fun_prop
    exact (hc.continuousAt (x:=(((0,z),0),t))).eventually
      (lt_mem_nhds (a:=0) (by simpa using B.early t ht))
  have hl : ∀ᶠ w : (ℝ × E) × ℝ in 𝓝 ((0,z),0), ∀ t ∈ Icc B.d H,
      B.db t < F.a w.1.2 + F.g w.1.2 t / (P.p t + w.2) -
        (G.a w.1.2 + G.g w.1.2 t / (P.p t + w.2 - w.1.1 * B.b t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hp := P.pos t ⟨B.hd.1.trans_le ht.1,ht.2⟩
    have hd := B.cont t ht
    have hb := (B.diff t ht).continuousAt
    have hc : ContinuousAt (fun v : ((ℝ × E) × ℝ) × ℝ =>
        F.a v.1.1.2 + F.g v.1.1.2 v.2 / (P.p v.2 + v.1.2) -
          (G.a v.1.1.2 + G.g v.1.1.2 v.2 / (P.p v.2 + v.1.2 - v.1.1.1 * B.b v.2)) -
          B.db v.2) (((0,z),0),t) := by
      fun_prop (disch := simpa using hp.ne')
    filter_upwards [hc.eventually (lt_mem_nhds (a:=0)
      (by simpa using sub_pos.mpr (B.late t ht)))] with v hv
    exact sub_pos.mp hv
  have hu : ∀ᶠ w : (ℝ × E) × ℝ in 𝓝 ((0,z),0), Strict B w.1 w.2 := he.and hl
  rw [nhds_prod_eq] at hu
  obtain ⟨A,hA,D,hD,hAD⟩ := eventually_prod_iff.mp hu
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hD
  refine ⟨r,hr,?_⟩
  filter_upwards [hA] with y hy u hu
  exact hAD hy (hr' (by rwa [Real.dist_eq,sub_zero]))

theorem Test.separate (B : Test P F G z) (hy : 0 < y.1)
    (hX : Track P F y X) (hY : Track P G y Y) (h₀ : X 0 = Y 0)
    (hB : ∀ t ∈ Icc 0 H, Strict B y (X t - P.p t)) : Y H < X H := by
  have il : Icc 0 B.d ⊆ Icc 0 H := Icc_subset_Icc le_rfl B.hd.2.le
  have ir : Icc B.d H ⊆ Icc 0 H := Icc_subset_Icc B.hd.1.le le_rfl
  have he : 0 ≤ X B.d - Y B.d := by
    apply barrier B.hd.1.le ((hX.cont.sub hY.cont).mono il) (sub_nonneg.mpr h₀.ge)
    intro t ht h
    have it := il (Ico_subset_Icc_self ht)
    have h₁ := (hB t it).1 t (Ico_subset_Icc_self ht)
    rw [add_sub_cancel] at h₁
    refine ⟨_,?_,((hX.diff t it).sub (hY.diff t it)).mono il⟩
    rw [← sub_eq_zero.mp h]
    have hp := hX.pos t it
    have hr : 0 < F.a y.2 + F.g y.2 t / X t - (G.a y.2 + G.g y.2 t / X t) := by
      field_simp
      linarith
    linarith [mul_pos hy hr]
  have hb : ContinuousOn B.b (Icc B.d H) :=
    fun t ht => (B.diff t ht).continuousAt.continuousWithinAt
  have hh : 0 ≤ X H - Y H - y.1 * B.b H := by
    apply barrier B.hd.2.le (((hX.cont.sub hY.cont).mono ir).sub (continuousOn_const.mul hb))
    · simpa only [Pi.sub_apply,Pi.mul_apply,B.first,mul_zero,sub_zero] using he
    intro t ht h
    have it := ir (Ico_subset_Icc_self ht)
    have h₂ := (hB t it).2 t (Ico_subset_Icc_self ht)
    change X t - Y t - y.1 * B.b t = 0 at h
    rw [add_sub_cancel,show X t - y.1 * B.b t = Y t by linarith] at h₂
    refine ⟨_,?_,(((hX.diff t it).sub (hY.diff t it)).mono ir).sub
      (((B.diff t (Ico_subset_Icc_self ht)).const_mul y.1).hasDerivWithinAt)⟩
    linarith [mul_lt_mul_of_pos_left h₂ hy]
  linarith [mul_pos hy B.last]

def Separated (P : Ramp H) (F G : Force E) (z : E) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ y : ℝ × E in 𝓝 (0,z), 0 < y.1 →
    ∀ X Y, Track P F y X → Track P G y Y → X 0 = Y 0 → X H = Y H →
      r ≤ X 0 ∧ P.p H + r ≤ X H

theorem Separated.symm (h : Separated P F G z) : Separated P G F z := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r,hr,?_⟩
  filter_upwards [h] with y hy hε X Y hX hY h₀ hH
  rw [h₀,hH]
  exact hy hε Y X hY hX h₀.symm hH.symm

theorem separated_of_lt (P : Ramp H) (hpos : 0 < F.g z 0) (hlt : G.g z 0 < F.g z 0) :
    Separated P F G z := by
  obtain ⟨B⟩ := log_test P hlt
  obtain ⟨r,hr,hs⟩ := B.stable
  refine ⟨r/4,by positivity,?_⟩
  filter_upwards [hs,P.approx hpos (show 0 < r/4 by positivity)]
    with y hs ha hε X Y hX hY h₀ hH
  have hp : r/2 ≤ X 0 := by
    by_contra! h
    apply hH.not_gt
    apply B.separate hε hX hY h₀
    intro t ht
    apply hs
    obtain ⟨hl,hu⟩ := abs_lt.mp (ha hε X hX t ht)
    rw [abs_lt]
    constructor <;> linarith [hX.start]
  have he := (abs_lt.mp (ha hε X hX H (right_mem_Icc.mpr P.h.le))).1
  constructor <;> linarith

/-- One positive forcing and an unequal pair suffice. -/
theorem separated (P : Ramp H) (hp : 0 < F.g z 0 ∨ 0 < G.g z 0) (hne : F.g z 0 ≠ G.g z 0) :
    Separated P F G z := by
  rcases hne.lt_or_gt with h | h
  · exact (separated_of_lt P (hp.elim (fun h' => h'.trans h) id) h).symm
  · exact separated_of_lt P (hp.elim id (fun h' => h'.trans h)) h

end AbelChebyshev.Boundary
end

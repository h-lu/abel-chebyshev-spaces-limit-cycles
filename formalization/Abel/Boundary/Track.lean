module

public import Abel.Comparison
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Comparison of one reciprocal half-trajectory

The forcing g may change sign. Positivity at the starting endpoint
suffices for the lower estimate even when the initial height is arbitrarily
small. All bounds apply to solutions already present on the whole half.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace AbelChebyshev.Boundary

structure Ramp (H : ℝ) where
  h : 0 < H
  p : ℝ → ℝ
  dp : ℝ → ℝ
  q : ℝ → ℝ
  diff : ∀ t, HasDerivAt p (dp t) t
  quotient : ∀ t, p t = t * q t
  cont : Continuous q
  pos : ∀ t ∈ Ioc 0 H, 0 < p t

structure Force (E : Type) [TopologicalSpace E] where
  a : E → ℝ
  g : E → ℝ → ℝ
  ca : Continuous a
  cg : Continuous (Function.uncurry g)

attribute [fun_prop] Force.ca Force.cg Ramp.cont

variable {H : ℝ} {E : Type} [TopologicalSpace E]
  {P : Ramp H} {F : Force E} {y : ℝ × E} {X : ℝ → ℝ} {z : E}

@[simp] theorem Ramp.zero (R : Ramp H) : R.p 0 = 0 := by rw [R.quotient,zero_mul]

@[fun_prop] theorem Ramp.continuous (R : Ramp H) : Continuous R.p :=
  continuous_iff_continuousAt.mpr fun t => (R.diff t).continuousAt

@[fun_prop] theorem Force.cont (G : Force E) {D : Type} [TopologicalSpace D]
    {x : D → E} {t : D → ℝ} (hx : Continuous x) (ht : Continuous t) :
    Continuous (fun v => G.g (x v) (t v)) :=
  G.cg.comp (hx.prodMk ht)

structure Track (P : Ramp H) (F : Force E) (y : ℝ × E) (X : ℝ → ℝ) : Prop where
  pos : ∀ t ∈ Icc 0 H, 0 < X t
  diff : ∀ t ∈ Icc 0 H, HasDerivWithinAt X
    (P.dp t + y.1 * (F.a y.2 + F.g y.2 t / X t)) (Icc 0 H) t

theorem Track.cont (h : Track P F y X) : ContinuousOn X (Icc 0 H) :=
  fun t ht => (h.diff t ht).continuousWithinAt

theorem Track.start (h : Track P F y X) : 0 < X 0 := h.pos 0 (left_mem_Icc.mpr P.h.le)

/-- One strict inequality with the denominator cleared gives the
lower barrier. In particular no a priori lower bound on X is used. -/
theorem Track.lower (h : Track P F y X) {η : ℝ} (hl : 0 < η)
    (ha : 0 < η + y.1 * F.a y.2)
    (hb : ∀ s ∈ Icc 0 H,
      0 ≤ y.1 * F.g y.2 s ∨
      0 < (η + y.1 * F.a y.2) * (P.p s - η*(1+s)) + y.1 * F.g y.2 s)
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    X 0 + P.p t - η*(1+t) ≤ X t := by
  let b := fun s => X 0 + P.p s - η*(1+s)
  have db (s : ℝ) : HasDerivAt b (P.dp s - η) s := by
    simpa only [mul_one] using!
      (((P.diff s).const_add (X 0)).sub (((hasDerivAt_id' s).const_add 1).const_mul η))
  have hs : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc le_rfl ht.2
  rw [← sub_nonneg]
  apply barrier ht.1 ((h.cont.mono hs).sub (f := X) (g := b)
    (fun s _ => (db s).continuousAt.continuousWithinAt))
  · simp [b,hl.le]
  intro s hi he
  have hsin := hs (Ico_subset_Icc_self hi)
  have hp := h.pos s hsin
  refine ⟨_,?_,((h.diff s hsin).mono hs).sub (db s).hasDerivWithinAt⟩
  have he' : X s = X 0 + P.p s - η * (1+s) := sub_eq_zero.mp he
  have hv : 0 < (η + y.1 * F.a y.2) * X s + y.1 * F.g y.2 s := by
    rcases hb s hsin with ih | ih
    · exact add_pos_of_pos_of_nonneg (mul_pos ha hp) ih
    rw [he']
    linarith [mul_pos ha h.start]
  field_simp
  linarith

theorem Track.upper (h : Track P F y X) {η : ℝ} (hl : 0 < η)
    (ha : 0 < η - y.1 * F.a y.2)
    (hb : ∀ s ∈ Icc 0 H,
      0 < (η - y.1 * F.a y.2) * (P.p s + η*(1+s)) - y.1 * F.g y.2 s)
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    X t ≤ X 0 + P.p t + η*(1+t) := by
  let b := fun s => X 0 + P.p s + η*(1+s)
  have db (s : ℝ) : HasDerivAt b (P.dp s + η) s := by
    simpa only [mul_one] using!
      (((P.diff s).const_add (X 0)).add (((hasDerivAt_id' s).const_add 1).const_mul η))
  have hs : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc le_rfl ht.2
  rw [← sub_nonneg]
  have hc : ContinuousOn b (Icc 0 t) := fun s _ => (db s).continuousAt.continuousWithinAt
  apply barrier ht.1 (hc.sub (h.cont.mono hs))
  · simp [b,hl.le]
  intro s hi he
  have hsin := hs (Ico_subset_Icc_self hi)
  have hp := h.pos s hsin
  refine ⟨_,?_,(db s).hasDerivWithinAt.sub ((h.diff s hsin).mono hs)⟩
  have he' : X 0 + P.p s + η * (1+s) = X s := sub_eq_zero.mp he
  have hv : 0 < (η - y.1 * F.a y.2) * X s - y.1 * F.g y.2 s := by
    rw [← he']
    linarith [hb s hsin,mul_pos ha h.start]
  field_simp
  linarith

theorem Ramp.nonneg (R : Ramp H) {s : ℝ} (hs : s ∈ Icc 0 H) : 0 ≤ R.p s := by
  rcases hs.1.eq_or_lt with he | hi
  · simp [← he]
  · exact (R.pos _ ⟨hi,hs.2⟩).le

/-- The endpoint and all intermediate values are close to X(0)+p,
uniformly over all positive tracks. -/
theorem Ramp.approx (P : Ramp H) (hg : 0 < F.g z 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y : ℝ × E in 𝓝 (0,z), 0 < y.1 → ∀ X, Track P F y X →
      ∀ t ∈ Icc 0 H, |X t - (X 0 + P.p t)| < r := by
  have hu : ∀ᶠ η : ℝ in 𝓝 0, ∀ t ∈ Icc 0 H, 0 < F.g z t ∨ η*(1+t) < P.p t := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    rcases ht.1.eq_or_lt with he | hi
    · subst t
      have h : Continuous (fun v : ℝ × ℝ => F.g z v.2) := by fun_prop
      exact ((h.continuousAt (x:=(0,0))).eventually (lt_mem_nhds hg)).mono fun v hv => .inl hv
    · have h : Continuous (fun v : ℝ × ℝ => P.p v.2 - v.1*(1+v.2)) := by fun_prop
      have hp := P.pos t ⟨hi,ht.2⟩
      filter_upwards [(h.continuousAt (x := (0,t))).eventually
        (lt_mem_nhds (a:=0) (by simpa using hp))] with v hv
      exact .inr (sub_pos.mp hv)
  have hη : ∀ᶠ η : ℝ in 𝓝 0, η*(1+H) < r :=
    (show Continuous (fun η : ℝ => η*(1+H)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hr))
  obtain ⟨η,hη,ha,hb⟩ := (Eventually.and
    (eventually_mem_nhdsWithin (a := (0:ℝ)) (s:= Ioi 0))
    ((hu.and hη).filter_mono nhdsWithin_le_nhds)).exists
  change 0 < η at hη
  have h₁ : ∀ᶠ y : ℝ × E in 𝓝 (0,z), ∀ t ∈ Icc 0 H, 0 < F.g y.2 t ∨
      0 < (η + y.1 * F.a y.2) * (P.p t - η*(1+t)) + y.1 * F.g y.2 t := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    rcases ha t ht with hi | hi
    · have h : Continuous (fun v : (ℝ × E) × ℝ => F.g v.1.2 v.2) := by fun_prop
      exact ((h.continuousAt (x:=((0,z),t))).eventually (lt_mem_nhds hi)).mono fun v hv => .inl hv
    · have h : Continuous (fun v : (ℝ × E) × ℝ =>
          (η + v.1.1 * F.a v.1.2) * (P.p v.2 - η*(1+v.2)) + v.1.1 * F.g v.1.2 v.2) := by
        fun_prop
      filter_upwards [(h.continuousAt (x := ((0,z),t))).eventually
        (lt_mem_nhds (a:=0) (by simpa using mul_pos hη (sub_pos.mpr hi)))] with v hv
      exact .inr hv
  have h₂ : ∀ᶠ y : ℝ × E in 𝓝 (0,z), ∀ t ∈ Icc 0 H,
      0 < (η - y.1 * F.a y.2) * (P.p t + η*(1+t)) - y.1 * F.g y.2 t := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have h : Continuous (fun v : (ℝ × E) × ℝ =>
        (η - v.1.1 * F.a v.1.2) * (P.p v.2 + η*(1+v.2)) - v.1.1 * F.g v.1.2 v.2) := by
      fun_prop
    have ht' := add_pos_of_nonneg_of_pos (P.nonneg ht)
      (mul_pos hη (add_pos_of_pos_of_nonneg one_pos ht.1))
    exact (h.continuousAt (x := ((0,z),t))).eventually
      (lt_mem_nhds (a:=0) (by simpa using mul_pos hη ht'))
  have h₃ : Continuous (fun y : ℝ × E => η + y.1 * F.a y.2) := by fun_prop
  have h₄ : Continuous (fun y : ℝ × E => η - y.1 * F.a y.2) := by fun_prop
  filter_upwards [h₁,h₂,(h₃.continuousAt (x:=(0,z))).eventually
    (lt_mem_nhds (a:=0) (by simpa using hη)),(h₄.continuousAt (x:=(0,z))).eventually
    (lt_mem_nhds (a:=0) (by simpa using hη))] with y h₁ h₂ h₃ h₄ hy X hX t ht
  have hl := hX.lower hη h₃ (fun s hs => (h₁ s hs).imp_left (fun h => (mul_pos hy h).le)) ht
  have hu' := hX.upper hη h₄ h₂ ht
  have hd := mul_le_mul_of_nonneg_left (add_le_add_right ht.2 1) hη.le
  rw [abs_lt]
  constructor <;> linarith

end AbelChebyshev.Boundary
end

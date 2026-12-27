module

public import Abel.Continuation

/-!
# Solution segments in either orientation

The two ends are included. Join and change of time are stated before
choosing any parameterization on the unit interval.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev

def Segment (A B : ℝ → ℝ) (I : Set ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt x (A t * x t ^ 3 + B t * x t ^ 2) I t

def Connects (A B : ℝ → ℝ) (a b r s : ℝ) : Prop :=
  ∃ x, Segment A B (Icc a b) x ∧ x a = r ∧ x b = s

variable {A B A' B' x y : ℝ → ℝ} {I J : Set ℝ} {a b c r s u : ℝ}

theorem Segment.cont (h : Segment A B I x) : ContinuousOn x I :=
  fun t ht => (h t ht).continuousWithinAt

theorem Segment.restrict (h : Segment A B I x) (hJ : J ⊆ I) : Segment A B J x :=
  fun t ht => (h t (hJ ht)).mono hJ

theorem Segment.congr (h : Segment A B I x) (hA : EqOn A' A I) (hB : EqOn B' B I)
    (hxy : EqOn y x I) : Segment A' B' I y := by
  intro t ht
  rw [hA ht,hB ht,hxy ht]
  exact (h t ht).congr (fun _ h => hxy h) (hxy ht)

theorem Segment.reparam (h : Segment A B I x) (k : ℝ) (w dw : ℝ → ℝ)
    (hmap : MapsTo w J I) (hd : ∀ t ∈ J, HasDerivWithinAt w (dw t) J t)
    (ha : ∀ t ∈ J, A' t * k^2 = dw t * A (w t))
    (hb : ∀ t ∈ J, B' t * k = dw t * B (w t)) :
    Segment A' B' J (fun t => k * x (w t)) := by
  intro t ht
  have he := ((h _ (hmap ht)).comp t (hd t ht) hmap).const_mul k
  convert! he using 1
  linear_combination k * x (w t)^3 * ha t ht + k * x (w t)^2 * hb t ht

theorem Segment.retime (h : Segment A B I x) (w dw : ℝ → ℝ)
    (hmap : MapsTo w J I) (hd : ∀ t ∈ J, HasDerivWithinAt w (dw t) J t)
    (ha : ∀ t ∈ J, A' t = dw t * A (w t))
    (hb : ∀ t ∈ J, B' t = dw t * B (w t)) :
    Segment A' B' J (fun t => x (w t)) := by
  simpa only [one_mul] using! h.reparam (A':=A') (B':=B') 1 w dw hmap hd
    (by simpa using ha) (by simpa using hb)

theorem Segment.union (hx : Segment A B (Icc a b) x) (hy : Segment A B (Icc b c) x)
    (hab : a ≤ b) (hbc : b ≤ c) : Segment A B (Icc a c) x := by
  intro t ht
  rcases lt_trichotomy t b with ht'|rfl|ht'
  · apply (hx t ⟨ht.1,ht'.le⟩).mono_of_mem_nhdsWithin
    exact mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds ht'))
      fun _ h => ⟨h.1.1,h.2.le⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (hx _ (right_mem_Icc.mpr hab)).union (hy _ (left_mem_Icc.mpr hbc))
  · apply (hy t ⟨ht'.le,ht.2⟩).mono_of_mem_nhdsWithin
    exact mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds ht'))
      fun _ h => ⟨h.2.le,h.1.2⟩

theorem Connects.trans (hx : Connects A B a b r s) (hy : Connects A B b c s u)
    (hab : a ≤ b) (hbc : b ≤ c) : Connects A B a c r u := by
  obtain ⟨x,dx,xa,xb⟩ := hx
  obtain ⟨y,dy,yb,yc⟩ := hy
  let z := fun t => if t ≤ b then x t else y t
  have hz : EqOn z x (Icc a b) := fun _ h => ite_eq_left h.2
  have hz' : EqOn z y (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with he|he
    · subst t; simp [z,xb,yb]
    exact ite_eq_right he.not_ge
  have dl := dx.congr (eqOn_refl _ _) (eqOn_refl _ _) hz
  have dr := dy.congr (eqOn_refl _ _) (eqOn_refl _ _) hz'
  exact ⟨z,dl.union dr hab hbc,(hz (left_mem_Icc.mpr hab)).trans xa,
    (hz' (right_mem_Icc.mpr hbc)).trans yc⟩

theorem Connects.congr (h : Connects A B a b r s) (ha : EqOn A' A (Icc a b))
    (hb : EqOn B' B (Icc a b)) : Connects A' B' a b r s := by
  obtain ⟨x,hx,e,f⟩ := h
  exact ⟨x,hx.congr ha hb (eqOn_refl _ _),e,f⟩

theorem Connects.split (h : Connects A B a c r u) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ v, Connects A B a b r v ∧ Connects A B b c v u := by
  obtain ⟨x,hx,e,f⟩ := h
  exact ⟨x b,⟨x,hx.restrict (Icc_subset_Icc_right hbc),e,rfl⟩,
    ⟨x,hx.restrict (Icc_subset_Icc_left hab),rfl,f⟩⟩

namespace Arc

def block (a b : ℝ) : C(ℝ,ℝ) →ₗ[ℝ] Arc 1 where
  toFun F := ⟨fun t => (b-a) * F (a+(b-a)*t), by fun_prop⟩
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

@[simp] theorem block_apply (a b : ℝ) (F : C(ℝ,ℝ)) (t : Icc (0:ℝ) 1) :
    block a b F t = (b-a) * F (a+(b-a)*t) := rfl

theorem block_path {A B : C(ℝ,ℝ)} (hab : a < b) (hx : Segment A B (Icc a b) x)
    (hx₀ : x a = r) : ∃ y, IVP one_pos (block a b A) (block a b B) r y ∧
      y (stop one_pos) = x b := by
  let w := fun t => a+(b-a)*t
  have hw : MapsTo w (Icc 0 1) (Icc a b) := by
    intro t ht
    dsimp only [w]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.le) ht.1),
      by nlinarith [ht.2]⟩
  have hs := hx.retime (A':=fun t => (b-a)*A (w t)) (B':=fun t => (b-a)*B (w t))
    w (fun _ => b-a) hw (fun t _ => by
      simpa only [mul_one,w] using!
        ((((hasDerivAt_id' t).const_mul (b-a)).const_add a).hasDerivWithinAt (s:=Icc 0 1)))
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hA : ContinuousOn (fun t => (b-a)*A (w t)) (Icc 0 1) := by unfold w; fun_prop
  have hB : ContinuousOn (fun t => (b-a)*B (w t)) (Icc 0 1) := by unfold w; fun_prop
  have hsol : Solves 1 (fun t => (b-a)*A (w t)) (fun t => (b-a)*B (w t)) r
      (fun t => x (w t)) := ⟨by simp [w,hx₀],hs.cont,hs⟩
  exact ⟨_,of_solves one_pos hA hB hsol,by simp [stop,w]⟩

theorem IVP.from_block {A B : C(ℝ,ℝ)} {y : Arc 1} (hab : a < b)
    (hx : IVP one_pos (block a b A) (block a b B) r y) :
    Connects A B a b r (y (stop one_pos)) := by
  have h := sub_pos.mpr hab
  let w := fun t => (t-a)/(b-a)
  have hw : MapsTo w (Icc a b) (Icc 0 1) :=
    fun _ ht => ⟨div_nonneg (sub_nonneg.mpr ht.1) h.le,
      (div_le_one h).mpr (sub_le_sub_right ht.2 _)⟩
  have he (t) : a + (b-a)*w t = t := by unfold w; field_simp; ring
  have hs : Segment (fun t => (b-a)*A (a+(b-a)*t)) (fun t => (b-a)*B (a+(b-a)*t))
      (Icc 0 1) (extend one_pos y) := fun _ ht => hx.derivative ht
  refine ⟨_,hs.retime w (fun _ => 1/(b-a)) hw (fun t _ =>
    (((hasDerivAt_id' t).sub_const a).div_const (b-a)).hasDerivWithinAt)
      (fun t _ => ?_) (fun t _ => ?_),?_,?_⟩
  · rw [he]; field_simp
  · rw [he]; field_simp
  · rw [show w a = 0 by simp [w], extend_start, hx.1]
  · rw [show w b = 1 by simp [w,h.ne'], extend_stop]

def endpoint (A B : Arc 1) (r : ℝ) := flow one_pos (r,A,B) (stop one_pos)

theorem endpoint_regular {A B : Arc 1} (h : ExistsOn one_pos (r,A,B)) :
    ContDiffAt ℝ ω (fun p : Data 1 => endpoint p.2.1 p.2.2 p.1) (r,A,B) :=
  (ContinuousMap.evalCLM ℝ (stop (T:=1) one_pos)).contDiff.contDiffAt.comp
    (r,A,B) h.analytic.contDiffAt

theorem endpoint_pos {A B : Arc 1} (h : ExistsOn one_pos (r,A,B)) :
    0 < deriv (endpoint A B) r := by
  exact (Real.exp_pos _).trans_eq (h.eval_deriv (stop one_pos)).deriv.symm

end Arc

open Arc

theorem Connects.iff_block {A B : C(ℝ,ℝ)} (hab : a < b) :
    Connects A B a b r s ↔ ExistsOn one_pos (r,block a b A,block a b B) ∧
      endpoint (block a b A) (block a b B) r = s := by
  constructor
  · rintro ⟨x,hx,h₀,h₁⟩
    obtain ⟨y,hy,hs⟩ := block_path hab hx h₀
    exact ⟨⟨_,hy⟩,by rw [endpoint,hy.flow_eq,hs,h₁]⟩
  · rintro ⟨he,rfl⟩
    exact he.flow_ivp.from_block hab

theorem Connects.unique {A B : C(ℝ,ℝ)} (h : Connects A B a b r s)
    (g : Connects A B a b r u) (hab : a < b) : s = u :=
  ((iff_block hab).mp h).2.symm.trans ((iff_block hab).mp g).2

end AbelChebyshev
end

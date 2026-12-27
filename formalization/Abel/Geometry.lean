module

public import Abel.Comparison
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Abel.Finite.Base

/-!
# Geometry of an affine coefficient paired with a smooth generator

Write W in the original time variable, including at the endpoints. We
check its zeros with the auxiliary function line · f' − f. A single
positive derivative condition at its zeros is enough for uniqueness.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace AbelChebyshev

namespace Finite

def line (T d t : ℝ) := u T t + d
def turn (T d : ℝ) (f : ℝ → ℝ) (t : ℝ) := line T d t * deriv f t - f t
def offset (T : ℝ) := 1 + (T/4)^2
def cross (T d : ℝ) (f : ℝ → ℝ) (t : ℝ) := f t - offset T * line T d t

theorem line_deriv (T d t : ℝ) : HasDerivAt (line T d) 1 t :=
  ((hasDerivAt_id' t).sub_const (T/2)).add_const d

@[fun_prop] theorem line_smooth (T d : ℝ) : ContDiff ℝ ∞ (line T d) := by
  unfold line u
  fun_prop

theorem line_strict (T d : ℝ) : StrictMono (line T d) := by
  intro a b hab
  exact add_lt_add_left (sub_lt_sub_right hab _) _

theorem turn_deriv {T d t : ℝ} {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) :
    HasDerivAt (turn T d f) (line T d t * iteratedDeriv 2 f t) t := by
  have hf := (h.differentiable (by simp) t).hasDerivAt
  have hd := (contDiff_infty_iff_deriv.mp h).2.differentiable (by simp) t
  have he := ((line_deriv T d t).mul hd.hasDerivAt).sub hf
  simp only [one_mul,add_sub_cancel_left] at he
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using! he

/-- Strict point tests for the normalized coefficients. -/
structure Shape (T d : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  increasing : ∀ t ∈ Icc 0 T, 0 < deriv f t
  third : ∀ t ∈ Icc 0 T, 0 < iteratedDeriv 3 f t
  left : f 0 < 0
  right : 0 < f T
  line_left : line T d (3*T/8) < 0
  line_right : 0 < line T d (5*T/8)
  turn_left : turn T d f 0 < 0
  turn_right : 0 < turn T d f T
  turn_simple : ∀ t ∈ Icc 0 T, turn T d f t = 0 → 0 < line T d t * iteratedDeriv 2 f t
  cross₀ : cross T d f 0 < 0
  cross₁ : 0 < cross T d f (3*T/8)
  cross₂ : cross T d f (5*T/8) < 0
  cross₃ : 0 < cross T d f T
  cross_simple : ∀ t ∈ Icc 0 T, cross T d f t = 0 → deriv f t - offset T ≠ 0

def coeffA (α : ℝ) (f : ℝ → ℝ) (t : ℝ) := α * f t
def coeffB (T β d t : ℝ) := β * line T d t

variable {T d α β : ℝ} {f : ℝ → ℝ}

theorem affine_coeffB (T β d : ℝ) : AffineOnTime T (coeffB T β d) := by
  refine ⟨β,β*(d-T/2),fun t _ => ?_⟩
  unfold coeffB line u; ring

theorem shape_wronskian (ht : 0 < T) (hf : ContDiff ℝ ∞ f) (α β d : ℝ) :
    EqOn (wronskian T (coeffA α f) (coeffB T β d))
      (fun t => -(α*β) * turn T d f t) (Icc 0 T) := by
  intro t h
  have hu := uniqueDiffOn_Icc ht t h
  have hA : HasDerivAt (coeffA α f) (α * deriv f t) t :=
    ((hf.differentiable (by simp) t).hasDerivAt).const_mul α
  have hB : HasDerivAt (coeffB T β d) (β*1) t := (line_deriv T d t).const_mul β
  rw [wronskian,hA.hasDerivWithinAt.derivWithin hu,hB.hasDerivWithinAt.derivWithin hu]
  unfold coeffA coeffB turn; ring

theorem Shape.geometry (h : Shape T d f) (ht : 0 < T) (ha : 0 < α) (hb : 0 < β) :
    Geometry T (coeffA α f) (coeffB T β d) := by
  have cf := h.smooth.continuous
  have cl := (line_smooth T d).continuous
  have cm := line_strict T d
  have hf := h.smooth.differentiable (by simp)
  have hm := strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) T) cf.continuousOn
    (fun t hx => h.increasing t (interior_subset hx))
  refine ⟨fun _ hx _ hy hxy => mul_lt_mul_of_pos_left (hm hx hy hxy) ha,
    fun _ _ _ _ hxy => mul_lt_mul_of_pos_left (cm hxy) hb,?_,?_⟩
  · obtain ⟨a,ha',ea⟩ := intermediate_value_Ioo ht.le cf.continuousOn
      (show (0:ℝ) ∈ Ioo (f 0) (f T) from ⟨h.left,h.right⟩)
    obtain ⟨b,hb',eb⟩ := intermediate_value_Ioo ht.le cl.continuousOn
      (show (0:ℝ) ∈ Ioo (line T d 0) (line T d T) from
        ⟨(cm (show 0 < 3*T/8 by linarith)).trans h.line_left,
         h.line_right.trans (cm (show 5*T/8 < T by linarith))⟩)
    have ia := Ioo_subset_Icc_self ha'
    refine ⟨a,b,⟨ha',by simp [coeffA,ea],_,(mul_pos ha (h.increasing a ia)).ne',
      (hf a).hasDerivAt.const_mul α⟩,⟨hb',by simp [coeffB,eb],_, (mul_pos hb one_pos).ne',
      (line_deriv T d b).const_mul β⟩,?_⟩
    rintro rfl
    have hp := h.turn_simple a ia (by simp [turn,eb,ea])
    simp [eb] at hp
  · have ct : Continuous (turn T d f) :=
      continuous_iff_continuousAt.mpr fun _ => (turn_deriv h.smooth).continuousAt
    obtain ⟨w,hw,ew⟩ := intermediate_value_Ioo ht.le ct.continuousOn
      (show (0:ℝ) ∈ Ioo (turn T d f 0) (turn T d f T) from ⟨h.turn_left,h.turn_right⟩)
    have iw := Ioo_subset_Icc_self hw
    have eq := shape_wronskian ht h.smooth α β d
    have hn := (neg_ne_zero.mpr (mul_pos ha hb).ne')
    refine ⟨w,⟨hw,(eq iw).trans (by simp [ew]),_,
      mul_ne_zero hn (h.turn_simple w iw ew).ne',?_⟩,?_⟩
    · exact ((turn_deriv h.smooth).const_mul _).congr_of_eventuallyEq
        (eq.eventuallyEq_of_mem (Icc_mem_nhds hw.1 hw.2))
    · intro t hit et
      rw [eq hit] at et
      exact crossing_unique ct.continuousOn
        (fun s hs e => ⟨_,h.turn_simple s hs e,(turn_deriv h.smooth).hasDerivWithinAt⟩)
        hit iw ((mul_eq_zero.mp et).resolve_left hn) ew

/-- Two samples of opposite signs after multiplying by the same nonzero
scalar. The sign of the scalar need not be specified. -/
theorem both_signs {g : ℝ → ℝ} {x y a b k : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T)
    (ha : a < 0) (hb : 0 < b) (hk : k ≠ 0) (ex : g x = k*a) (ey : g y = k*b) :
    (∃ t ∈ Icc 0 T, g t < 0) ∧ (∃ t ∈ Icc 0 T, 0 < g t) := by
  rcases hk.lt_or_gt with h|h
  · exact ⟨⟨y,hy,ey.trans_lt (mul_neg_of_neg_of_pos h hb)⟩,
      ⟨x,hx,(mul_pos_of_neg_of_neg h ha).trans_eq ex.symm⟩⟩
  · exact ⟨⟨x,hx,ex.trans_lt (mul_neg_of_pos_of_neg h ha)⟩,
      ⟨y,hy,(mul_pos h hb).trans_eq ey.symm⟩⟩

theorem Shape.signs (h : Shape T d f) (ht : 0 < T) (ha : 0 < α) (hb : 0 < β) :
    SignChanges T (coeffA α f) (coeffB T β d) := by
  have cl := (line_smooth T d).continuous
  have hc : Continuous (cross T d f) :=
    h.smooth.continuous.sub (continuous_const.mul cl)
  have ta : 0 < 3*T/8 := by linarith
  have tb : 3*T/8 < 5*T/8 := by linarith
  have tc : 5*T/8 < T := by linarith
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo ta.le hc.continuousOn
    (show (0:ℝ) ∈ Ioo (cross T d f 0) (cross T d f (3*T/8)) from ⟨h.cross₀,h.cross₁⟩)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo' tb.le hc.continuousOn
    (show (0:ℝ) ∈ Ioo (cross T d f (5*T/8)) (cross T d f (3*T/8)) from ⟨h.cross₂,h.cross₁⟩)
  obtain ⟨z,hz,ez⟩ := intermediate_value_Ioo tc.le hc.continuousOn
    (show (0:ℝ) ∈ Ioo (cross T d f (5*T/8)) (cross T d f T) from ⟨h.cross₂,h.cross₃⟩)
  have ix : x ∈ Ioo 0 T := ⟨hx.1,hx.2.trans (tb.trans tc)⟩
  have iy : y ∈ Ioo 0 T := ⟨ta.trans hy.1,hy.2.trans tc⟩
  have iz : z ∈ Ioo 0 T := ⟨ta.trans (tb.trans hz.1),hz.2⟩
  constructor
  · intro a b
    let g := fun t => a * coeffA α f t + b * coeffB T β d t
    let k := a * α * offset T + b * β
    have eg (t : ℝ) : g t = a*α*cross T d f t + k * line T d t := by
      unfold g coeffA coeffB k cross
      ring
    dsimp only
    rintro ⟨t,_,hne⟩
    change g t ≠ 0 at hne
    by_cases hk : k = 0
    · have hn : a*α ≠ 0 := fun he => hne (by rw [eg,he,hk,zero_mul,zero_mul,add_zero])
      exact both_signs (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
        h.cross₀ h.cross₃ hn (by simpa [hk] using eg 0) (by simpa [hk] using eg T)
    · exact both_signs (Ioo_subset_Icc_self ix) (Ioo_subset_Icc_self iz)
        ((line_strict T d hx.2).trans h.line_left)
        (h.line_right.trans (line_strict T d hz.1)) hk
        (by simpa [ex] using eg x) (by simpa [ez] using eg z)
  · have es : (fun t => α⁻¹ * coeffA α f t + (-offset T / β) * coeffB T β d t) =
        cross T d f := by
      funext t
      unfold coeffA coeffB cross
      field_simp
      ring
    refine ⟨α⁻¹,-offset T / β,![x,y,z],?_,?_⟩
    · have e₁ := (hx.2.trans hy.1).ne
      have e₂ := (hy.2.trans hz.1).ne
      have e₃ := (hx.2.trans (tb.trans hz.1)).ne
      intro i j
      fin_cases i <;> fin_cases j <;> simp [e₁,e₂,e₃,e₁.symm,e₂.symm,e₃.symm]
    · rw [es]
      have hs (t : ℝ) (hit : t ∈ Ioo 0 T) (e : cross T d f t = 0) :
          SimpleInterior T (cross T d f) t := by
        refine ⟨hit,e,_,h.cross_simple t (Ioo_subset_Icc_self hit) e,?_⟩
        have hf := (h.smooth.differentiable (by simp) t).hasDerivAt
        simpa using! (hf.sub ((line_deriv T d t).const_mul (offset T)))
      intro i
      fin_cases i
      · exact hs x ix ex
      · exact hs y iy ey
      · exact hs z iz ez

end Finite
end AbelChebyshev
end

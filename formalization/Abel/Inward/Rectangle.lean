module

public import Abel.Reduced
public import Mathlib.Analysis.Real.Sqrt

/-!
# Compact coordinates for the inward equation

The signed coordinate r covers the closed interval, including both
infinities. The homogeneous reciprocal solution has a square root
singularity only at the two corners (±1,0). Its weighted Volterra
operator on the whole rectangle is continuous even there.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Inward
open Arc

abbrev Coord := Icc (-1:ℝ) 1
abbrev Time := Icc (0:ℝ) 1
abbrev Patch := Coord × Time
abbrev Rect := C(Patch,ℝ)
abbrev Line := C(Coord,ℝ)

def zero : Coord := ⟨0,by norm_num⟩
def low : Coord := ⟨-1,by norm_num⟩
def high : Coord := ⟨1,by norm_num⟩

def s (t : ℝ) := 1 - (1-t)^2
def w : Rect := ⟨fun p => Real.sqrt (1-(1-p.2.val)^2*p.1.val^2),by fun_prop⟩

theorem coord_sq (r : Coord) : r.val^2 ≤ 1 := by
  nlinarith [r.property.1,r.property.2]

theorem min_w (r : Coord) (t : Time) :
    t.val ≤ 1-(1-t.val)^2*r.val^2 := by
  nlinarith [mul_le_mul_of_nonneg_left (coord_sq r) (sq_nonneg (1-t.val)),
    t.property.1,t.property.2]

theorem w_nonneg (p : Patch) : 0 ≤ w p := Real.sqrt_nonneg _
theorem w_le (p : Patch) : w p ≤ 1 :=
  Real.sqrt_le_one.mpr (sub_le_self _ (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem w_sq (r : Coord) (t : Time) :
    w (r,t) ^ 2 = 1 - (1-t.val)^2*r.val^2 :=
  Real.sq_sqrt (t.property.1.trans (min_w r t))

theorem w_time (r : Coord) (t : Time) : t.val ≤ w (r,t)^2 :=
  (min_w r t).trans_eq (w_sq r t).symm

theorem w_mono (r : Coord) {u t : Time} (hu : u.val ≤ t.val) : w (r,u) ≤ w (r,t) :=
  Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr t.property.2) (sub_le_sub_left hu _) _) (sq_nonneg _)) _)

@[simp] theorem w_one (r : Coord) : w (r,stop one_pos) = 1 := by simp [w,stop]
@[simp] theorem w_zero (t : Time) : w (zero,t) = 1 := by simp [w,zero]
@[simp] theorem w_high (t : Time) : w (high,t) = Real.sqrt (s t) := by simp [w,high,s]
@[simp] theorem w_low (t : Time) : w (low,t) = Real.sqrt (s t) := by norm_num [w,low,s]

def integral (f : Rect) (p : Patch) := prim one_pos ((w*f).curry p.1) p.2

theorem integral_cont (f : Rect) : Continuous (integral f) :=
  continuous_eval.comp ((prim one_pos).continuous.comp
    ((w*f).curry.continuous.comp continuous_fst) |>.prodMk continuous_snd)

theorem integral_bound (f : Rect) (r : Coord) (t : Time) :
    ‖integral f (r,t)‖ ≤ w (r,t) * ‖f‖ * t.val := by
  unfold integral
  rw [prim_apply]
  have hb : ∀ u ∈ uIoc 0 t.val, ‖extend one_pos ((w*f).curry r) u‖ ≤ w (r,t) * ‖f‖ := by
    intro u hu
    rw [uIoc_of_le t.property.1] at hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.trans t.property.2⟩
    rw [extend_at _ _ hu',ContinuousMap.curry_apply,ContinuousMap.mul_apply,norm_mul,
      Real.norm_eq_abs,abs_of_nonneg (w_nonneg _)]
    exact mul_le_mul (w_mono _ hu.2) (f.norm_coe_le_norm _) (norm_nonneg _) (w_nonneg _)
  simpa only [sub_zero,abs_of_nonneg t.property.1] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb

def weighted (f : Rect) (p : Patch) := integral f p / w p ^ 2

theorem weighted_bound (f : Rect) (p : Patch) :
    ‖weighted f p‖ ≤ w p * ‖f‖ := by
  by_cases h : w p = 0
  · simp [weighted,h]
  rw [weighted,norm_div,Real.norm_eq_abs (r:=w p ^ 2),abs_of_nonneg (sq_nonneg _),
    div_le_iff₀ (sq_pos_of_ne_zero h)]
  exact (integral_bound f p.1 p.2).trans
    (mul_le_mul_of_nonneg_left (w_time _ _) (mul_nonneg (w_nonneg _) (norm_nonneg _)))

theorem weighted_cont (f : Rect) : Continuous (weighted f) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : w p = 0
  · have ht := (w.continuous.tendsto p).mul_const ‖f‖
    rw [h,zero_mul] at ht
    change Tendsto (weighted f) (𝓝 p) (𝓝 (weighted f p))
    rw [show weighted f p = 0 by simp [weighted,h]]
    exact squeeze_zero_norm (weighted_bound f) ht
  exact (integral_cont f).continuousAt.div (w.continuous.continuousAt.pow 2) (pow_ne_zero _ h)

def J : Rect →L[ℝ] Rect :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨weighted f,weighted_cont f⟩
      map_add' := by
        intro f g
        ext p
        have he : (w*(f+g)).curry p.1 = (w*f).curry p.1 + (w*g).curry p.1 := by
          ext; simp [mul_add]
        simp only [ContinuousMap.add_apply,ContinuousMap.coe_mk,weighted,integral,he,map_add,
          add_div]
      map_smul' := by
        intro a f
        ext p
        have he : (w*(a • f)).curry p.1 = a • (w*f).curry p.1 := by
          ext; simp
        simp only [ContinuousMap.smul_apply,ContinuousMap.coe_mk,weighted,integral,he,map_smul,
          RingHom.id_apply,smul_eq_mul,mul_div_assoc] }
    1 (by
      intro f
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun p =>
        (weighted_bound f p).trans (mul_le_of_le_one_left (norm_nonneg _) (w_le _))))

theorem J_eq (f : Rect) (p : Patch) : w p ^ 2 * J f p = integral f p := by
  change w p ^ 2 * (integral f p / w p ^ 2) = _
  by_cases h : w p = 0
  · have hu := integral_bound f p.1 p.2
    rw [show (p.1,p.2) = p from rfl,h,zero_mul,zero_mul,norm_le_zero_iff] at hu
    simp [h,hu]
  exact mul_div_cancel₀ _ (pow_ne_zero _ h)

theorem J_stop (f : Rect) (r : Coord) :
    J f (r,stop one_pos) = total one_pos ((w*f).curry r) := by
  simpa only [w_one,one_pow,one_mul] using! J_eq f (r,stop one_pos)

end AbelChebyshev.Inward
end

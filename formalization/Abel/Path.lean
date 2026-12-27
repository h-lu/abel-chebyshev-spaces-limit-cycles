module

public import Abel.Definitions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Tactic

/-!
# The Volterra operator on the actual time interval

An arc is a continuous function on the compact subtype. Its extension by
projection is used only to speak about derivatives within the interval.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff
namespace AbelChebyshev

abbrev Arc (T : ℝ) := C(Icc (0 : ℝ) T, ℝ)

namespace Arc
variable {T : ℝ} (h : 0 < T)

def start : Icc (0 : ℝ) T := ⟨0, le_rfl, h.le⟩
def stop : Icc (0 : ℝ) T := ⟨T, h.le, le_rfl⟩

def extend (x : Arc T) : ℝ → ℝ := IccExtend h.le x

@[simp] theorem extend_at (x : Arc T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    extend h x t = x ⟨t, ht⟩ := IccExtend_of_mem h.le x ht
@[simp] theorem extend_start (x : Arc T) : extend h x 0 = x (start h) :=
  extend_at h x (start h).property
@[simp] theorem extend_stop (x : Arc T) : extend h x T = x (stop h) :=
  extend_at h x (stop h).property

@[fun_prop] theorem continuous_extend (x : Arc T) : Continuous (extend h x) :=
  x.continuous.comp continuous_projIcc

def ofOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) : Arc T :=
  ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩

@[simp] theorem ofOn_apply {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (t : Icc (0 : ℝ) T) : ofOn hf t = f t := rfl

def scalar (T : ℝ) : ℝ →L[ℝ] Arc T := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Arc T)

@[simp] theorem scalar_apply (a : ℝ) (t : Icc (0 : ℝ) T) : scalar T a t = a := by
  simp [scalar]

/-- Time derivative of an arc, with the two inward endpoint derivatives. -/
def D (x g : Arc T) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (extend h x) (extend h g t) (Icc 0 T) t

theorem deriv_integral (g : Arc T) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, extend h g s) (extend h g t) t := by
  have hc := continuous_extend h g
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

def prim (h : 0 < T) : Arc T →L[ℝ] Arc T :=
  LinearMap.mkContinuous
    { toFun := fun g =>
        ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), extend h g s,
        (continuous_iff_continuousAt.mpr fun t => (deriv_integral h g t).continuousAt).comp
          continuous_subtype_val⟩
      map_add' := by
        intro f g
        ext t
        exact intervalIntegral.integral_add ((continuous_extend h f).intervalIntegrable _ _)
          ((continuous_extend h g).intervalIntegrable _ _)
      map_smul' := by
        intro a f
        ext t
        exact intervalIntegral.integral_const_mul a (extend h f) }
    T (by
      intro g
      refine (ContinuousMap.norm_le _ (mul_nonneg h.le (norm_nonneg g))).mpr fun t => ?_
      change ‖∫ s in (0 : ℝ)..(t : ℝ), extend h g s‖ ≤ _
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s _ => g.norm_coe_le_norm (projIcc 0 T h.le s))).trans ?_
      rw [sub_zero, abs_of_nonneg t.property.1, mul_comm]
      exact mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg g))

theorem prim_apply (g : Arc T) (t : Icc (0 : ℝ) T) :
    prim h g t = ∫ s in (0 : ℝ)..(t : ℝ), extend h g s := rfl

@[simp] theorem prim_start (g : Arc T) : prim h g (start h) = 0 := by
  rw [prim_apply]; exact intervalIntegral.integral_same

theorem D_prim (g : Arc T) : D h (prim h g) g := by
  intro t ht
  apply (deriv_integral h g t).hasDerivWithinAt.congr
  · intro s hs
    rw [extend_at h _ hs]; rfl
  · rw [extend_at h _ ht]; rfl

theorem D_scalar (a : ℝ) : D h (scalar T a) 0 := by
  intro t _
  have he : extend h (scalar T a) = fun _ => a := funext fun _ => scalar_apply _ _
  rw [he]
  exact hasDerivWithinAt_const t _ a

variable {h} {x g y f : Arc T}

theorem D.integral (hx : D h x g) (t : Icc (0 : ℝ) T) :
    prim h g t = x t - x (start h) := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
    (continuous_extend h x).continuousOn (f' := extend h g) (fun s hs => by
      have ha := hs.2.trans_le t.property.2
      exact (hx s ⟨hs.1.le, ha.le⟩).hasDerivAt (Icc_mem_nhds hs.1 ha))
    ((continuous_extend h g).intervalIntegrable _ _)
  rw [extend_at h _ t.property, extend_start] at hi
  exact hi

theorem D.add (hx : D h x g) (hy : D h y f) : D h (x+y) (g+f) :=
  fun t ht => (hx t ht).add (hy t ht)
theorem D.sub (hx : D h x g) (hy : D h y f) : D h (x-y) (g-f) :=
  fun t ht => (hx t ht).sub (hy t ht)
theorem D.mul (hx : D h x g) (hy : D h y f) : D h (x*y) (g*y+x*f) :=
  fun t ht => (hx t ht).mul (hy t ht)
theorem D.neg (hx : D h x g) : D h (-x) (-g) := fun t ht => (hx t ht).neg
theorem D.congr (hx : D h x g) (he : g = f) : D h x f := he ▸ hx

def exp (x : Arc T) : Arc T := ⟨fun t => Real.exp (x t), x.continuous.rexp⟩
@[simp] theorem exp_apply (t) : exp x t = Real.exp (x t) := rfl

theorem D.exp (hx : D h x g) : D h (Arc.exp x) (Arc.exp x * g) :=
  fun t ht => (hx t ht).exp

theorem D.eq_const (hx : D h x 0) (t : Icc (0 : ℝ) T) : x t = x (start h) := by
  apply sub_eq_zero.mp
  rw [← hx.integral, map_zero]; rfl

/-- Exact integrating factor, valid also for differences of solutions. -/
theorem D.homogeneous (hx : D h x (g*x)) (t : Icc (0 : ℝ) T) :
    x t = x (start h) * Real.exp (prim h g t) := by
  have dh : D h (x * Arc.exp (-prim h g)) 0 :=
    (hx.mul (D_prim h g).neg.exp).congr (by ring)
  have e := dh.eq_const t
  simp only [ContinuousMap.mul_apply, exp_apply, ContinuousMap.neg_apply, prim_start,
    neg_zero, Real.exp_zero, mul_one, Real.exp_neg] at e
  exact (mul_inv_eq_iff_eq_mul₀ (Real.exp_pos _).ne').mp e

end Arc
end AbelChebyshev
end

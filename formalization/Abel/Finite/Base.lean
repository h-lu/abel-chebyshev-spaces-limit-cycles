module

public import Abel.Empty
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Symmetric quadratic base flow on [0,T]

Instead of rescaling the prescribed positions we choose a small positive
slope for the affine coefficient. The initial coordinate remains unchanged.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace AbelChebyshev

theorem Arc.total_pos {T : ℝ} {h : 0 < T} {g : Arc T}
    (hn : ∀ t, 0 ≤ g t) (hp : ∃ t, 0 < g t) : 0 < total h g := by
  rw [total_apply]
  apply intervalIntegral.integral_pos h (continuous_extend _ _).continuousOn
  · exact fun x _ => hn (projIcc 0 T h.le x)
  obtain ⟨t,ht⟩ := hp
  exact ⟨t,t.property, by rwa [extend_at _ _ t.property]⟩

theorem Arc.total_odd {T : ℝ} {h : 0 < T} {g : Arc T}
    (ho : ∀ t ∈ Icc 0 T, extend h g (T-t) = -extend h g t) : total h g = 0 := by
  rw [total_apply]
  have hr := intervalIntegral.integral_comp_sub_left (a := 0) (b := T) (extend h g) T
  rw [sub_self, sub_zero] at hr
  have he : (∫ t in (0:ℝ)..T, extend h g (T-t)) = ∫ t in (0:ℝ)..T, -extend h g t :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le h.le]; exact fun t ht => ho t ht)
  rw [intervalIntegral.integral_neg, hr] at he
  linarith

namespace Finite

def u (T t : ℝ) := t - T/2

structure Scale (T : ℝ) where
  δ : ℝ
  ht : 0 < T
  pos : 0 < δ

namespace Scale
open Arc
variable {T : ℝ} (C : Scale T)

def s (t : ℝ) : ℝ := C.δ * t * (T-t) / 2
def peak : ℝ := C.δ * T^2 / 8
def good : Set ℝ := {r | 0 < 1 + r*C.peak}
def profile : Arc T := ⟨fun t => C.s t, by unfold s; fun_prop⟩
def linear : Arc T := ⟨fun t => C.δ * u T t, by unfold u; fun_prop⟩
def base (r : ℝ) : Arc T := flow C.ht (r,0,C.linear)
def kernel (r : ℝ) : Arc T := 1 - C.profile * C.base r

@[simp] theorem linear_apply (t : Icc (0:ℝ) T) : C.linear t = C.δ * u T t := rfl
@[simp] theorem profile_apply (t : Icc (0:ℝ) T) : C.profile t = C.s t := rfl
@[simp] theorem s_zero : C.s 0 = 0 := by simp [s]
@[simp] theorem s_stop : C.s T = 0 := by simp [s]
@[simp] theorem s_mid : C.s (T/2) = C.peak := by unfold s peak; ring
@[simp] theorem s_reflect (t : ℝ) : C.s (T-t) = C.s t := by unfold s; ring

theorem peak_pos : 0 < C.peak := by
  have := C.ht
  have := C.pos
  unfold peak
  positivity

@[fun_prop] theorem s_cont : Continuous C.s := by unfold s; fun_prop

theorem s_deriv (t : ℝ) : HasDerivAt C.s (-C.δ * u T t) t := by
  have hu := hasDerivAt_id' t
  convert! (((hu.const_mul C.δ).mul (hu.const_sub T)).div_const 2) using 1
  unfold u
  ring

theorem s_nonneg {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ C.s t :=
  div_nonneg (mul_nonneg (mul_nonneg C.pos.le ht.1) (sub_nonneg.mpr ht.2)) (by norm_num)

theorem peak_sub (t : ℝ) : C.peak - C.s t = C.δ * (u T t)^2 / 2 := by
  unfold peak s u; ring

theorem s_le (t : ℝ) : C.s t ≤ C.peak := by
  rw [← sub_nonneg,peak_sub]
  exact div_nonneg (mul_nonneg C.pos.le (sq_nonneg _)) (by norm_num)

theorem zero_good : 0 ∈ C.good := by simp [good]
theorem good_isOpen : IsOpen C.good := isOpen_lt continuous_const (by fun_prop)

theorem den_pos {r : ℝ} (hr : r ∈ C.good) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < 1 + r*C.s t := by
  rcases le_total 0 r with hn | hn
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hn (C.s_nonneg ht))
  · exact lt_of_lt_of_le hr (add_le_add_right (mul_le_mul_of_nonpos_left (C.s_le _) hn) 1)

theorem choose_scale (ht : 0 < T) (s : Finset ℝ) :
    ∃ D : Scale T, ∀ r ∈ s, r ∈ D.good := by
  have hf : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ r ∈ s, 0 < 1 + r * (δ * T^2 / 8) := by
    refine (eventually_all_finset s).mpr fun r _ => ?_
    have h : ContinuousWithinAt (fun δ => 1 + r * (δ*T^2 / 8)) (Ioi 0) 0 := by fun_prop
    exact h.eventually (lt_mem_nhds (by simp))
  obtain ⟨δ,hδ,hg⟩ := (Eventually.and (eventually_mem_nhdsWithin) hf).exists
  exact ⟨⟨δ,ht,hδ⟩,hg⟩

variable {C} {r : ℝ}
theorem base_solution (hr : r ∈ C.good) :
    ExistsOn C.ht (r,0,C.linear) ∧ ∀ t, C.base r t = r / (1 + r*C.s t) := by
  let z := fun t => r / (1 + r*C.s t)
  have hd (t) (ht : t ∈ Icc 0 T) : HasDerivAt z (C.δ * u T t * (z t)^2) t := by
    have hn := (C.den_pos hr ht).ne'
    convert! ((hasDerivAt_const t r).div (((C.s_deriv t).const_mul r).const_add 1) hn) using 1
    unfold z
    field_simp
    ring
  have hc : ContinuousOn z (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hsol : IVP C.ht 0 C.linear r (ofOn hc) := by
    refine ⟨?_,fun t ht => ?_⟩
    · change z 0 = _
      simp [z]
    · rw [extend_at C.ht _ ht]
      simp only [zero_mul,zero_add,ContinuousMap.mul_apply,linear_apply,ContinuousMap.pow_apply,
        ofOn_apply]
      apply (hd t ht).hasDerivWithinAt.congr
      · intro w hw
        rw [extend_at _ _ hw]; rfl
      · rw [extend_at _ _ ht]; rfl
  exact ⟨⟨_,hsol⟩,fun t => by rw [base, hsol.flow_eq]; rfl⟩

theorem base_at (hr : r ∈ C.good) (t : Icc (0:ℝ) T) :
    C.base r t = r / (1 + r*C.s t) := (base_solution hr).2 t

theorem kernel_at (hr : r ∈ C.good) (t : Icc (0:ℝ) T) :
    C.kernel r t = 1 / (1 + r*C.s t) := by
  have hn := (C.den_pos hr t.property).ne'
  simp only [kernel,ContinuousMap.sub_apply,ContinuousMap.one_apply,ContinuousMap.mul_apply,
    profile_apply,base_at hr]
  rw [← mul_div_assoc,sub_div' hn,div_eq_div_iff hn hn]
  ring

theorem kernel_pos (hr : r ∈ C.good) (t : Icc (0:ℝ) T) : 0 < C.kernel r t := by
  rw [kernel_at hr]
  exact one_div_pos.mpr (C.den_pos hr t.property)

theorem base_regular (hr : r ∈ C.good) : AnalyticAt ℝ C.base r :=
  (base_solution hr).1.fixed.1

theorem kernel_regular (hr : r ∈ C.good) : AnalyticAt ℝ C.kernel r := by
  unfold kernel
  exact analyticAt_const.sub (analyticAt_const.mul (base_regular hr))

theorem kernel_mul (hr : r ∈ C.good) :
    C.kernel r + r • (C.profile * C.kernel r) = 1 := by
  ext t
  have hn := (C.den_pos hr t.property).ne'
  simp only [ContinuousMap.add_apply,ContinuousMap.one_apply,ContinuousMap.mul_apply,
    ContinuousMap.smul_apply,smul_eq_mul,kernel_at hr,profile_apply]
  field_simp

theorem base_diff {q : ℝ} (hr : r ∈ C.good) (hq : q ∈ C.good) :
    C.base r - C.base q = (r-q) • (C.kernel q * C.kernel r) := by
  ext t
  have hn := (C.den_pos hr t.property).ne'
  have hm := (C.den_pos hq t.property).ne'
  simp only [ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
    smul_eq_mul,base_at hr,base_at hq,kernel_at hr,kernel_at hq]
  rw [div_sub_div _ _ hn hm, one_div, one_div, ← mul_inv_rev, ← div_eq_mul_inv, div_eq_div_iff (mul_ne_zero hn hm) (mul_ne_zero hn hm)]
  ring

theorem kernel_diff {q : ℝ} (hr : r ∈ C.good) (hq : q ∈ C.good) :
    C.kernel r - C.kernel q = (r-q) • (-(C.profile * (C.kernel q * C.kernel r))) := by
  rw [show C.kernel r - C.kernel q = -(C.profile * (C.base r - C.base q)) by
    unfold kernel; ring, base_diff hr hq, mul_smul_comm, smul_neg]

end Scale
end Finite
end AbelChebyshev
end

module

public import Abel.Bounded.Blend

/-!
# Uniform ECT control and the affine change to physical time
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Bounded
open Smooth AbelChebyshev.Infinite

theorem third_bound {g : Profile} (hg : Compact g) (hn : Near 3 tolerance g 0)
    {S : ℝ} (hs : 0 < S) {u : ℝ} (hu : u ≤ Real.sqrt S) :
    |iteratedDeriv 3 (tail S g) u| < 38 * tolerance := by
  have hf := Flat.of_compact hg
  rw [hf.third hs]
  rcases le_total u 0 with h|h
  · simp only [half_left _ _ h,mul_zero,add_zero,abs_zero]
    exact mul_pos (by norm_num) tol_pos
  have hm : u^2/S ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sq_nonneg _) hs.le,(div_le_one hs).mpr
      ((pow_le_pow_left₀ h hu 2).trans_eq (Real.sq_sqrt hs.le))⟩
  rw [hf.diff.right _ h,hf.diff.diff.right _ h,hf.diff.diff.diff.right _ h]
  have hb (j : ℕ) (hj : j ≤ 3) : |iteratedDeriv j g (u^2/S)| < tolerance := by
    simpa using hn.at hg.smooth Compact.zero.smooth hj hm
  have h₁ : |deriv g (u^2/S)| < tolerance := by simpa using hb 1 (by decide)
  have h₂ : |deriv (deriv g) (u^2/S)| < tolerance := by
    simpa only [iteratedDeriv_succ',iteratedDeriv_zero] using hb 2 (by decide)
  have h₃ : |deriv (deriv (deriv g)) (u^2/S)| < tolerance := by
    simpa only [iteratedDeriv_succ',iteratedDeriv_zero] using hb 3 le_rfl
  refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) ?_
  rw [abs_mul,abs_mul,abs_mul (8*_ : ℝ),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6),
    abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 24) hm.1),
    abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (sq_nonneg _))]
  have hm' := pow_le_one₀ hm.1 hm.2 (n:=2)
  nlinarith [mul_le_mul_of_nonneg_right hm.2 (abs_nonneg (deriv (deriv g) (u^2/S))),
    mul_le_mul_of_nonneg_right hm' (abs_nonneg (deriv (deriv (deriv g)) (u^2/S)))]

namespace Pair
variable (P : Pair) {T : ℝ}

def raw (u : ℝ) := -2 * (a*u^3 + tail P.S P.g u - tail 1 P.f (-1*u))
def speed (T : ℝ) := (Real.sqrt P.S + 1)/T
def time (T t : ℝ) := P.speed T * t + (-1)
def cubic (T t : ℝ) := P.speed T * P.raw (P.time T t)
def affine (T t : ℝ) := P.speed T * (-2*b * P.time T t)

theorem raw_smooth : ContDiff ℝ ∞ P.raw := by
  have hr := (Flat.of_compact P.cg).tail_smooth P.S
  have hl := (Flat.of_compact P.cf).tail_smooth 1
  unfold raw
  fun_prop

theorem raw_third {u : ℝ} (hu : u ∈ Icc (-1) (Real.sqrt P.S)) :
    iteratedDeriv 3 P.raw u < 0 := by
  have hr := (Flat.of_compact P.cg).tail_smooth P.S
  have hl := (Flat.of_compact P.cf).tail_smooth 1
  have hl' : ContDiff ℝ ∞ (fun u : ℝ => tail 1 P.f (-1*u)) := hl.comp (f:=fun u : ℝ => -1*u) (by fun_prop)
  have ha : ContDiff ℝ ∞ (fun u : ℝ => a*u^3) := by fun_prop
  unfold raw
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_sub
    ((ha.add hr).contDiffAt.of_le (by simp)) (hl'.contDiffAt.of_le (by simp)),
    iteratedDeriv_fun_add (ha.contDiffAt.of_le (by simp)) (hr.contDiffAt.of_le (by simp)),
    iteratedDeriv_const_mul_field,iteratedDeriv_pow,scale_deriv (tail 1 P.f) (-1)]
  have h₁ := abs_lt.mp (third_bound P.cg P.ng P.pos hu.2)
  have h₂ := abs_lt.mp (third_bound P.cf P.nf one_pos
    (u:=-u) (by rw [Real.sqrt_one]; linarith [hu.1]))
  norm_num [Nat.descFactorial]
  unfold tolerance at h₁ h₂
  linarith [a_pos]

theorem speed_pos (ht : 0 < T) : 0 < P.speed T :=
  div_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos) ht

@[simp] theorem time_zero (T : ℝ) : P.time T 0 = -1 := by simp [time]
theorem time_end (ht : 0 < T) : P.time T T = Real.sqrt P.S := by
  rw [time,speed,div_mul_cancel₀ _ ht.ne']; ring

theorem time_mono (ht : 0 < T) : StrictMono (P.time T) :=
  fun _ _ h => add_lt_add_left (mul_lt_mul_of_pos_left h (P.speed_pos ht)) _

theorem time_mem (ht : 0 < T) {t : ℝ} (htt : t ∈ Icc 0 T) :
    P.time T t ∈ Icc (-1) (Real.sqrt P.S) :=
  ⟨(P.time_zero T).symm.trans_le ((P.time_mono ht).monotone htt.1),
   ((P.time_mono ht).monotone htt.2).trans_eq (P.time_end ht)⟩

theorem cubic_smooth (T : ℝ) : ContDiff ℝ ∞ (P.cubic T) :=
  contDiff_const.mul (P.raw_smooth.comp (f:=P.time T) (by unfold time; fun_prop))

theorem affine_smooth (T : ℝ) : ContDiff ℝ ∞ (P.affine T) := by
  unfold affine time
  fun_prop

theorem cubic_third (ht : 0 < T) {t : ℝ} (htt : t ∈ Icc 0 T) :
    iteratedDeriv 3 (P.cubic T) t < 0 := by
  have he : P.cubic T = fun x => P.speed T * ((fun y => P.raw (y + (-1))) (P.speed T*x)) := rfl
  rw [he,iteratedDeriv_const_mul_field,scale_deriv (fun y => P.raw (y+(-1))),
    iteratedDeriv_comp_add_const]
  exact mul_neg_of_pos_of_neg (P.speed_pos ht) (mul_neg_of_pos_of_neg (pow_pos (P.speed_pos ht) _)
    (P.raw_third (P.time_mem ht htt)))

theorem space (ht : 0 < T) : FourSpace T (P.cubic T) (P.cubic T) (P.affine T) := by
  have hc := P.cubic_smooth T
  refine ⟨hc.contDiffOn,hc.contDiffOn,(P.affine_smooth T).contDiffOn,ect_four ht hc.contDiffOn ?_,
    span_four.mpr ⟨0,0,0,1,by simp⟩,span_four.mpr ⟨2*b*P.speed T,-2*b*(P.speed T)^2,0,0,?_⟩⟩
  · intro t htt
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht) (hc.contDiffAt.of_le (by simp)) htt]
    exact (P.cubic_third ht htt).ne
  · intro t _
    unfold affine time
    ring

end Pair
end AbelChebyshev.Bounded
end

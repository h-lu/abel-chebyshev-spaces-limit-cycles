module

public import Abel.Pulse.Criterion
public import Abel.Smooth.Integral

/-!
# The moment of a positive short pulse

The integrand can be differentiated on a neighborhood of the closed
support interval. For every order its derivative has constant strict
sign in the interior. This will rule out all additional positive zeros.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Raise
open Global Pulse Intercept Smooth

def density (n : ℕ) (w : ℝ) := (Pulse.arg true w)^(2*n+1) * w^(n+1)
def kernel (n : ℕ) (w z : ℝ) := density n w * Real.sqrt (z+2*w)
def moment (n : ℕ) (z : ℝ) := ∫ w in (1/4:ℝ)..(3/4), kernel n w z

variable {w z : ℝ}

theorem density_eq (n : ℕ) (hw : w ∈ Icc (1/4:ℝ) (3/4)) :
    density n w = template n true 0 w := by
  have hp : 0 ≤ Pulse.arg true w := by
    simp only [Pulse.arg,rate,shift,ite_true]
    nlinarith [hw.1,hw.2,mul_nonneg (sub_nonneg.mpr hw.1) (sub_nonneg.mpr hw.2)]
  unfold density template mask
  rw [ramp_eq,ramp_eq,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq hp,← pow_mul]
  simp only [power,ite_true,pow_succ,one_pow,mul_one]
  ring

theorem moment_eq (n : ℕ) (z : ℝ) :
    moment n z = ∫ w in (0:ℝ)..1, template n true 0 w * Real.sqrt (z+2*w) := by
  let f := fun w => template n true 0 w * Real.sqrt (z+2*w)
  have hf : Continuous f := (template_cont _ _ _).mul (by fun_prop)
  have he (a b : ℝ) (h : ∀ t ∈ uIcc a b, t ≤ 1/4 ∨ 3/4 ≤ t) :
      (∫ t in a..b, f t) = 0 := by
    have hu : EqOn f 0 (uIcc a b) := fun t ht => by simp [f,pulse_off n (h t ht)]
    rw [intervalIntegral.integral_congr hu]
    simp
  change _ = ∫ w in (0:ℝ)..1, f w
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (1/4))
    (hf.intervalIntegrable _ 1),he 0 (1/4) (by rw [uIcc_of_le (by norm_num)]; exact fun _ ht => .inl ht.2),
    zero_add,← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (1/4) (3/4))
    (hf.intervalIntegrable _ 1),he (3/4) 1 (by rw [uIcc_of_le (by norm_num)]; exact fun _ ht => .inr ht.1),
    add_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num)]
  intro w hw
  change kernel n w z = f w
  rw [kernel,density_eq n hw]

theorem kernel_smooth (n : ℕ) (hz : 0 ≤ z) (hw : w ∈ uIcc (1/4:ℝ) (3/4)) :
    ContDiffAt ℝ ∞ (Function.uncurry (kernel n)) (w,z) := by
  rw [uIcc_of_le (by norm_num)] at hw
  have hp : 0 < z+2*w := by linarith [hw.1]
  exact (show ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => density n x.1) (w,z) by
    unfold density Pulse.arg; fun_prop).mul ((contDiffAt_snd.add (contDiffAt_const.mul contDiffAt_fst)).sqrt hp.ne')

theorem moment_smooth (n : ℕ) (hz : 0 ≤ z) : ContDiffAt ℝ ∞ (moment n) z := by
  apply smooth_integral (F:=fun z w => kernel n w z)
  intro w hw
  exact (kernel_smooth n hz hw).comp (f:=fun t : ℝ × ℝ => (t.2,t.1)) (z,w) (by fun_prop)

theorem half_nonzero (j : ℕ) : (descPochhammer ℝ j).eval (1/2) ≠ 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_natCast]
    refine mul_ne_zero ih ?_
    rcases j with _|j
    · norm_num
    push_cast
    linarith [(Nat.cast_nonneg (α:=ℝ) j)]

theorem moment_jet (n j : ℕ) (hz : 0 ≤ z) :
    iteratedDeriv j (moment n) z =
      (descPochhammer ℝ j).eval (1/2) *
        ∫ w in (1/4:ℝ)..(3/4), density n w * (z+2*w)^((1:ℝ)/2-j) := by
  unfold moment
  rw [integral_jet (F:=kernel n) (fun _ => kernel_smooth n hz) j,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro w _
  change iteratedDeriv j (fun y => density n w * Real.sqrt (y+2*w)) z = _
  simp only [Real.sqrt_eq_rpow]
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_add_const j (fun t : ℝ => t^((1:ℝ)/2)) (2*w),
    iteratedDeriv_eq_iterate]
  dsimp only
  rw [Real.iter_deriv_rpow_const]
  ring

theorem moment_nonzero (n j : ℕ) (hz : 0 ≤ z) : iteratedDeriv j (moment n) z ≠ 0 := by
  rw [moment_jet n j hz]
  refine mul_ne_zero (half_nonzero _) (ne_of_gt ?_)
  apply intervalIntegral.integral_pos (by norm_num)
  · intro w hw
    have hp : 0 < z+2*w := by linarith [hw.1]
    exact ((show ContinuousAt (density n) w by unfold density Pulse.arg; fun_prop).mul
      ((show ContinuousAt (fun t => z+2*t) w by fun_prop).rpow_const (.inl hp.ne'))).continuousWithinAt
  · intro w hw
    have hp : 0 < z+2*w := by linarith [hw.1]
    rw [density_eq n ⟨hw.1.le,hw.2⟩]
    rcases hw.2.eq_or_lt with rfl|hw'
    · rw [pulse_off n (.inr le_rfl),zero_mul]
    exact (mul_pos (pulse_pos n ⟨hw.1,hw'⟩) (Real.rpow_pos_of_pos hp _)).le
  · refine ⟨1/2,by constructor <;> norm_num,?_⟩
    rw [density_eq n (by constructor <;> norm_num)]
    exact mul_pos (pulse_pos _ (by constructor <;> norm_num)) (Real.rpow_pos_of_pos (by linarith) _)

theorem moment_taylor (n j : ℕ) : taylor j (moment n) ≠ 0 :=
  mt (taylor_eq_zero _ _).mp (moment_nonzero _ _ le_rfl)

end AbelChebyshev.Raise
end

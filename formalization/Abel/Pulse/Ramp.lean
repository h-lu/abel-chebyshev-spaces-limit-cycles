module

public import Abel.Global.Close
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# A finite-smoothness cutoff and its analytic regularization

At η=0 the ramp is twice the positive part to the power 2n+1.
For η>0 it is real analytic everywhere. Its complex expression uses
the square root with positive real part off the negative real axis.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexOrder
set_option autoImplicit false
namespace AbelChebyshev.Pulse

def ramp (n : ℕ) (η x : ℝ) := x^(2*n+1) + (x^2+η^2)^((n:ℝ)+1/2)
def rampC (n : ℕ) (η : ℝ) (z : ℂ) :=
  z^(2*n+1) + (z^2+(η:ℂ)^2)^n * Complex.sqrt (z^2+(η:ℂ)^2)

variable {n : ℕ} {η x : ℝ} {z : ℂ}

theorem ramp_eq (n : ℕ) (η x : ℝ) :
    ramp n η x = x^(2*n+1) + (x^2+η^2)^n * Real.sqrt (x^2+η^2) := by
  rw [ramp,Real.rpow_add_of_nonneg (by positivity) (by positivity) (by positivity),
    Real.rpow_natCast,Real.sqrt_eq_rpow]

theorem ramp_smooth (n : ℕ) : ContDiff ℝ n (Function.uncurry (ramp n)) := by
  unfold Function.uncurry ramp
  exact (contDiff_snd.pow _).add
    (((contDiff_snd.pow _).add (contDiff_fst.pow _)).rpow_const_of_le (by linarith))

theorem ramp_reg (n : ℕ) (h : 0 < x^2 + η^2) :
    ContDiffAt ℝ ω (Function.uncurry (ramp n)) (η,x) :=
  (contDiffAt_snd.pow _).add
    (((contDiffAt_snd.pow _).add (contDiffAt_fst.pow _)).rpow_const_of_ne h.ne')

theorem ramp_one (n : ℕ) (η : ℝ) : 0 < ramp n η 1 := by unfold ramp; positivity

theorem ramp_zero (n : ℕ) (h : x ≤ 0) : ramp n 0 x = 0 := by
  rw [ramp_eq,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs,abs_of_nonpos h,
    ← pow_mul,pow_succ]
  ring

theorem ramp_pos (n : ℕ) (h : 0 < x) : 0 < ramp n 0 x := by unfold ramp; positivity

theorem ramp_real (n : ℕ) (η x : ℝ) : rampC n η x = ↑(ramp n η x) := by
  have hp : 0 ≤ ((x^2+η^2:ℝ):ℂ) := Complex.nonneg_iff.mpr ⟨by simpa only [Complex.ofReal_re] using add_nonneg (sq_nonneg x) (sq_nonneg η),rfl⟩
  have he : Complex.sqrt ((x:ℂ)^2+(η:ℂ)^2) = ↑(Real.sqrt (x^2+η^2)) := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add,
      Complex.sqrt_of_nonneg hp,Complex.ofReal_re]
  rw [ramp_eq,rampC,he]
  push_cast; rfl

theorem rampC_zero (n : ℕ) (hz : z.re < 0) : rampC n 0 z = 0 := by
  have he : Complex.sqrt (z^2) = -z := by
    have ht : 0 < (-z).re := by simp [hz]
    simpa only [neg_sq,Complex.sqrt] using Complex.sq_cpow_two_inv ht
  rw [rampC,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),add_zero,he,← pow_mul,pow_succ]
  ring

theorem to_slit (hz : z.re ≠ 0) (η : ℝ) : z^2+(η:ℂ)^2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : z.im = 0
  · left
    simp only [sq,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hi]
    nlinarith [sq_pos_of_ne_zero hz,sq_nonneg η]
  right
  simp only [sq,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  convert! mul_ne_zero (two_ne_zero : (2:ℝ) ≠ 0) (mul_ne_zero hz hi) using 1
  ring

theorem rampC_cont (n : ℕ) (h : z^2+(η:ℂ)^2 ∈ Complex.slitPlane) :
    ContinuousAt (Function.uncurry (rampC n)) (η,z) := by
  have hc : ContinuousAt (fun v : ℝ × ℂ => v.2^2+(v.1:ℂ)^2) (η,z) := by fun_prop
  exact (continuousAt_snd.pow _).add ((hc.pow _).mul
    ((Complex.differentiableAt_sqrt h).continuousAt.comp_of_eq hc rfl))

theorem rampC_diff (n : ℕ) (h : z^2+(η:ℂ)^2 ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (rampC n η) z := by
  have hd : DifferentiableAt ℂ (fun z : ℂ => z^2+(η:ℂ)^2) z := by fun_prop
  exact (differentiableAt_id.pow _).add ((hd.pow _).mul
    ((Complex.differentiableAt_sqrt h).comp z (f:=fun z : ℂ => z^2+(η:ℂ)^2) hd))

end AbelChebyshev.Pulse
end

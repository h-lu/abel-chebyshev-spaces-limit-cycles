module

public import Abel.Raise.Moment

/-!
# Even Taylor rows under the substitution z = x²
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Raise
open Global Intercept Smooth

variable {f : ℝ → ℝ} {m : ℕ}

theorem taylor_x (hf : ContDiffAt ℝ ∞ f 0) (j : ℕ) :
    taylor (j+1) (fun x => x * f x) = taylor j f := by
  rw [taylor,taylor,mul_x_deriv (hf.of_le (by simp)),Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,mul_div_mul_left _ _ (by positivity)]

theorem taylor_next (hf : ContDiffAt ℝ ∞ f 0) (j : ℕ) :
    taylor (j+1) f = taylor j (step f) := by
  rw [taylor,taylor,step_deriv hf,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,mul_div_mul_left _ _ (by positivity)]

theorem smooth_sq (hf : ContDiffAt ℝ ∞ f 0) :
    ContDiffAt ℝ ∞ (fun x => f (x^2)) 0 := by
  apply ContDiffAt.comp (f:=fun x : ℝ => x^2) (g:=f)
  · simpa only [zero_pow (by decide : 2 ≠ 0)]
  fun_prop

theorem taylor_sq (hf : ContDiffAt ℝ ∞ f 0) (j : ℕ) :
    taylor (2*j) (fun x => f (x^2)) = taylor j f := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    have hsq : Tendsto (fun x : ℝ => x^2) (𝓝 0) (𝓝 0) := by
      simpa using! ((continuous_id'.pow 2).tendsto (0:ℝ))
    have he : (fun x => f (x^2)) =ᶠ[𝓝 0] fun x => f 0 + x*(x*step f (x^2)) := by
      filter_upwards [hsq.eventually (factor hf)] with x hx
      rw [← mul_assoc,← sq,← hx]
      ring
    have ht := smooth_sq (smooth_step hf)
    rw [taylor_next hf,← ih (smooth_step hf),← taylor_x ht,
      ← taylor_x (f:=fun x => x * step f (x^2)) (contDiffAt_id.mul ht),show 2*(j+1) = 2*j+1+1 by omega,taylor,taylor,
      he.iteratedDeriv_eq,iteratedDeriv_const_add (by omega)]

theorem hit_sq (hf : ContDiffAt ℝ ∞ f 0) (h : Hit m f 0) :
    Hit (2*m) (fun x => f (x^2)) 0 := by
  constructor
  · have ht : Tendsto (fun x : ℝ => x^2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using! ((continuous_id'.pow 2).tendsto (0:ℝ)).mono_left
          (nhdsWithin_le_nhds (s:=Ioi 0))
      exact eventually_mem_nhdsWithin.mono fun _ hp => pow_pos hp _
    have he : (fun x => f (x^2)) =ᶠ[𝓝[>] 0] fun x => x^(2*m)*drop m f (x^2) :=
      (ht.eventually (divided_right hf (pin_zero.mp h.1))).mono fun x hx => by
        simpa only [pow_mul] using hx
    rw [pin_zero]
    intro j hj
    rw [← taylor_eq_zero,right_taylor (smooth_sq hf) (smooth_sq (drop_smooth hf m)).continuousAt
      he j hj.le,zero_pow (by omega),zero_mul]
  rw [ne_eq,← taylor_eq_zero,taylor_sq hf,taylor_eq_zero]
  exact h.2

end AbelChebyshev.Raise
end

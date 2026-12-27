module

public import Abel.Short.Parameters

/-!
# Agreement of the two short equations with the original trajectories
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Short
open Arc Inward Intercept Global Pulse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → Coeff} {K : Set ℂ} {m n : ℕ} {z : Index E} {x μ : ℝ}

def changed (m n : ℕ) (G : E → Coeff) (z : Index E) :=
  adjust m n (scale z) 0 z.2.2.1 (G z.2.1)

def direct (m n : ℕ) (G : E → Coeff) (z : Index E) (x μ : ℝ) :=
  outgoing (cubicPart z.1 z.2.2.2) (damping m n G z μ) x

def Reaches (m n : ℕ) (G : E → Coeff) (z : Index E) (x μ y : ℝ) :=
  ExistsOn one_pos (1/x,cubicPart z.1 z.2.2.2,-damping m n G z μ) ∧
  0 < direct m n G z x μ ∧
  Journey 1 (right (arc (G z.2.1))) (scale z ^ 2) (z.1*direct m n G z x μ) y

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem pulse_scale (hm : 5 ≤ m) (z : Index E) :
    powerAt m z * pulse m z = z.1*z.2.2.2^2 * z.2.2.1 * scale z ^ (2*m-3) := by
  unfold powerAt pulse scale
  rw [mul_pow,show 2*m-2 = (2*m-3)+1 by omega,
    show 2*m-1 = (2*m-3)+2 by omega,pow_succ,pow_add]
  ring

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem repair_scale (hn : m ≤ n) (G : E → Coeff) (z : Index E) :
    powerAt m z * repair m n G z = z.1*z.2.2.2^2 * mismatch n (G z.2.1) * scale z ^ (2*n) := by
  unfold powerAt repair scale
  rw [mul_pow,← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega),
    pow_succ,pow_add]
  ring

theorem damping_adjust (hm : 5 ≤ m) (hn : m ≤ n) (G : E → Coeff)
    (hp : 0 < scale z) (w : Time) :
    damping m n G z (powerAt m z) w =
      z.1*z.2.2.2^2 * upper (changed m n G z) (scale z ^ 2*w.val) := by
  have h₁ := upper_short m n true hp w
  have h₂ := upper_short m n false hp w
  simp only [degree,ite_true,Bool.false_eq_true,ite_false] at h₁ h₂
  have he (t : ℝ) : upper (changed m n G z) t = upper (G z.2.1) t +
      z.2.2.1 * upper (piece m n true (scale z) 0) t +
      mismatch n (G z.2.1) * upper (piece m n false (scale z) 0) t := rfl
  rw [he,h₁,h₂,damping,ContinuousMap.add_apply,ContinuousMap.smul_apply,basic_apply,
    ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    ContinuousMap.smul_apply]
  simp only [smul_eq_mul]
  rw [mul_add,← mul_assoc,← mul_assoc,pulse_scale hm,repair_scale hn]
  ring

theorem reach_old (h : localized K (scale z)) (hs : 0 < z.1) (hx : 0 < x)
    (hv : Inward.Small (arc (G z.2.1))) (m n : ℕ) :
    Reaches m n G z x 0 (Inward.terminal (right (arc (G z.2.1))) (1/(z.1*x))) := by
  have ht : (z.1*z.2.2.2)^2 ≤ 1 := by change scale z ^ 2 ≤ 1; nlinarith [h.1,h.2.1]
  exact cut hs hx ht hv.r (fun w => by simp [damping,basic_apply,scale])

theorem reach_new (h : localized K (scale z)) (hs : 0 < z.1) (hx : 0 < x)
    (hm : 5 ≤ m) (hn : m ≤ n) (hv : Inward.Small (arc (changed m n G z))) :
    Reaches m n G z x (powerAt m z)
      (Inward.terminal (right (arc (changed m n G z))) (1/(z.1*x))) := by
  have ht : (z.1*z.2.2.2)^2 ≤ 1 := by change scale z ^ 2 ≤ 1; nlinarith [h.1,h.2.1]
  obtain ⟨h₁,h₂,h₃⟩ := cut hs hx ht hv.r (damping_adjust hm hn G h.1)
  exact ⟨h₁,h₂,journey_eq h₃ (sq_nonneg _) (right_eq h.1 m n _ _)⟩

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem difference_eq (h : localized K (scale z)) (hs : 0 < z.1) (hx : 0 < x)
    (hv : Inward.Small (arc (G z.2.1))) (hw : Inward.Small (arc (changed m n G z))) :
    Inward.D (arc (changed m n G z)) (z.1*x) =
      Inward.D (arc (G z.2.1)) (z.1*x) +
      (Inward.terminal (right (arc (G z.2.1))) (1/(z.1*x)) -
        Inward.terminal (right (arc (changed m n G z))) (1/(z.1*x))) := by
  rw [hw.D_eq (mul_pos hs hx),hv.D_eq (mul_pos hs hx),gap,gap,Pi.sub_apply,Pi.sub_apply,
    changed,left_eq h]
  ring

end AbelChebyshev.Short
end

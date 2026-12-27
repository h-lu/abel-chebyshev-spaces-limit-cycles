module

public import Abel.Intercept.Ends
public import Abel.Smooth.Integral

/-!
# Polynomial densities for the first variation

The adjoint is taken in the real time variable on [0,1]. The
factor (1−t) at the final endpoint cancels all denominators from
the change of variable s = 1−(1−t)².
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Arc Inward

def a (k : ℕ) := 2*(k:ℝ)-1

theorem a_ne (k : ℕ) : a k ≠ 0 := by
  cases k with
  | zero => norm_num [a]
  | succ k => unfold a; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]

def adj (k : ℕ) (q : ℝ → ℝ) (x : ℝ) :=
  (((2*(k:ℝ)+1)*x - (19-2*k)*(1-x))*q x - 2*x*(1-x)*deriv q x) / a k

def poly (k : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => adj k (poly (k+1) n)

theorem poly_reg (k n : ℕ) (x : ℝ) : AnalyticAt ℝ (poly k n) x := by
  induction n generalizing k with
  | zero => exact analyticAt_const
  | succ n ih =>
    have h := (ih (k+1)).contDiffAt (n:=ω)
    have h' := (ih (k+1)).deriv.contDiffAt (n:=ω)
    rw [poly]
    apply ContDiffAt.analyticAt
    unfold adj; fun_prop

theorem poly_ne (k n : ℕ) : poly k n 1 ≠ 0 := by
  induction n generalizing k with
  | zero => exact one_ne_zero
  | succ n ih =>
    simp only [poly,adj,mul_one,sub_self,mul_zero,sub_zero,zero_mul]
    exact div_ne_zero (mul_ne_zero (by positivity) (ih _)) (a_ne k)

theorem s_deriv (t : ℝ) : HasDerivAt s (2*(1-t)) t := by
  unfold s
  convert! ((((hasDerivAt_id' t).const_sub 1).pow 2).const_sub 1) using 1
  simp

@[fun_prop] theorem s_cont : Continuous s := by unfold s; fun_prop

theorem s_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : s t ∈ Icc 0 1 := by
  unfold s; constructor <;> nlinarith [ht.1,ht.2,sq_nonneg (1-t)]

theorem s_pos {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : 0 < s t := by
  unfold s
  nlinarith [ht.1,ht.2]

def density (k : ℕ) (q F : ℝ → ℝ) (t : ℝ) :=
  s t^8 * (1-t)^(2*k) * q (s t) * F (s t)

def moment (k : ℕ) (q F : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..1, density k q F t

def boundary (k : ℕ) (q F : ℝ → ℝ) (t : ℝ) :=
  (1-t)^(2*k+1) * s t^9 * q (s t) * F (s t)

structure Dual (k : ℕ) (F G : ℝ → ℝ) (c : ℝ) : Prop where
  cont : ContinuousOn G (Icc 0 1)
  eq : ∀ x ∈ Icc (0:ℝ) 1, ∃ d, HasDerivAt F d x ∧
    2*x*d + a k * F x = a k*c * G x

variable {k : ℕ} {q F G : ℝ → ℝ} {t c : ℝ}

theorem density_cont (k : ℕ) (hq : Continuous q) (hF : ContinuousOn F (Icc 0 1)) :
    ContinuousOn (density k q F) (Icc 0 1) := by
  have h := hF.comp s_cont.continuousOn (fun _ h => s_mem h)
  unfold density
  exact ContinuousOn.mul (by fun_prop) h

set_option maxHeartbeats 500000 in
theorem Dual.deriv (h : Dual k F G c) (hq : AnalyticAt ℝ q (s t)) (ht : t ∈ Icc 0 1) :
    HasDerivAt (boundary k q F)
      (a k * (c*density (k+1) q G t - density k (adj k q) F t)) t := by
  obtain ⟨d,hF,he⟩ := h.eq _ (s_mem ht)
  have hd := (((((hasDerivAt_id' t).const_sub 1).pow (2*k+1)).mul
    ((s_deriv t).pow 9)).mul (hq.differentiableAt.hasDerivAt.comp t (s_deriv t))).mul
    (hF.comp t (s_deriv t))
  convert! hd using 1
  simp only [density,adj,Function.comp_apply,Pi.pow_apply,Pi.mul_apply,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    show 2*(k+1) = 2*k+2 by omega,pow_add (1-t) (2*k)]
  have hw : (1-t)^2 = 1-s t := by unfold s; ring
  rw [hw]
  field_simp [a_ne]
  unfold a at *
  linear_combination -(s t^8 * (1-t)^(2*k) * (1-s t) * q (s t)) * he -
    s t^8 * (1-t)^(2*k) * (18*q (s t)*F (s t) + 2*s t*q (s t)*d +
      2*s t*_root_.deriv q (s t)*F (s t)) * hw

theorem Dual.integral (h : Dual k F G c) (hq : ∀ x, AnalyticAt ℝ q x) :
    moment k (adj k q) F = c * moment (k+1) q G := by
  have hc := continuous_iff_continuousAt.mpr fun x => (hq x).continuousAt
  have ha : Continuous (adj k q) := by
    have hd := continuous_iff_continuousAt.mpr fun x => (hq x).deriv.continuousAt
    unfold adj; fun_prop
  have hf : ContinuousOn F (Icc 0 1) := fun x hx =>
    (h.eq x hx).choose_spec.1.continuousAt.continuousWithinAt
  have h₁ := (density_cont (k+1) hc h.cont).const_mul c
  have h₂ := density_cont k ha hf
  have he := Smooth.integral_diff (fun t ht => (h.deriv (hq _) ht).hasDerivWithinAt)
    zero_le_one ((h₁.sub h₂).const_mul (a k))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (h₁.intervalIntegrable_of_Icc zero_le_one) (h₂.intervalIntegrable_of_Icc zero_le_one),
    intervalIntegral.integral_const_mul] at he
  have hz : boundary k q F 1 - boundary k q F 0 = 0 := by simp [boundary,s]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (he.trans hz)).resolve_left (a_ne k))).symm

end AbelChebyshev.Seed
end

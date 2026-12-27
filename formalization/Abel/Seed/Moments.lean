module

public import Abel.Seed.Euler

/-!
# The two moments for the mixed sign
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Arc Inward

def p (j : ℕ) (u : ℝ) := (1-u^2)^8 * poly 0 j (1-u^2)

theorem p_reg (j : ℕ) (u : ℝ) : AnalyticAt ℝ (p j) u := by
  have h : ContDiff ℝ ω (fun u : ℝ => 1-u^2) := by fun_prop
  exact (h.contDiffAt.analyticAt.pow 8).mul
    ((poly_reg 0 j _).comp (f:=fun u : ℝ => 1-u^2) h.contDiffAt.analyticAt)

@[fun_prop] theorem p_cont (j : ℕ) : Continuous (p j) :=
  continuous_iff_continuousAt.mpr fun x => (p_reg j x).continuousAt

@[simp] theorem p_even (j : ℕ) (u : ℝ) : p j (-u) = p j u := by simp [p]
@[simp] theorem p_ne (j : ℕ) : p j 0 ≠ 0 := by simp [p,poly_ne]

def P (j : ℕ) : Arc 1 := ⟨fun t => p j (1-t.val),by fun_prop⟩

@[simp] theorem P_apply (j : ℕ) (t : Time) : P j t = p j (1-t.val) := rfl

def atom (F : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 1)) : Arc 1 :=
  ofOn (hF.comp s_cont.continuousOn (fun _ h => s_mem h))

@[simp] theorem atom_apply (F : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 1)) (t : Time) :
    atom F hF t = F (s t) := rfl

theorem moment_total (j : ℕ) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1)) :
    total one_pos (P j * atom F hF) = moment 0 (poly 0 j) F := by
  rw [total_apply,moment]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  simp only [extend_at _ _ ht,ContinuousMap.mul_apply,P_apply,atom_apply,density,
    mul_zero,pow_zero,mul_one]
  rfl

theorem dual_one (k : ℕ) : Dual k id id ((2+a k)/a k) := by
  refine ⟨continuousOn_id,fun x _ => ⟨1,hasDerivAt_id x,?_⟩⟩
  rw [mul_div_cancel₀ _ (a_ne _)]
  simp; ring

theorem dual_two (k : ℕ) : Dual k (fun x => x^2) (fun x => x^2) ((4+a k)/a k) := by
  refine ⟨by fun_prop,fun x _ => ⟨_,(hasDerivAt_id' x).pow 2,?_⟩⟩
  rw [mul_div_cancel₀ _ (a_ne _)]
  norm_num; ring

theorem five {F : ℝ → ℝ} (c : ℕ → ℝ) (h : ∀ k, Dual k F F (c k)) :
    moment 0 (poly 0 5) F =
      (c 0*c 1*c 2*c 3*c 4) * moment 5 (fun _ => 1) F := by
  have step (k n : ℕ) : moment k (poly k (n+1)) F = c k * moment (k+1) (poly (k+1) n) F :=
    (h k).integral (poly_reg _ _)
  rw [step 0 4,step 1 3,step 2 2,step 3 1,step 4 0,poly]
  ring

def first := density 5 (fun _ => 1) id
def second := density 5 (fun _ => 1) (fun x => x^2)
def I := moment 5 (fun _ => 1) id
def J := moment 5 (fun _ => 1) (fun x => x^2)

theorem first_cont : Continuous first := by unfold first density; fun_prop
theorem second_cont : Continuous second := by unfold second density; fun_prop

theorem I_pos : 0 < I := by
  change 0 < ∫ t in (0:ℝ)..1, first t
  refine intervalIntegral.integral_pos one_pos first_cont.continuousOn ?_ ?_
  · intro t ht
    have h := s_pos ht
    have ht' := sub_nonneg.mpr ht.2
    unfold first density
    simp only [id]
    positivity
  · refine ⟨1/2,by norm_num,?_⟩
    norm_num [first,density,s]

theorem ratio : 20 * I = 31 * J := by
  let f := fun t : ℝ => (1-t)^11 * s t^10
  have hd (t : ℝ) : HasDerivAt f (20*first t - 31*second t) t := by
    convert! ((((hasDerivAt_id' t).const_sub 1).pow 11).mul ((s_deriv t).pow 10)) using 1
    simp only [first,second,density,Pi.pow_apply,id]
    have e : 1-s t = (1-t)^2 := by unfold s; ring
    norm_num
    linear_combination (20*(1-t)^10*s t^9) * e
  have h₁ := first_cont.continuousOn (s:=Icc 0 1) |>.const_mul (20:ℝ)
  have h₂ := second_cont.continuousOn (s:=Icc 0 1) |>.const_mul (31:ℝ)
  have he := Smooth.integral_diff (fun t _ => (hd t).hasDerivWithinAt) zero_le_one (h₁.sub h₂)
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable_of_Icc zero_le_one)
    (h₂.intervalIntegrable_of_Icc zero_le_one),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,show f 1 - f 0 = 0 by norm_num [f,s]] at he
  exact sub_eq_zero.mp he

theorem mixed : 0 < 6 * total one_pos (P 5 * atom id continuousOn_id) -
    total one_pos (P 5 * atom (fun x => x^2) (by fun_prop)) := by
  rw [moment_total,moment_total,five _ dual_one,five _ dual_two]
  change 0 < 6 * (_ * I) - _ * J
  norm_num [a]
  linarith [ratio,I_pos]

end AbelChebyshev.Seed
end

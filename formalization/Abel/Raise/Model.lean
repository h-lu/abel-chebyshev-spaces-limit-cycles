module

public import Abel.Raise.Square

/-!
# Exact rank and zeros of the limiting equation
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Raise
open Global Intercept Smooth

variable {m n : ℕ} {c A z : ℝ}

abbrev Controls (m : ℕ) := Vec m × ℝ

def model (n : ℕ) (c A : ℝ) (u : Controls m) (z : ℝ) :=
  (c*z^m + ∑ i : Fin m, u.1 i * z^i.val) + (A*u.2) * moment n z

def profile (n : ℕ) (c A : ℝ) (u : Controls m) (x : ℝ) :=
  model n c A u (x^2)

def rows (m : ℕ) (f : ℝ → ℝ) : Controls m :=
  (fun i => taylor (2*i.val) f,taylor (2*m) f)

def coeff (n : ℕ) (A : ℝ) (i : ℕ) := A*taylor i (moment n)

def solve (m n : ℕ) (c A : ℝ) : Controls m :=
  let e := -c/coeff n A m
  (fun i => -(e*coeff n A i.val), e)

theorem coeff_ne (hA : A ≠ 0) (n i : ℕ) : coeff n A i ≠ 0 :=
  mul_ne_zero hA (moment_taylor _ _)

theorem solve_last (hA : A ≠ 0) (m n : ℕ) (c : ℝ) :
    (solve m n c A).2 * coeff n A m = -c :=
  div_mul_cancel₀ _ (coeff_ne hA n m)

theorem profile_eq (n : ℕ) (c A : ℝ) (u : Controls m) (x : ℝ) :
    profile n c A u x = form c u.1 x + (A*u.2) * moment n (x^2) := by
  simp only [profile,model,form,pow_mul,mul_comm c]

theorem model_smooth (n : ℕ) (c A : ℝ) (u : Controls m) (hz : 0 ≤ z) :
    ContDiffAt ℝ ∞ (model n c A u) z :=
  (show ContDiffAt ℝ ∞ (fun t => c*t^m + ∑ i : Fin m, u.1 i * t^i.val) z by fun_prop).add
    (contDiffAt_const.mul (moment_smooth n hz))

theorem profile_smooth (n : ℕ) (c A : ℝ) (u : Controls m) :
    ContDiffAt ℝ ∞ (profile n c A u) 0 := smooth_sq (model_smooth n c A u le_rfl)

theorem model_deriv (n : ℕ) (c A : ℝ) (u : Controls m) (hz : 0 ≤ z) (j : ℕ) :
    iteratedDeriv j (model n c A u) z =
      (c*((m.descFactorial j:ℝ) * z^(m-j)) +
        ∑ i : Fin m, u.1 i * ((i.val.descFactorial j:ℝ) * z^(i.val-j))) +
      A*u.2 * iteratedDeriv j (moment n) z := by
  have hc : ContDiffAt ℝ j (fun t : ℝ => c*t^m) z := by fun_prop
  have hv : ContDiffAt ℝ j (fun t : ℝ => ∑ i : Fin m, u.1 i * t^i.val) z := by fun_prop
  unfold model
  rw [iteratedDeriv_fun_add (hc.add hv) (contDiffAt_const.mul ((moment_smooth n hz).of_le (by simp))),
    iteratedDeriv_fun_add hc hv,iteratedDeriv_fun_sum
      (f:=fun i : Fin m => fun t => u.1 i * t^i.val) (by intros; fun_prop)]
  simp only [iteratedDeriv_const_mul_field,iteratedDeriv_pow]

theorem mono_jet (i j : ℕ) :
    (i.descFactorial j:ℝ) * 0^(i-j) = if i = j then (j.factorial:ℝ) else 0 := by
  rcases lt_trichotomy i j with h|h|h
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h,h.ne]
  · simp [h,Nat.descFactorial_self]
  simp [zero_pow (Nat.sub_pos_of_lt h).ne',h.ne']

theorem model_low (n : ℕ) (c A : ℝ) (u : Controls m) (i : Fin m) :
    taylor i.val (model n c A u) = u.1 i + u.2 * coeff n A i.val := by
  rw [taylor,model_deriv n c A u le_rfl]
  simp only [mono_jet,ite_eq_right i.isLt.ne',mul_zero,zero_add,Fin.val_inj,mul_ite,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [add_div,mul_div_cancel_right₀ _ (by positivity),coeff,taylor]
  ring

theorem model_top (n : ℕ) (c A : ℝ) (u : Controls m) :
    taylor m (model n c A u) = c + u.2 * coeff n A m := by
  rw [taylor,model_deriv n c A u le_rfl]
  have he (i : Fin m) := i.isLt.ne
  simp only [mono_jet,he,ite_true,ite_false,mul_zero,Finset.sum_const_zero,add_zero]
  rw [add_div,mul_div_cancel_right₀ _ (by positivity),coeff,taylor]
  ring

theorem model_high (n : ℕ) (c A : ℝ) (u : Controls m) (hz : 0 ≤ z) :
    iteratedDeriv (m+1) (model n c A u) z = A*u.2 * iteratedDeriv (m+1) (moment n) z := by
  rw [model_deriv n c A u hz]
  simp

theorem model_zero (hA : A ≠ 0) (m n : ℕ) (c : ℝ) :
    pin (m+1) (model n c A (solve m n c A)) 0 = 0 := by
  rw [pin_zero]
  intro j hj
  rw [← taylor_eq_zero]
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | h
  · rw [model_top,solve_last hA,add_neg_cancel]
  rw [model_low n c A _ ⟨j,h⟩]
  exact neg_add_cancel _

theorem model_ne (hc : c ≠ 0) (hA : A ≠ 0) (m n : ℕ) (hz : 0 ≤ z) :
    iteratedDeriv (m+1) (model n c A (solve m n c A)) z ≠ 0 := by
  rw [model_high n c A _ hz]
  exact mul_ne_zero (mul_ne_zero hA (div_ne_zero (neg_ne_zero.mpr hc) (coeff_ne hA n m)))
    (moment_nonzero _ _ hz)

theorem profile_hit (hc : c ≠ 0) (hA : A ≠ 0) (m n : ℕ) :
    Hit (2*(m+1)) (profile n c A (solve m n c A)) 0 :=
  hit_sq (model_smooth n c A _ le_rfl) ⟨model_zero hA m n c,model_ne hc hA m n le_rfl⟩

theorem profile_nonzero (hc : c ≠ 0) (hA : A ≠ 0) (m n : ℕ) {x : ℝ} (hx : 0 < x) :
    profile n c A (solve m n c A) x ≠ 0 := by
  intro h
  exact (sq_pos_of_pos hx).ne' (no_extra (I:=Ici (0:ℝ)) ordConnected_Ici
    (fun _ ht => (model_smooth n c A _ ht).of_le (by simp)) le_rfl
    (pin_zero.mp (model_zero hA m n c)) (fun _ ht => model_ne hc hA m n ht)
    (sq_nonneg x) h)

end AbelChebyshev.Raise
end

module

public import Abel.Short.Variation

/-!
# Time profiles in the rescaled interval

The unsmoothed functions are analytic in the scale as elements of the
space of continuous paths. Near the initial time their scalar expressions
are analytic in both variables.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Short
open Arc Intercept Inward Global Pulse

def sample (n : ℕ) (i : Bool) : Arc 1 :=
  ⟨fun t => template n i 0 t.val,(template_cont n i 0).comp continuous_subtype_val⟩

def shape (n : ℕ) (i : Bool) (ρ : ℝ) : Arc 1 :=
  sample n i * (1 - scalar 1 (ρ^2/2) * Intercept.arg)^(n+1)

theorem shape_apply (n : ℕ) (i : Bool) (ρ : ℝ) (w : Time) :
    shape n i ρ w = layer n i ρ 0 w.val := by
  simp [shape,layer,sample,Intercept.arg,div_mul_eq_mul_div]

theorem shape_reg (n : ℕ) (i : Bool) : ContDiff ℝ ω (shape n i) := by
  unfold shape; fun_prop

theorem layer_reg (n : ℕ) (i : Bool) (ρ : ℝ) :
    ContDiffAt ℝ ω (fun z : ℝ × ℝ => layer n i z.1 0 z.2) (ρ,0) :=
  ((template_reg n i (η:=0) (.inl (arg_zero i))).comp
    (f:=fun z : ℝ × ℝ => (0,z.2)) (ρ,0) (by fun_prop)).mul (by fun_prop)

variable {ρ x : ℝ} {K : Set ℂ}

theorem pulse_total (n : ℕ) (hx : 0 < x) :
    total one_pos (shape n true 0 * reciprocal x 0) = Raise.moment n (x^2) := by
  rw [Raise.moment_eq,total_apply]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  rw [extend_at _ _ ht,ContinuousMap.mul_apply,shape_apply,reciprocal_init hx]
  simp [layer]

theorem pulse_variation (n : ℕ) (e : ℝ) (hx : 0 < x) :
    deriv (fun μ : ℝ => outgoing (plain 1) (μ • (e • shape n true 0)) x ^ 2 / 2) 0 =
      e * Raise.moment n (x^2) := by
  rw [variation hx,smul_mul_assoc,map_smul,pulse_total n hx,smul_eq_mul]

theorem upper_short (m n : ℕ) (i : Bool) (hp : 0 < ρ) (t : Time) :
    upper (piece m n i ρ 0) (ρ^2*t.val) = ρ^degree m n i * shape n i ρ t := by
  rw [upper,piece_val,sub_sub_cancel,mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne'),shape_apply]

theorem left_eq (h : localized K ρ) (m n : ℕ) (e : ℝ) (b : Coeff) :
    left (arc (adjust m n ρ 0 e b)) = left (arc b) := by
  ext t
  have hp : ρ^2 ≤ 1-(t.val-1) := by nlinarith [h.1,h.2.1,t.property.2]
  change lower (adjust m n ρ 0 e b) t.val = lower b t.val
  simp [lower,adjust,piece_off m n true h.1 hp,piece_off m n false h.1 hp]

theorem right_eq (hp : 0 < ρ) (m n : ℕ) (e : ℝ) (b : Coeff)
    (t : Time) (ht : ρ^2 ≤ t.val) :
    right (arc (adjust m n ρ 0 e b)) t = right (arc b) t := by
  have he : ρ^2 ≤ 1-(1-t.val) := by rwa [sub_sub_cancel]
  change upper (adjust m n ρ 0 e b) t.val = upper b t.val
  simp [upper,adjust,piece_off m n true hp he,piece_off m n false hp he]

end AbelChebyshev.Short
end

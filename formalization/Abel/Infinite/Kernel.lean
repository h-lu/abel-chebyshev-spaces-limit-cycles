module

public import Abel.Infinite.Section

/-!
# Strict signs of every higher variation at the escape section

The first derivative of the kernel is (q−1)/(V(V+βt)). Differentiating
negative real powers of these two positive factors gives a sum with
positive coefficients after changing sign. This avoids series inversion.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite

variable (i : Bool) {t z : ℝ}

def ray (t z : ℝ) := radius i t z + β i*t
def mono (t c d z : ℝ) := ray i t z ^ (-c) * radius i t z ^ (-d)
def row (t z : ℝ) := kernel i t (radius i t z)

theorem ray_pos (ht : 0 < t) : 0 < ray i t 0 :=
  add_pos (radius_pos i ht) (mul_pos (β_pos i) ht)

theorem ray_regular (ht : 0 < t) : ContDiffAt ℝ ω (Function.uncurry (ray i)) (t,0) :=
  (radius_regular i ht).add (contDiffAt_const.mul contDiffAt_fst)

theorem row_regular (ht : 0 < t) : ContDiffAt ℝ ω (Function.uncurry (row i)) (t,0) :=
  contDiffAt_const.mul ((ray_regular i ht).rpow contDiffAt_const (ray_pos i ht).ne')

theorem mono_regular (ht : 0 < t) (c d : ℝ) : ContDiffAt ℝ ω (mono i t c d) 0 :=
  ((regular_slice (ray_regular i ht)).contDiffAt.rpow contDiffAt_const (ray_pos i ht).ne').mul
    ((radius_analytic i ht).contDiffAt.rpow contDiffAt_const (radius_pos i ht).ne')

theorem row_first (ht : 0 < t) :
    deriv (row i t) =ᶠ[𝓝 0] fun z => (q i-1) * mono i t 1 1 z := by
  filter_upwards [radius_deriv i ht] with z hv
  have h := add_pos hv.1 (mul_pos (β_pos i) ht)
  have hd := (((hv.2.add_const (β i*t)).rpow_const (p:=q i-1) (.inl h.ne')).const_mul
    (exponent i)).deriv
  change deriv (fun y => exponent i * (radius i t y + β i*t)^(q i-1)) z = _
  rw [hd]
  unfold kernel mono ray
  rw [Real.rpow_sub_one h.ne' (q i-1), Real.rpow_neg h.le,Real.rpow_neg hv.1.le,
    Real.rpow_one, Real.rpow_one]
  have hp := exponent_pos i
  have hq := Real.rpow_pos_of_pos h (q i-1)
  have hv' := hv.1
  field_simp

theorem mono_deriv (ht : 0 < t) (c d : ℝ) :
    deriv (mono i t c d) =ᶠ[𝓝 0] fun z =>
      -((c+d)/exponent i * mono i t (c+q i) (d+1) z +
        d*(β i*t)/exponent i * mono i t (c+q i) (d+2) z) := by
  filter_upwards [radius_deriv i ht] with z hv
  have hp := hv.1
  have h := add_pos hp (mul_pos (β_pos i) ht)
  have hd := (((hv.2.add_const (β i*t)).rpow_const (p:=-c) (.inl h.ne')).mul
    (hv.2.rpow_const (p:=-d) (.inl hp.ne'))).deriv
  change deriv ((fun y => (radius i t y + β i*t)^(-c)) * fun y => radius i t y^(-d)) z = _
  rw [hd]
  unfold mono kernel ray
  rw [Real.rpow_sub_one h.ne' (-c),Real.rpow_sub_one hp.ne' (-d),
    Real.rpow_sub_one h.ne' (q i),show -(c+q i) = -c + -(q i) by ring,
    show -(d+1) = -d-1 by ring,show -(d+2) = -d-1-1 by ring,
    Real.rpow_add h,Real.rpow_neg h.le (q i),Real.rpow_sub_one hp.ne' (-d-1),
    Real.rpow_sub_one hp.ne' (-d)]
  have he := exponent_pos i
  have hq := Real.rpow_pos_of_pos h (q i)
  field_simp
  ring

theorem mono_alternates (ht : 0 < t) (n : ℕ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    0 < (-1:ℝ)^n * iteratedDeriv n (mono i t c d) 0 := by
  induction n generalizing c d with
  | zero =>
    simp only [pow_zero,one_mul,iteratedDeriv_zero,mono]
    exact mul_pos (Real.rpow_pos_of_pos (ray_pos i ht) _)
      (Real.rpow_pos_of_pos (radius_pos i ht) _)
  | succ n ih =>
    have he := exponent_pos i
    have hb := β_pos i
    have h₁ := ih (add_pos hc (q_pos i)) (add_pos hd one_pos)
    have h₂ := ih (add_pos hc (q_pos i)) (add_pos hd two_pos)
    have hf : ContDiffAt ℝ n (fun z => (c+d)/exponent i * mono i t (c+q i) (d+1) z) 0 :=
      contDiffAt_const.mul ((mono_regular i ht _ _).of_le (by simp))
    have hg : ContDiffAt ℝ n (fun z => d*(β i*t)/exponent i * mono i t (c+q i) (d+2) z) 0 :=
      contDiffAt_const.mul ((mono_regular i ht _ _).of_le (by simp))
    rw [iteratedDeriv_succ',(mono_deriv i ht c d).iteratedDeriv_eq,
      iteratedDeriv_fun_neg,iteratedDeriv_fun_add hf hg,iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field,pow_succ]
    linarith [mul_pos (show 0 < (c+d)/exponent i by positivity) h₁,
      mul_pos (show 0 < d*(β i*t)/exponent i by positivity) h₂]

theorem row_alternates (ht : 0 < t) (n : ℕ) :
    0 < ((-1:ℝ)^n * (q i-1)) * iteratedDeriv (n+1) (row i t) 0 := by
  rw [iteratedDeriv_succ',(row_first i ht).iteratedDeriv_eq,iteratedDeriv_const_mul_field]
  have hq := sq_pos_of_ne_zero (sub_ne_zero.mpr (q_ne i))
  linarith [mul_pos hq (mono_alternates i ht n one_pos one_pos)]

end AbelChebyshev.Infinite
end

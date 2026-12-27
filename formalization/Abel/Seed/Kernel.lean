module

public import Abel.Seed.Moments

/-!
# The square-root test in compact initial coordinates
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Arc Inward

def z (r : Coord) (x : ℝ) := 1-r.val^2*(1-x)
def kernel (r : Coord) (k : ℕ) (x : ℝ) := z r x ^ ((1:ℝ)/2 - k)

variable {r : Coord} {x : ℝ}

theorem z_ge (r : Coord) (hx : x ∈ Icc (0:ℝ) 1) : x ≤ z r x := by
  unfold z
  linarith [mul_le_mul_of_nonneg_right (coord_sq r) (sub_nonneg.mpr hx.2)]

theorem z_pos (hr : Inside r) (hx : x ∈ Icc (0:ℝ) 1) : 0 < z r x := by
  unfold z
  nlinarith [inside_iff.mp hr,hx.1,sq_nonneg r.val]

theorem z_w (r : Coord) (t : Time) : z r (s t) = w (r,t)^2 := by
  rw [w_sq,z,s]; ring

theorem kernel_reg (hr : Inside r) (k : ℕ) : ContinuousOn (kernel r k) (Icc 0 1) := by
  intro x hx
  exact ((show Continuous (z r) by unfold z; fun_prop).continuousAt.rpow_const
    (p:=(1:ℝ)/2-k) (.inl (z_pos hr hx).ne')).continuousWithinAt

theorem kernel_step (hr : Inside r) (k : ℕ) :
    Dual k (kernel r k) (kernel r (k+1)) (1-r.val^2) := by
  refine ⟨kernel_reg hr _,fun x hx => ?_⟩
  have hp := z_pos hr hx
  have hd : HasDerivAt (z r) (r.val^2) x := by
    convert! ((((hasDerivAt_id' x).const_sub 1).const_mul (r.val^2)).const_sub 1) using 1
    ring
  refine ⟨_,hd.rpow_const (p:=(1:ℝ)/2-k) (.inl hp.ne'),?_⟩
  rw [kernel,kernel,Nat.cast_add_one,show (1:ℝ)/2-(k+1) = 1/2-k-1 by ring,
    Real.rpow_sub_one hp.ne']
  field_simp
  unfold z a
  ring

theorem integrate_steps (hr : Inside r) (k n : ℕ) :
    moment k (poly k n) (kernel r k) =
      (1-r.val^2)^n * moment (k+n) (fun _ => 1) (kernel r (k+n)) := by
  induction n generalizing k with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly,(kernel_step hr k).integral (poly_reg _ _),ih,
      show k+1+n = k+(n+1) by omega,pow_succ']
    ring

theorem kernel_zero (hr : Inside r) :
    atCoord r w = atom (kernel r 0) (kernel_reg hr 0) := by
  ext t
  rw [atom_apply,atCoord_apply,kernel,Nat.cast_zero,sub_zero,← Real.sqrt_eq_rpow,z_w,
    Real.sqrt_sq (w_nonneg _)]

def integral (j : ℕ) (r : Coord) := total one_pos (P j * atCoord r w)

theorem integral_formula (hr : Inside r) (j : ℕ) :
    integral j r = (1-r.val^2)^j * moment j (fun _ => 1) (kernel r j) := by
  rw [integral,kernel_zero hr,moment_total,integrate_steps hr,Nat.zero_add]

theorem kernel_eq (r : Coord) (j : ℕ) (t : Time) (ht : 0 < w (r,t)) :
    kernel r j (s t) = w (r,t) / (w (r,t)^2)^j := by
  rw [kernel,z_w,Real.rpow_sub (sq_pos_of_pos ht),← Real.sqrt_eq_rpow,Real.sqrt_sq ht.le,
    Real.rpow_natCast]

end AbelChebyshev.Seed
end

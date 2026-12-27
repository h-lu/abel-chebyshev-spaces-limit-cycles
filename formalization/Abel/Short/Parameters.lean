module

public import Abel.Short.Cut

/-!
# Parameters of the short equation

A parameter z consists of the reciprocal amplitude scale s, the old
coordinates q, the pulse strength e, and the ratio a = ρ/s. The extra
parameter μ represents the power s^(2m−2) and is varied independently.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Short
open Arc Intercept Inward Global Pulse

abbrev Index (E : Type) := ℝ × E × ℝ × ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → Coeff} {K : Set ℂ} {m n : ℕ} {s a e μ : ℝ}

def scale (z : Index E) := z.1*z.2.2.2
def powerAt (m : ℕ) (z : Index E) := z.1^(2*m-2)
def pulse (m : ℕ) (z : Index E) := z.2.2.2^(2*m-1) * z.2.2.1
def repair (m n : ℕ) (G : E → Coeff) (z : Index E) :=
  z.1^(2*n+1-(2*m-2)) * z.2.2.2^(2*n+2) * mismatch n (G z.2.1)

def basic (G : E → Coeff) (z : Index E) : Arc 1 :=
  substPath (upper ∘ G) (z.2.1,scalar 1 (scale z ^ 2) * Intercept.arg)

def damping (m n : ℕ) (G : E → Coeff) (z : Index E) (μ : ℝ) : Arc 1 :=
  (z.1*z.2.2.2^2) • basic G z + μ •
    (pulse m z • shape n true (scale z) + repair m n G z • shape n false (scale z))

def timeDamping (m n : ℕ) (G : E → Coeff) (v : Index E × ℝ) (t : ℝ) :=
  (v.1.1*v.1.2.2.2^2) * upper (G v.1.2.1) ((scale v.1)^2*t) + v.2 *
    (pulse m v.1 * layer n true (scale v.1) 0 t +
      repair m n G v.1 * layer n false (scale v.1) 0 t)

theorem basic_apply (G : E → Coeff) (z : Index E) (w : Time) :
    basic G z w = upper (G z.2.1) (scale z ^ 2 * w.val) := by
  unfold basic
  rw [substPath_eq _ (by unfold Function.comp upper; fun_prop)]
  simp [Intercept.arg]

theorem damping_fits (m n : ℕ) (G : E → Coeff) (v : Index E × ℝ) :
    Fits (timeDamping m n G v) (damping m n G v.1 v.2) := by
  intro w
  simp [damping,shape_apply,basic_apply,timeDamping,mul_add]

theorem basic_reg (hg : Plot K G 0) (e a : ℝ) :
    ContDiffAt ℝ ω (basic G) (0,0,e,a) := by
  let f := fun z : Index E => (z.2.1,scalar 1 (scale z ^ 2) * Intercept.arg)
  have he : f (0,0,e,a) = 0 := by simp [f,scale]
  apply ContDiffAt.comp (f:=f) (g:=substPath (upper ∘ G))
  · rw [he]; exact (substPath_reg hg.upper_reg.analyticAt).contDiffAt
  unfold f scale; fun_prop

theorem repair_reg (hg : Plot K G 0) (m n : ℕ) (e a : ℝ) :
    ContDiffAt ℝ ω (repair m n G) (0,0,e,a) :=
  ContDiffAt.mul (by fun_prop) ((mismatch_reg hg n).comp
    (f:=fun z : Index E => z.2.1) (0,0,e,a) (by fun_prop))

theorem damping_reg (hg : Plot K G 0) (m n : ℕ) (e a : ℝ) :
    ContDiffAt ℝ ω (Function.uncurry (damping m n G)) ((0,0,e,a),0) := by
  have h₁ := basic_reg hg e a
  have h₂ := repair_reg hg m n e a
  have h₃ := shape_reg n true
  have h₄ := shape_reg n false
  unfold Function.uncurry damping pulse scale
  fun_prop

theorem timeDamping_reg (hg : Plot K G 0) (m n : ℕ) (e a : ℝ) :
    ContDiffAt ℝ ω (Function.uncurry (timeDamping m n G)) (((0,0,e,a),0),0) := by
  let V := (Index E × ℝ) × ℝ
  let p : V := (((0,0,e,a),0),0)
  have hh : ContDiffAt ℝ ω (fun z : V => upper (G z.1.1.2.1) ((scale z.1.1)^2*z.2)) p := by
    apply ContDiffAt.comp (g:=Function.uncurry (upper ∘ G))
      (f:=fun z : V => (z.1.1.2.1,(scale z.1.1)^2*z.2))
    · simp only [p,mul_zero]; exact hg.upper_reg
    unfold scale; fun_prop
  have ht (i : Bool) : ContDiffAt ℝ ω (fun z : V => layer n i (scale z.1.1) 0 z.2) p :=
    (layer_reg n i _).comp (f:=fun z : V => (scale z.1.1,z.2)) p (by unfold scale; fun_prop)
  exact (ContDiffAt.mul (by fun_prop) hh).add (ContDiffAt.mul (by fun_prop)
    ((ContDiffAt.mul (by unfold pulse; fun_prop) (ht true)).add
      (((repair_reg hg m n e a).comp (f:=fun z : V => z.1.1) p (by fun_prop)).mul (ht false))))

theorem damping_base (hn : m ≤ n) (G : E → Coeff) (e a μ : ℝ) :
    damping m n G (0,0,e,a) μ = μ • ((a^(2*m-1)*e) • shape n true 0) := by
  simp [damping,pulse,repair,scale,zero_pow (by omega : 2*n+1-(2*m-2) ≠ 0)]

end AbelChebyshev.Short
end

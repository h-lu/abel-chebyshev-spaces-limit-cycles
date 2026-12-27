module

public import Abel.Finite.Stability
public import Abel.Geometry
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Polynomial generator on the original time interval

The offset of the affine zero is incorporated in the cubic expansion
before testing the Wronskian. This gives an exact check for a simple
crossing without having to take cube roots in the parameter.
-/

@[expose] public noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Polynomial
namespace AbelChebyshev.Finite
open Arc

abbrev Settings (n : ℕ) := ℝ × Variation n

namespace Scale
variable {T : ℝ} (C : Scale T) {n : ℕ}

def sPoly : ℝ[X] := Polynomial.C (C.δ/2) * X * (Polynomial.C T - X)
def generatorPoly (c : ℝ) (z : Param n) : ℝ[X] :=
  let U := X - Polynomial.C (T/2)
  U^3 + U + Polynomial.C c * (density z).comp C.sPoly

def even (z : Param n) (t : ℝ) := (density z).eval (C.s t)
def gen (c : ℝ) (z : Param n) (t : ℝ) := u T t ^ 3 + u T t + c * C.even z t

theorem gen_eval (c : ℝ) (z : Param n) :
    evalTime (C.generatorPoly c z) = C.gen c z := by
  funext t
  have he : C.sPoly.eval t = C.s t := by simp [sPoly,s]; ring
  simp [generatorPoly,gen,evalTime,u,eval_comp,he,even]

theorem generator_degree (c : ℝ) (z : Param n) :
    (C.generatorPoly c z).natDegree ≤ max 3 (2*n) := by
  have hs : C.sPoly.natDegree ≤ 2 := by
    apply natDegree_mul_le.trans
    have h1 : (Polynomial.C (C.δ/2) * X).natDegree ≤ 1 :=
      (natDegree_C_mul_le ..).trans (by simp)
    have h2 : (Polynomial.C T - X).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
    omega
  have hU := natDegree_X_sub_C (T/2)
  unfold generatorPoly
  refine natDegree_add_le_of_degree_le
    ((show ((X - Polynomial.C (T/2))^3 + (X - Polynomial.C (T/2))).natDegree ≤ 3 from
      natDegree_add_le_of_degree_le (by rw [natDegree_pow,hU])
        (by rw [hU]; decide)).trans (le_max_left _ _)) ?_
  refine (natDegree_C_mul_le ..).trans (natDegree_comp_le.trans ?_)
  apply le_trans _ (le_max_right _ _)
  rw [mul_comm 2]
  exact Nat.mul_le_mul (density_degree z) hs

theorem even_eq (z : Param n) (t : ℝ) :
    C.even z t = C.s t ^ n + ∑ i : Fin n, z.2 i * C.s t ^ i.val := by
  simp [even,density,lower,eval_finsetSum,eval_smul]

@[fun_prop] theorem even_regular : ContDiff ℝ ω
    (Function.uncurry (C.even : Param n → ℝ → ℝ)) := by
  unfold Function.uncurry
  simp only [even_eq, s]
  fun_prop

@[fun_prop] theorem gen_smooth (c : ℝ) (z : Param n) : ContDiff ℝ ∞ (C.gen c z) := by
  rw [← C.gen_eval]
  exact evalTime_smooth _

def shift (y : Variation n) := y.1*y.2.1/C.δ
def disp (p : Settings n) := p.1*C.shift p.2
def F (p : Settings n) := C.gen p.1 p.2.2
def L (p : Settings n) := line T (C.disp p)
def Q (p : Settings n) (t : ℝ) := C.even p.2.2 t -
  C.shift p.2 * ((u T t)^2 + (u T t)*C.L p t + (C.L p t)^2 + 1)

theorem L_deriv (p : Settings n) (t : ℝ) : HasDerivAt (C.L p) 1 t := line_deriv _ _ _

@[fun_prop] theorem L_regular : ContDiff ℝ ω (Function.uncurry (C.L : Settings n → ℝ → ℝ)) := by
  unfold Function.uncurry L line u disp shift
  fun_prop

@[fun_prop] theorem F_regular : ContDiff ℝ ω (Function.uncurry (C.F : Settings n → ℝ → ℝ)) := by
  have he : ContDiff ℝ ω (fun v : Settings n × ℝ => C.even v.1.2.2 v.2) :=
    C.even_regular.comp (f := fun v : Settings n × ℝ => (v.1.2.2,v.2)) (by fun_prop)
  unfold Function.uncurry F gen u
  fun_prop

@[fun_prop] theorem Q_regular : ContDiff ℝ ω (Function.uncurry (C.Q : Settings n → ℝ → ℝ)) := by
  have he : ContDiff ℝ ω (fun v : Settings n × ℝ => C.even v.1.2.2 v.2) :=
    C.even_regular.comp (f := fun v : Settings n × ℝ => (v.1.2.2,v.2)) (by fun_prop)
  have hl : ContDiff ℝ ω (fun v : Settings n × ℝ => C.L v.1 v.2) := C.L_regular
  unfold Function.uncurry Q u shift
  fun_prop

theorem Q_smooth (p : Settings n) : ContDiff ℝ ∞ (C.Q p) :=
  (C.Q_regular.comp (f := fun t => (p,t)) (by fun_prop)).of_le (by simp)

theorem F_expansion (p : Settings n) (t : ℝ) :
    C.F p t = C.L p t ^ 3 + C.L p t + p.1*C.Q p t := by
  unfold F gen Q L line disp
  ring

theorem F_deriv (p : Settings n) (t : ℝ) :
    deriv (C.F p) t = 3 * C.L p t ^ 2 + 1 + p.1 * deriv (C.Q p) t := by
  have d := C.L_deriv p t
  have e := (((d.fun_pow 3).fun_add d).fun_add
    (((C.Q_smooth p).differentiable (by simp) t).hasDerivAt.const_mul p.1)).deriv
  rw [funext (C.F_expansion p)]
  simpa using! e

theorem F_deriv₂ (p : Settings n) (t : ℝ) :
    iteratedDeriv 2 (C.F p) t = 6 * C.L p t + p.1 * iteratedDeriv 2 (C.Q p) t := by
  have d := (C.L_deriv p t).fun_pow 2
  have h := (contDiff_infty_iff_deriv.mp (C.Q_smooth p)).2.differentiable (by simp) t
  have e := ((((d.const_mul 3).add_const 1).fun_add (h.hasDerivAt.const_mul p.1))).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one,funext (C.F_deriv p),e]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  norm_num
  ring

def init (z : Param n) : Settings n := (0,0,z)

@[simp] theorem L_init (z : Param n) (t : ℝ) : C.L (init z) t = u T t := by
  simp [L,line,disp,init]

@[simp] theorem F_init (z : Param n) (t : ℝ) : C.F (init z) t = u T t^3 + u T t := by
  simp [F,gen,init]

@[simp] theorem F'_init (z : Param n) (t : ℝ) :
    deriv (C.F (init z)) t = 3 * (u T t)^2 + 1 := by
  rw [F_deriv,L_init]
  simp [init]

@[simp] theorem F''_init (z : Param n) (t : ℝ) :
    iteratedDeriv 2 (C.F (init z)) t = 6 * u T t := by
  rw [F_deriv₂,L_init]
  simp [init]

@[simp] theorem F'''_init (z : Param n) (t : ℝ) :
    iteratedDeriv 3 (C.F (init z)) t = 6 := by
  rw [iteratedDeriv_succ,funext (C.F''_init z)]
  simpa only [u,mul_one] using! ((((hasDerivAt_id' t).sub_const (T/2)).const_mul 6).deriv)

end Scale
end AbelChebyshev.Finite
end

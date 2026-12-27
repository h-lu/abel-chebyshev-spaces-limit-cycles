module

public import Abel.Initial.Patch
public import Abel.Initial.Moment
public import Abel.Enlarge

/-!
# Polynomial perturbations supported strictly in the quadratic patch
-/

@[expose] public noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Polynomial
set_option autoImplicit false
namespace AbelChebyshev.Initial
open Arc Smooth AbelChebyshev.Infinite

abbrev Params (n : ℕ) := Fin n → ℝ

def poly (n : ℕ) : Params n →ₗ[ℝ] ℝ[X] :=
  (Finite.lower n).comp (LinearMap.inr ℝ ℝ (Params n))

theorem poly_zero {n : ℕ} {v : Params n} (he : poly n v = 0) : v = 0 := by
  funext i
  have h := Finite.lower_coeff (0,v) i
  change (poly n v).coeff i.val = _ at h
  rw [he,coeff_zero] at h
  exact h.symm

namespace Patch
variable (D : Patch)

def c := b*(D.r-D.l)
theorem cp : 0 < D.c := mul_pos b_pos (sub_pos.mpr D.lr)

def bump : ContDiffBump ((D.r+D.l)/2) :=
  ⟨(D.r-D.l)/4,(D.r-D.l)/2,by linarith [D.lr],by linarith [D.lr]⟩

theorem bump_zero {t : ℝ} (ht : t ≤ D.l ∨ D.r ≤ t) : D.bump t = 0 := by
  apply D.bump.zero_of_le_dist
  rw [Real.dist_eq]
  change (D.r-D.l)/2 ≤ _
  rcases ht with ht|ht
  · exact (show (D.r-D.l)/2 ≤ -(t-(D.r+D.l)/2) by linarith).trans (neg_le_abs _)
  · exact (show (D.r-D.l)/2 ≤ t-(D.r+D.l)/2 by linarith).trans (le_abs_self _)

theorem bump_pos {t : ℝ} (ht : t ∈ Ioo D.l D.r) : 0 < D.bump t := by
  apply D.bump.pos_of_mem_ball
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  dsimp [bump]
  constructor <;> linarith [ht.1,ht.2]

def weight : Arc 1 := ⟨fun t => (D.r-D.l) * D.bump (D.l+(D.r-D.l)*t),by
  exact continuous_const.mul (D.bump.continuous.comp (by fun_prop))⟩

theorem weight_nonneg (t) : 0 ≤ D.weight t := mul_nonneg (sub_pos.mpr D.lr).le D.bump.nonneg

theorem weight_pos (t : Icc (0:ℝ) 1) (ht : t.val ∈ Ioo 0 1) : 0 < D.weight t := by
  have hh := sub_pos.mpr D.lr
  exact mul_pos hh (D.bump_pos ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩)

def dir (n : ℕ) : Params n →ₗ[ℝ] Profile where
  toFun v := ⟨fun t => -D.bump t * (poly n v).eval (b*(t-D.l)),
    D.bump.continuous.neg.mul ((poly n v).continuous.comp (by fun_prop))⟩
  map_add' := by intro u v; ext; simp [mul_add]
  map_smul' := by intro s u; ext; simp; ring

variable {n : ℕ}

theorem dir_apply (v : Params n) (t) :
    D.dir n v t = -D.bump t * (poly n v).eval (b*(t-D.l)) := rfl

theorem dir_support (v : Params n) {t : ℝ} (ht : t ≤ D.l ∨ D.r ≤ t) :
    D.dir n v t = 0 := by rw [dir_apply,D.bump_zero ht,neg_zero,zero_mul]

theorem dir_compact (v : Params n) : Compact (D.dir n v) := by
  constructor
  · exact D.bump.contDiff.neg.mul ((evalTime_smooth (poly n v)).comp
      (f:=fun t => b*(t-D.l)) (by fun_prop))
  · intro t ht
    exact D.dir_support v (ht.imp (fun h => h.trans D.hl.le) (fun h => D.hr.le.trans h))

theorem dir_varies (v : Params n) : Varies (D.dir n) v := by
  refine ⟨D.dir_compact v,(slice.comp (D.dir n)).toContinuousLinearMap.contDiff.contDiffAt,?_⟩
  intro j
  let f : Params n →ₗ[ℝ] Arc 1 := {
    toFun := fun v => timeJet j (D.dir n v)
    map_add' := by
      intros; rw [map_add,timeJet_add (D.dir_compact _).smooth (D.dir_compact _).smooth]
    map_smul' := by
      intro s u; rw [map_smul,timeJet_smul (D.dir_compact _).smooth]; rfl }
  exact f.continuous_of_finiteDimensional.continuousAt

def push (v : Params n) := D.weight * Quadratic.liftPoly (scalar 1 (-D.c)) (poly n v)

theorem middle_A (v : Params n) (t : ℝ) :
    block D.l D.r (A (D.g + t • D.dir n v)) = t • D.push v := by
  ext s
  have hh := sub_pos.mpr D.lr
  have he := D.flat (D.l+(D.r-D.l)*s) ⟨by nlinarith [s.property.1],by nlinarith [s.property.2]⟩
  rw [A_apply,neg_eq_zero] at he
  rw [block_apply,A_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
    dir_apply,← add_assoc,he,zero_add,ContinuousMap.smul_apply,smul_eq_mul,push,
    ContinuousMap.mul_apply,Quadratic.lift_apply,Quadratic.σ_const]
  rw [show b*(D.l+(D.r-D.l)*s.val-D.l) = D.c*s.val by unfold c; ring]
  dsimp [weight]
  ring

theorem flat_A : block D.l D.r (A D.g) = 0 := by
  simpa using D.middle_A (n:=0) 0 0

theorem middle_B : block D.l D.r B = scalar 1 (-D.c) := by
  ext
  simp [c]; ring

end Patch
end AbelChebyshev.Initial
end

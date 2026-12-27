module

public import Abel.Global.Expansion

/-!
# Two rescalings of the old endpoint family

For bounded ξ use h = ρ ξ. For the complementary range use ρ = h η.
The same weighted coordinates describe both ranges.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global
open Inward Intercept Smooth

variable {m : ℕ} {Y : Type}

def weight (ρ : ℝ) (v : Vec m) : Vec m := fun i => ρ^(2*m-2*i.val) * v i
def rescale (ρ : ℝ) (q : Args Y m) : Args Y m := (q.1,weight ρ q.2)
def form (c : ℝ) (v : Vec m) (x : ℝ) :=
  x^(2*m) * c + ∑ i : Fin m, v i * x^(2*i.val)

theorem exponent_pos (i : Fin m) : 0 < 2*m-2*i.val := by omega

@[simp] theorem weight_zero (v : Vec m) : weight 0 v = 0 := by
  ext i; simp [weight,zero_pow (exponent_pos i).ne']

@[simp] theorem rescale_zero (q : Args Y m) : rescale 0 q = (q.1,0) := by
  simp [rescale]

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem rescale_reg : ContDiff ℝ ω (Function.uncurry (rescale (Y:=Y) (m:=m))) := by
  refine contDiff_snd.fst.prodMk (contDiff_pi.mpr fun i => ?_)
  change ContDiff ℝ ω (fun z : ℝ × Args Y m => z.1^(2*m-2*i.val) * z.2.2 i)
  fun_prop

theorem rescale_near (v : Vec m) :
    Tendsto (Function.uncurry rescale) (𝓝 (0,(0:Y),v)) (𝓝 0) := by
  simpa [Function.uncurry] using! (rescale_reg (Y:=Y) (m:=m)).continuous.tendsto (0,0,v)

namespace Expansion

variable {b : Args Y m → Line} (A : Expansion b)

def scaled (s : ℝ) (q : Args Y m) (a x : ℝ) :=
  x^(2*m) * A.top q.1 (s*x) +
    ∑ i : Fin m, a^(2*m-2*i.val) * q.2 i * x^(2*i.val) *
      A.col i (rescale (s*a) q) (s*x)

theorem scaled_reg (v : Vec m) (a x : ℝ) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × Args Y m) × ℝ × ℝ =>
      A.scaled z.1.1 z.1.2 z.2.1 z.2.2) ((0,0,v),a,x) := by
  let P := (ℝ × Args Y m) × ℝ × ℝ
  let p : P := ((0,0,v),a,x)
  have ht : ContDiffAt ℝ ∞ (fun z : P => A.top z.1.2.1 (z.1.1*z.2.2)) p := by
    apply ContDiffAt.comp (g:=Function.uncurry A.top) (f:=fun z : P => (z.1.2.1,z.1.1*z.2.2))
    · simp only [p,zero_mul]; exact A.top_reg
    · fun_prop
  have hu : ContDiffAt ℝ ∞ (fun z : P => rescale (z.1.1*z.2.1) z.1.2) p :=
    (rescale_reg.contDiffAt.of_le (by simp)).comp
      (f:=fun z : P => (z.1.1*z.2.1,z.1.2)) p (by fun_prop)
  refine ContDiffAt.add (ContDiffAt.mul (by fun_prop) ht) (ContDiffAt.sum fun i _ => ?_)
  refine ContDiffAt.mul (by fun_prop) ?_
  apply ContDiffAt.comp (g:=Function.uncurry (A.col i))
    (f:=fun z : P => (rescale (z.1.1*z.2.1) z.1.2,z.1.1*z.2.2))
  · simp only [zero_mul,rescale_zero]; exact A.col_reg i
  · exact hu.prodMk (by fun_prop)

theorem scaled_eq (v : Vec m) (a x : ℝ) :
    ∀ᶠ z : (ℝ × Args Y m) × ℝ × ℝ in 𝓝 ((0,0,v),a,x), 0 < z.1.1*z.2.2 →
      Inward.D (b (rescale (z.1.1*z.2.1) z.1.2)) (z.1.1*z.2.2) =
        z.1.1^(2*m) * A.scaled z.1.1 z.1.2 z.2.1 z.2.2 := by
  let g := fun z : (ℝ × Args Y m) × ℝ × ℝ =>
    (rescale (z.1.1*z.2.1) z.1.2,z.1.1*z.2.2)
  have hc : Continuous g :=
    (rescale_reg.continuous.comp (f:=fun z : (ℝ × Args Y m) × ℝ × ℝ =>
      (z.1.1*z.2.1,z.1.2)) (by fun_prop)).prodMk (by fun_prop)
  have hg : g ((0,0,v),a,x) = (0,0) := by simp [g]
  have ht := hc.tendsto ((0,0,v),a,x)
  rw [hg] at ht
  filter_upwards [ht.eventually A.eq] with z hz hp
  dsimp only [g] at hz
  rw [hz hp,scaled,mul_add,Finset.mul_sum,mul_pow,mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hh := show 2*m-2*i.val+2*i.val=2*m by omega
  simp only [rescale,weight,mul_pow]
  rw [show z.1.1^(2*m) = z.1.1^(2*m-2*i.val)*z.1.1^(2*i.val) by rw [← pow_add,hh]]
  ring

def near (z : ℝ × Args Y m) (x : ℝ) := A.scaled z.1 z.2 1 x
def far (z : ℝ × Args Y m) (a : ℝ) := A.scaled z.1 z.2 a 1

@[simp] theorem near_zero (v : Vec m) (x : ℝ) :
    A.near (0,0,v) x = form (row m (b 0)) v x := by
  have hd : ∀ i, A.col i (0,0) 0 = 1 := A.diag
  simp [near,scaled,A.lead,hd,form]

@[simp] theorem far_zero (v : Vec m) : A.far (0,0,v) 0 = row m (b 0) := by
  simp only [far,scaled,zero_mul,one_pow,one_mul,A.lead]
  rw [add_eq_left]
  exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (exponent_pos i).ne']; ring

theorem near_reg (v : Vec m) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry A.near) ((0,0,v),x) :=
  (A.scaled_reg v 1 x).comp (f:=fun z : (ℝ × Args Y m) × ℝ => (z.1,1,z.2))
    ((0,0,v),x) (by fun_prop)

theorem far_reg (v : Vec m) :
    ContDiffAt ℝ ∞ (Function.uncurry A.far) ((0,0,v),0) :=
  (A.scaled_reg v 0 1).comp (f:=fun z : (ℝ × Args Y m) × ℝ => (z.1,z.2,1))
    ((0,0,v),0) (by fun_prop)

theorem near_eq (v : Vec m) (x : ℝ) :
    ∀ᶠ z : (ℝ × Args Y m) × ℝ in 𝓝 ((0,0,v),x), 0 < z.1.1*z.2 →
      Inward.D (b (rescale z.1.1 z.1.2)) (z.1.1*z.2) = z.1.1^(2*m) * A.near z.1 z.2 := by
  have ht := (show Continuous (fun z : (ℝ × Args Y m) × ℝ => (z.1,(1:ℝ),z.2))
    by fun_prop).tendsto ((0,0,v),x)
  simpa only [mul_one,near] using! ht.eventually (A.scaled_eq v 1 x)

theorem far_eq (v : Vec m) :
    ∀ᶠ z : (ℝ × Args Y m) × ℝ in 𝓝 ((0,0,v),0), 0 < z.1.1 →
      Inward.D (b (rescale (z.1.1*z.2) z.1.2)) z.1.1 = z.1.1^(2*m) * A.far z.1 z.2 := by
  have ht := (show Continuous (fun z : (ℝ × Args Y m) × ℝ => (z.1,z.2,(1:ℝ)))
    by fun_prop).tendsto ((0,0,v),0)
  simpa only [mul_one,far] using! ht.eventually (A.scaled_eq v 0 1)
end Expansion
end AbelChebyshev.Global
end

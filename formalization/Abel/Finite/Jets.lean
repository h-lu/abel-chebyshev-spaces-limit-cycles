module

public import Abel.Finite.Orders
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Finite jets of a parametrized analytic function

The order at a node is prescribed by the vanishing of the entries indexed
from 0 through w−1. In particular a site of weight zero contributes no
constraint. Joint analyticity is used in both the coefficient adjustment
and the compact zero exclusion.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace AbelChebyshev

section Partial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ → ℝ} {p : E} {r : ℝ}

theorem joint_deriv (hf : ContDiffAt ℝ ω (Function.uncurry F) (p,r)) :
    ContDiffAt ℝ ω (fun z : E × ℝ => deriv (F z.1) z.2) (p,r) := by
  have hc : ContDiffAt ℝ ω
      (Function.uncurry (fun z : E × ℝ => F z.1)) ((p,r),r) := by
    exact hf.comp (f := fun z : (E × ℝ) × ℝ => (z.1.1,z.2)) ((p,r),r) (by fun_prop)
  have hd := hc.fderiv (g := Prod.snd) (m := ω) contDiffAt_snd (by simp)
  exact hd.clm_apply (contDiffAt_const (c := (1:ℝ)))

theorem joint_iteratedDeriv (hf : ContDiffAt ℝ ω (Function.uncurry F) (p,r)) (n : ℕ) :
    ContDiffAt ℝ ω (fun z : E × ℝ => iteratedDeriv n (F z.1) z.2) (p,r) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]; exact hf
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact joint_deriv (F := fun u => iteratedDeriv n (F u)) ih

theorem regular_slice (hf : ContDiffAt ℝ ω (Function.uncurry F) (p,r)) :
    AnalyticAt ℝ (F p) r :=
  (hf.comp (f := fun s => (p,s)) r (by fun_prop)).analyticAt

theorem iteratedDeriv_parameter (hf : ContDiffAt ℝ ω (Function.uncurry F) (p,r)) (n : ℕ) :
    ContDiffAt ℝ ω (fun q => iteratedDeriv n (F q) r) p :=
  (joint_iteratedDeriv hf n).comp (f := fun q => (q,r)) _ (by fun_prop)

end Partial

namespace Finite
variable {ι : Type} (x : ι → ℝ) (w : ι → ℕ)

abbrev Slots := Σ i, Fin (w i)

def jet (f : ℝ → ℝ) : Slots w → ℝ := fun j => iteratedDeriv j.2.val f (x j.1)

theorem jet_zero_iff (f : ℝ → ℝ) :
    jet x w f = 0 ↔ ∀ i, ∀ j < w i, iteratedDeriv j f (x i) = 0 := by
  constructor
  · intro h i j hj
    exact congrFun h ⟨i,⟨j,hj⟩⟩
  · intro h
    funext i
    exact h i.1 _ i.2.isLt

theorem jet_zero_order {f : ℝ → ℝ} (h : ∀ i, AnalyticAt ℝ f (x i)) :
    jet x w f = 0 ↔ ∀ i, (w i : ℕ∞) ≤ analyticOrderAt f (x i) := by
  rw [jet_zero_iff]
  exact forall_congr' fun i => (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (h i)).symm

theorem jet_add {f g : ℝ → ℝ} (hf : ∀ i, AnalyticAt ℝ f (x i))
    (hg : ∀ i, AnalyticAt ℝ g (x i)) :
    jet x w (f+g) = jet x w f + jet x w g := by
  funext j
  exact iteratedDeriv_add (hf j.1).contDiffAt (hg j.1).contDiffAt

theorem jet_smul (a : ℝ) (f : ℝ → ℝ) : jet x w (a • f) = a • jet x w f := by
  funext j
  exact iteratedDeriv_const_mul_field a f

theorem jet_congr {f g : ℝ → ℝ} (he : ∀ i, f =ᶠ[𝓝 (x i)] g) :
    jet x w f = jet x w g :=
  funext fun j => (he j.1).iteratedDeriv_eq _

theorem jet_regular [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ → ℝ} {p : E}
    (h : ∀ i, ContDiffAt ℝ ω (Function.uncurry F) (p,x i)) :
    ContDiffAt ℝ ω (fun q => jet x w (F q)) p :=
  contDiffAt_pi.mpr fun j => iteratedDeriv_parameter (h j.1) j.2.val

end Finite
end AbelChebyshev
end

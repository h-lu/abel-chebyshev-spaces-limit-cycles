module

public import Abel.Volterra
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local sections for systems of observations

Allow an external Banach parameter, and carry the new target as a
parameter as well. This retains local freedom after solving one system.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Smooth

variable {P E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable [CompleteSpace P] [CompleteSpace E] [CompleteSpace F]

theorem implicit_local {f : P × E → F} {p : P} {x : E}
    (h : ContDiffAt ℝ 1 f (p,x))
    (hi : Function.Bijective (fderiv ℝ (fun y => f (p,y)) x)) :
    ∃ ψ : P → E, ContDiffAt ℝ 1 ψ p ∧ ψ p = x ∧
      ∀ᶠ q in 𝓝 p, f (q, ψ q) = f (p,x) := by
  have hinv : (fderiv ℝ f (p,x) ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible := by
    have eq := ((h.differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right p x)).fderiv
    rw [← eq]
    exact ⟨ContinuousLinearEquiv.ofBijective _
      (LinearMap.ker_eq_bot.mpr hi.1) (LinearMap.range_eq_top.mpr hi.2), rfl⟩
  have hp : (1 : ℕ∞ω) ≠ 0 := by simp
  exact ⟨h.implicitFunction hp hinv, h.contDiffAt_implicitFunction hp hinv,
    h.implicitFunction_apply_self hp hinv, h.eventually_apply_implicitFunction hp hinv⟩

/-- The image is given a free increment from its initial value. -/
theorem solve {H : P → E → F} {p : P} {x : E}
    (hc : ContDiffAt ℝ 1 (Function.uncurry H) (p,x))
    (hi : Function.Bijective (fderiv ℝ (H p) x)) :
    ∃ R : P × F → E, ContDiffAt ℝ 1 R (p,0) ∧ R (p,0) = x ∧
      ∀ᶠ v in 𝓝 (p,0), H v.1 (R v) = H p x + v.2 := by
  let f := fun w : (P × F) × E => H w.1.1 w.2 - w.1.2
  have h : ContDiffAt ℝ 1 f ((p,0),x) :=
    (hc.comp (f:=fun w : (P × F) × E => (w.1.1,w.2)) ((p,0),x)
      (by fun_prop)).sub (by fun_prop)
  have he : (fun y => f ((p,0),y)) = H p := by ext; simp [f]
  obtain ⟨R,hr,h₀,hq⟩ := implicit_local h (by rw [he]; exact hi)
  refine ⟨R,hr,h₀,?_⟩
  filter_upwards [hq] with v hv
  exact sub_eq_iff_eq_add.mp (by simpa [f] using hv)

theorem local_section {f : E → F} {x : E} (h : ContDiffAt ℝ 1 f x)
    (hi : Function.Bijective (fderiv ℝ f x)) :
    ∃ R : F → E, ContDiffAt ℝ 1 R 0 ∧ R 0 = x ∧
      ∀ᶠ v in 𝓝 0, f (R v) = f x + v := by
  obtain ⟨R,hr,he,hq⟩ := solve (H:=fun _ : ℝ => f) (p:=0)
    (h.comp (f:=Prod.snd) ((0:ℝ),x) contDiffAt_snd) hi
  have hc : ContDiffAt ℝ 1 (fun v : F => ((0:ℝ),v)) 0 := by fun_prop
  exact ⟨_,hr.comp (f:=fun v => ((0:ℝ),v)) 0 hc,he,hc.continuousAt.eventually hq⟩

end

theorem triangular {f : E × F → E × F} {x : E} {y : F} {c : E}
    (h : ContDiffAt ℝ 1 f (x,y))
    (h₁ : ∀ᶠ v in 𝓝 (x,y), (f v).1 = c + v.1)
    (h₂ : Function.Bijective (fderiv ℝ (fun q => (f (x,q)).2) y)) :
    Function.Bijective (fderiv ℝ f (x,y)) := by
  let D := fderiv ℝ f (x,y)
  have hd : HasFDerivAt f D (x,y) := (h.differentiableAt (by simp)).hasFDerivAt
  have hfst : ∀ v, (D v).1 = v.1 := by
    have e : (ContinuousLinearMap.fst ℝ E F).comp D = ContinuousLinearMap.fst ℝ E F := by
      exact (hasFDerivAt_fst.comp (x,y) hd).unique
        ((hasFDerivAt_fst.const_add c).congr_of_eventuallyEq h₁)
    exact fun v => DFunLike.congr_fun e v
  have eq : fderiv ℝ (fun q => (f (x,q)).2) y =
      ((ContinuousLinearMap.snd ℝ E F).comp D).comp (ContinuousLinearMap.inr ℝ E F) :=
    ((hasFDerivAt_snd.comp (x,y) hd).comp y (hasFDerivAt_prodMk_right x y)).fderiv
  rw [eq] at h₂
  change Function.Bijective D
  change Function.Bijective (fun q => (D (0,q)).2) at h₂
  constructor
  · rintro ⟨a,b⟩ ⟨u,v⟩ he
    have e : a = u := (hfst (a,b)).symm.trans ((congrArg Prod.fst he).trans (hfst _))
    subst u
    have h₃ : D (0,b) = D (0,v) := by
      rw [show (0,b) = (a,b) - (a,0) by simp,show (0,v) = (a,v) - (a,0) by simp,
        map_sub,map_sub,he]
    exact Prod.ext rfl (h₂.1 (congrArg Prod.snd h₃))
  · rintro ⟨a,b⟩
    obtain ⟨u,hu⟩ := h₂.2 (b - (D (a,0)).2)
    refine ⟨(a,u),Prod.ext (hfst (a,u)) ?_⟩
    dsimp only at hu
    rw [show (a,u) = (a,(0:F)) + (0,u) by simp,map_add,Prod.snd_add,hu]
    dsimp only; abel

end AbelChebyshev.Smooth
end

module

public import Abel.Global.Stage
public import Abel.Smooth.Implicit

/-!
# Stability of the finite systems

A regular zero persists under an external perturbation. The derivative
with respect to the unknowns remains invertible. In particular a
regular normalized system can be returned to the original jet units.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global

variable {P E F G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : P → E → F} {p : P} {x : E} {f : E → F} {g : E → G}

structure Root (f : E → F) (x : E) : Prop where
  zero : f x = 0
  reg : ContDiffAt ℝ 1 f x
  bij : Function.Bijective (fderiv ℝ f x)

theorem Root.post (h : Root f x) (L : F →L[ℝ] G) (hl : Function.Bijective L)
    (he : g =ᶠ[𝓝 x] L ∘ f) : Root g x := by
  refine ⟨(he.self_of_nhds.trans (by simp [h.zero])),
    (L.contDiff.contDiffAt.comp x h.reg).congr_of_eventuallyEq he,?_⟩
  rw [((L.hasFDerivAt.comp x (h.reg.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
    he).fderiv]
  exact hl.comp h.bij

theorem Root.congr (h : Root f x) {g : E → F} (he : g =ᶠ[𝓝 x] f) : Root g x :=
  ⟨he.self_of_nhds.trans h.zero,h.reg.congr_of_eventuallyEq he,
    by rw [he.fderiv_eq]; exact h.bij⟩

section
variable [CompleteSpace E] [CompleteSpace F]

theorem regular_near (hc : ContDiffAt ℝ 1 (Function.uncurry H) (p,x))
    (hi : Function.Bijective (fderiv ℝ (H p) x)) :
    ∀ᶠ z : P × E in 𝓝 (p,x), H z.1 z.2 = 0 → Root (H z.1) z.2 := by
  let D := fun z => (fderiv ℝ (Function.uncurry H) z).comp (ContinuousLinearMap.inr ℝ P E)
  have he (z : P × E) (h : ContDiffAt ℝ 1 (Function.uncurry H) z) :
      fderiv ℝ (H z.1) z.2 = D z := by
    obtain ⟨q,y⟩ := z
    have e := ((h.differentiableAt (by simp)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right q y)).fderiv
    exact e
  rw [he (p,x) hc] at hi
  have hv : (D (p,x)).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hi.1)
      (LinearMap.range_eq_top.mpr hi.2), rfl⟩
  have hd : ContinuousAt D (p,x) :=
    (hc.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  filter_upwards [hd.eventually hv.eventually_nhds,hc.eventually (by simp)]
    with z hz hc hz'
  exact ⟨hz',hc.comp (f:=fun t => (z.1,t)) z.2 (by fun_prop),by rw [he z hc]; exact hz.bijective⟩

theorem root_near [CompleteSpace P] (hc : ContDiffAt ℝ 1 (Function.uncurry H) (p,x))
    (hz : H p x = 0) (hi : Function.Bijective (fderiv ℝ (H p) x)) :
    ∃ R : P → E, Tendsto R (𝓝 p) (𝓝 x) ∧ ∀ᶠ v in 𝓝 p, Root (H v) (R v) := by
  obtain ⟨R,hr,he,hh⟩ := Smooth.implicit_local (f:=Function.uncurry H) hc hi
  have ht : Tendsto R (𝓝 p) (𝓝 x) := he ▸ hr.continuousAt.tendsto
  refine ⟨R,ht,?_⟩
  filter_upwards [(tendsto_id.prodMk_nhds ht).eventually (regular_near hc hi),hh] with v hv hh
  exact hv (hh.trans hz)

end

variable {k : ℕ}

def diagonal (d : Vec k) : Vec k →L[ℝ] Vec k :=
  ContinuousLinearMap.pi fun i => d i • ContinuousLinearMap.proj i

@[simp] theorem diagonal_apply (d v : Vec k) (i : Fin k) : diagonal d v i = d i * v i := rfl

theorem diagonal_bij {d : Vec k} (hd : ∀ i, d i ≠ 0) : Function.Bijective (diagonal d) := by
  constructor
  · intro a b h
    exact funext fun i => mul_left_cancel₀ (hd i) (congrFun h i)
  intro a
  exact ⟨fun i => a i/d i,funext fun i => mul_div_cancel₀ _ (hd i)⟩

theorem smooth_pin {A : E → ℝ → ℝ} {r : ℝ}
    (ha : ContDiffAt ℝ ∞ (Function.uncurry A) (x,r)) (k : ℕ) :
    ContDiffAt ℝ ∞ (fun v => pin k (A v) r) x :=
  contDiffAt_pi.mpr fun i => Smooth.partial_d ha i.val

theorem diagonal_pin {ρ c : ℝ} (hρ : ρ ≠ 0) {f g : ℝ → ℝ}
    (he : (fun x => f (ρ*x)) =ᶠ[𝓝 1] fun x => c*g x) (k : ℕ) :
    pin k f ρ = diagonal (fun i => c/ρ^i.val) (pin k g 1) := by
  ext i
  have hh := he.iteratedDeriv_eq i.val
  rw [Smooth.scale_deriv,mul_one,iteratedDeriv_const_mul_field] at hh
  rw [diagonal_apply,pin,pin,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hρ),mul_comm,hh]

theorem hit_scaled {ρ c : ℝ} (hρ : ρ ≠ 0) (hc : c ≠ 0) {f g : ℝ → ℝ}
    (he : (fun x => f (ρ*x)) =ᶠ[𝓝 1] fun x => c*g x) (hg : Hit k g 1) :
    Hit k f ρ := by
  have hh := he.iteratedDeriv_eq k
  rw [Smooth.scale_deriv,mul_one,iteratedDeriv_const_mul_field] at hh
  refine ⟨by rw [diagonal_pin hρ he,hg.1,map_zero],fun e => ?_⟩
  rw [e,mul_zero] at hh
  exact mul_ne_zero hc hg.2 hh.symm

end AbelChebyshev.Global
end

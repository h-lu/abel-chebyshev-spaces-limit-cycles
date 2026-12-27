module

public import Abel.Intercept.Lift

/-!
# Local uniqueness in the analytic implicit equation
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Intercept
open Arc

variable {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem solve_unique [CompleteSpace P] [CompleteSpace E] [CompleteSpace F]
    {f : P × E → F} {p : P} {x : E} (h : ContDiffAt ℝ ω f (p,x))
    (hi : Function.Bijective (fderiv ℝ (fun y => f (p,y)) x)) :
    ∃ ψ : P → E, AnalyticAt ℝ ψ p ∧ ψ p = x ∧
      (∀ᶠ q in 𝓝 p, f (q, ψ q) = f (p,x)) ∧
      ∀ᶠ w in 𝓝 (p,x), f w = f (p,x) → ψ w.1 = w.2 := by
  have hinv : (fderiv ℝ f (p,x) ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible := by
    have eq := ((h.differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right p x)).fderiv
    rw [← eq]
    exact ⟨ContinuousLinearEquiv.ofBijective _
      (LinearMap.ker_eq_bot.mpr hi.1) (LinearMap.range_eq_top.mpr hi.2), rfl⟩
  have hp : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨h.implicitFunction hp hinv, (h.contDiffAt_implicitFunction hp hinv).analyticAt,
    h.implicitFunction_apply_self hp hinv, h.eventually_apply_implicitFunction hp hinv,
    (h.eventually_apply_eq_iff_implicitFunction hp hinv).mono fun _ e => e.mp⟩

theorem solve_analytic [CompleteSpace P] [CompleteSpace E] [CompleteSpace F]
    {H : P → E → F} {p : P} {x : E}
    (hc : ContDiffAt ℝ ω (Function.uncurry H) (p,x))
    (hi : Function.Bijective (fderiv ℝ (H p) x)) :
    ∃ R : P × F → E, AnalyticAt ℝ R (p,0) ∧ R (p,0) = x ∧
      ∀ᶠ v in 𝓝 (p,0), H v.1 (R v) = H p x + v.2 := by
  let f := fun w : (P × F) × E => H w.1.1 w.2 - w.1.2
  have h : ContDiffAt ℝ ω f ((p,0),x) :=
    (hc.comp (f:=fun w : (P × F) × E => (w.1.1,w.2)) ((p,0),x)
      (by fun_prop)).sub (by fun_prop)
  have he : (fun y => f ((p,0),y)) = H p := by ext; simp [f]
  obtain ⟨R,hr,h₀,hq⟩ := implicitAnalytic h (by rw [he]; exact hi)
  refine ⟨R,hr,h₀,?_⟩
  filter_upwards [hq] with v hv
  exact sub_eq_iff_eq_add.mp (by simpa [f] using hv)

omit [NormedSpace ℝ P] in
theorem on_path {p : P} {R : P → ℝ → Prop}
    (he : ∀ᶠ v : P × ℝ in 𝓝 (p,0), R v.1 v.2) :
    ∀ᶠ u : P × Arc 1 in 𝓝 (p,0), ∀ t, R u.1 (u.2 t) := by
  obtain ⟨U,hU,W,hW,h⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hW
  filter_upwards [prod_mem_nhds hU (Metric.ball_mem_nhds (0:Arc 1) hδ)] with u hu
  intro t
  refine h (a:=(u.1,u.2 t)) ⟨hu.1,hsub ?_⟩
  have hh := hu.2
  rw [Metric.mem_ball,dist_zero_right] at hh ⊢
  exact (u.2.norm_coe_le_norm t).trans_lt hh

theorem substPath_near {g : E → ℝ → ℝ} {p : E}
    (h : AnalyticAt ℝ (Function.uncurry g) (p,0)) :
    ∀ᶠ v : E × Arc 1 in 𝓝 (p,0), ∀ t, substPath g v t = g v.1 (v.2 t) := by
  have he := on_path (R:=fun q y => AnalyticAt ℝ (Function.uncurry g) (q,y)) h.eventually_analyticAt
  filter_upwards [he] with v hv
  apply substPath_eq
  exact continuous_iff_continuousAt.mpr fun t =>
    (hv t).continuousAt.comp (f:=fun s => (v.1,v.2 s)) (by fun_prop)

end AbelChebyshev.Intercept
end

module

public import Abel.Intercept.Trace

/-!
# Equality of jets under analytic substitutions

For a Banach-valued curve, the induction step replaces the curve
by its pair with its velocity. This avoids a partition formula.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Intercept

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {n : ℕ} {u v : ℝ → E} {f g : ℝ → F}

omit [CompleteSpace F] in
theorem clm_iterated (L : E →L[ℝ] F) (h : AnalyticAt ℝ u 0) (j : ℕ) :
    iteratedDeriv j (L ∘ u) 0 = L (iteratedDeriv j u 0) := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    have he : deriv (L ∘ u) =ᶠ[𝓝 0] L ∘ deriv u := by
      filter_upwards [h.eventually_analyticAt] with x hx
      exact (L.hasFDerivAt.comp_hasDerivAt x hx.differentiableAt.hasDerivAt).deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ' (f:=u),he.iteratedDeriv_eq,ih h.deriv]

structure Same (n : ℕ) (u v : ℝ → E) : Prop where
  l : AnalyticAt ℝ u 0
  r : AnalyticAt ℝ v 0
  eq : ∀ j < n, iteratedDeriv j u 0 = iteratedDeriv j v 0

namespace Same
omit [CompleteSpace E] in
theorem refl (h : AnalyticAt ℝ u 0) (n : ℕ) : Same n u u := ⟨h,h,fun _ _ => rfl⟩

theorem iff_order (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0) :
    Same n u v ↔ ↑n ≤ analyticOrderAt (u-v) 0 := by
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hu.sub hv)]
  simp only [iteratedDeriv_sub hu.contDiffAt hv.contDiffAt,sub_eq_zero]
  exact ⟨fun h => h.eq,fun h => ⟨hu,hv,h⟩⟩

theorem order (h : Same n u v) : ↑n ≤ analyticOrderAt (u-v) 0 :=
  (iff_order h.l h.r).mp h

omit [CompleteSpace E] in
theorem congr (h : Same n u v) {x y : ℝ → E} (hx : x =ᶠ[𝓝 0] u) (hy : y =ᶠ[𝓝 0] v) :
    Same n x y :=
  ⟨h.l.congr hx.symm,h.r.congr hy.symm,fun j hj =>
    (hx.iteratedDeriv_eq j).trans ((h.eq j hj).trans (hy.iteratedDeriv_eq j).symm)⟩

theorem pair (h : Same n u v) (k : Same n f g) :
    Same n (fun x => (u x,f x)) (fun x => (v x,g x)) := by
  have h₁ := h.l.prod k.l
  have h₂ := h.r.prod k.r
  refine ⟨h₁,h₂,fun j hj => Prod.ext ?_ ?_⟩
  · exact (clm_iterated (ContinuousLinearMap.fst ℝ E F) h₁ j).symm.trans
      ((h.eq _ hj).trans (clm_iterated (ContinuousLinearMap.fst ℝ E F) h₂ j))
  · exact (clm_iterated (ContinuousLinearMap.snd ℝ E F) h₁ j).symm.trans
      ((k.eq _ hj).trans (clm_iterated (ContinuousLinearMap.snd ℝ E F) h₂ j))

theorem chain (h : Same (n+1) u v) :
    Same n (fun x => (u x,deriv u x)) (fun x => (v x,deriv v x)) := by
  have h₁ : Same n u v := ⟨h.l,h.r,fun j hj => h.eq _ (by omega)⟩
  exact h₁.pair ⟨h.l.deriv,h.r.deriv,fun j hj => by
    rw [← iteratedDeriv_succ',← iteratedDeriv_succ']; exact h.eq _ (by omega)⟩

theorem compose_aux {L : E → F} (h : Same n u v) (hL : AnalyticAt ℝ L (u 0))
    (hR : AnalyticAt ℝ L (v 0)) :
    Same n (L ∘ u) (L ∘ v) := by
  induction n generalizing E with
  | zero => exact ⟨hL.comp h.l,hR.comp h.r,by simp⟩
  | succ n ih =>
    let A := fun p : E × E => fderiv ℝ L p.1 p.2
    have hA {z} (hz : AnalyticAt ℝ L z) (w : E) : AnalyticAt ℝ A (z,w) :=
      (((hz.fderiv.contDiffAt (n:=ω)).comp (f:=Prod.fst) (z,w) contDiffAt_fst).clm_apply
        contDiffAt_snd).analyticAt
    have he {x : ℝ → E} (hx : AnalyticAt ℝ x 0) (h₀ : AnalyticAt ℝ L (x 0)) :
        deriv (L ∘ x) =ᶠ[𝓝 0] A ∘ (fun t => (x t,deriv x t)) := by
      filter_upwards [hx.eventually_analyticAt,hx.continuousAt.eventually h₀.eventually_analyticAt]
        with t ht hq
      exact (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt t ht.differentiableAt.hasDerivAt).deriv
    refine ⟨hL.comp h.l,hR.comp h.r,?_⟩
    rintro (_|j) hj
    · have e := h.eq 0 (by omega)
      simpa using congrArg L e
    rw [iteratedDeriv_succ',iteratedDeriv_succ']
    exact ((ih h.chain (hA hL _) (hA hR _)).congr (he h.l hL) (he h.r hR)).eq j (by omega)

theorem comp {L : E → F} (h : Same n u v) (h₀ : u 0 = v 0)
    (hL : AnalyticAt ℝ L (u 0)) : Same n (L ∘ u) (L ∘ v) :=
  h.compose_aux hL (h₀ ▸ hL)

end Same
end AbelChebyshev.Intercept
end

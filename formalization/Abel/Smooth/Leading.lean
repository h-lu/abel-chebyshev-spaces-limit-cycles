module

public import Abel.Orders

/-!
# The first nonzero derivative under multiplication and local substitution
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Smooth
variable {f g h u : ℝ → ℝ} {x : ℝ} {n : ℕ}

theorem leading_mul (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (ho : (n:ℕ∞) ≤ analyticOrderAt f x) :
    iteratedDeriv n (f*g) x = iteratedDeriv n f x * g x := by
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,Finset.sum_eq_single_of_mem n (by simp)]
  · simp
  intro i hi hn
  have hi' := Finset.mem_range.mp hi
  rw [(natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mp ho i (by omega),
    mul_zero,zero_mul]

theorem leading_comp (hf : AnalyticAt ℝ f (g x)) (hg : AnalyticAt ℝ g x)
    (hd : deriv g x ≠ 0) (ho : (n:ℕ∞) ≤ analyticOrderAt f (g x)) :
    iteratedDeriv n (f ∘ g) x = iteratedDeriv n f (g x) * deriv g x ^ n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have he : deriv (f ∘ g) =ᶠ[𝓝 x] (deriv f ∘ g) * deriv g := by
      filter_upwards [hg.eventually_analyticAt,hg.continuousAt.eventually hf.eventually_analyticAt]
        with t h₁ h₂
      exact deriv_comp _ h₂.differentiableAt h₁.differentiableAt
    have ho' : (n:ℕ∞) ≤ analyticOrderAt (deriv f) (g x) := by
      apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf.deriv).mpr
      intro j hj
      rw [← iteratedDeriv_succ']
      exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mp ho _ (by omega)
    have hcomp : (n:ℕ∞) ≤ analyticOrderAt (deriv f ∘ g) x := by
      rwa [analyticOrderAt_comp_of_deriv_ne_zero hg hd]
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq,leading_mul (hf.deriv.comp hg) hg.deriv hcomp,
      ih hf.deriv ho',← iteratedDeriv_succ',pow_succ,mul_assoc]

theorem transport (hf : AnalyticAt ℝ f (g x)) (hg : AnalyticAt ℝ g x)
    (hd : deriv g x ≠ 0) (hh : AnalyticAt ℝ h x) (hu : AnalyticAt ℝ u x)
    (hn : u x ≠ 0) (he : f ∘ g =ᶠ[𝓝 x] h * u) (ho : analyticOrderAt h x = n) :
    analyticOrderAt f (g x) = n ∧
      iteratedDeriv n f (g x) * deriv g x ^ n = iteratedDeriv n h x * u x := by
  have hf' : analyticOrderAt f (g x) = n := by
    rw [← analyticOrderAt_comp_of_deriv_ne_zero hg hd,analyticOrderAt_congr he,
      analyticOrderAt_mul hh hu,hu.analyticOrderAt_eq_zero.mpr hn,add_zero,ho]
  exact ⟨hf',by rw [← leading_comp hf hg hd hf'.ge,← leading_mul hh hu ho.ge,
    he.iteratedDeriv_eq]⟩

end AbelChebyshev.Smooth
end

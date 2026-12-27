module

public import Abel.Limit.Exhaustion

/-!
# Realization from successive end-order extensions

The coordinate u sends the original half-open time interval into
the half-open interval of real analyticity of the limiting profile.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global
open Inward Intercept Smooth

theorem analytic_physical {T : ℝ} (ht : 0 < T) {g : Profile}
    (hg : AnalyticOnNhd ℝ g (Ico (-1:ℝ) 1)) :
    AnalyticOn ℝ (B T g) (Ico 0 T) := by
  intro t hh
  have hu : AnalyticAt ℝ (u T) t :=
    (show ContDiff ℝ ω (u T) by unfold u; fun_prop).contDiffAt.analyticAt
  have hv : u T t ∈ Ico (-1:ℝ) 1 :=
    ⟨(u_mem ht (Ico_subset_Icc_self hh)).1,((mono_u ht) hh.2).trans_eq (u_last ht)⟩
  exact (analyticAt_const.mul ((hg _ hv).comp hu)).analyticWithinAt

theorem Growth.realize (h : Growth) :
    ∀ (T : ℝ), 0 < T → ∀ (k : ℕ → ℕ) (L : ℕ → ℝ), (∀ n, 1 ≤ k n) → (∀ n, 0 < L n) →
    ∃ (f A B : ℝ → ℝ) (r : ℕ → ℝ),
      FourSpace T f A B ∧
      AnalyticOn ℝ f (Ico 0 T) ∧ AnalyticOn ℝ A (Ico 0 T) ∧ AnalyticOn ℝ B (Ico 0 T) ∧
      Geometry T A B ∧ AffineOnTime T A ∧ ReturnFacts T A B ∧ domain T A B = univ ∧
      AtOrder T A B 0 2 ∧ closed T A B = insert 0 (range r) ∧
      StrictMono r ∧ Tendsto r atTop atTop ∧
      ∀ n, L n < r n ∧ Cycle T A B (r n) (k n) ∧
        leadingSign T A B (r n) (k n) = (-1 : ℝ) ^ (∑ j ∈ Finset.range (n + 1), k j) := by
  intro T ht k L hk hl
  obtain ⟨P⟩ := h.chain hk hl
  obtain ⟨g,hr,ha,hg,hp⟩ := P.regular_limit
  obtain ⟨hd,hz,hc,ho⟩ := P.physical ht hp hk
  have hb := analytic_physical ht ha
  have hu : ContDiff ℝ ω (A T) := by unfold A u; fun_prop
  exact ⟨B T g,A T,B T g,P.values,hr.space ht hg,hb,
    fun _ _ => hu.contDiffAt.analyticAt.analyticWithinAt,hb,hr.geometry ht hg,A_affine T,
    facts ht g,hd,hz,hc,P.values_mono,P.values_limit,fun n => ⟨P.values_large n,ho n⟩⟩

end AbelChebyshev.Global
end

module

public import Abel.Bounded.Pair

/-!
# A smooth one-sided quadratic time change

Composing with u² and keeping one half-line is smooth because the
profile and all its derivatives vanish on the negative half-line.
The third derivative bound is independent of the scale S.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Bounded
open Smooth AbelChebyshev.Infinite

structure Flat (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  van : ∀ t, t ≤ 0 → g t = 0

theorem Flat.of_compact {g : Profile} (hg : Compact g) : Flat g :=
  ⟨hg.smooth,fun _ ht => hg.small _ (.inl ht)⟩

variable {g : ℝ → ℝ} {S : ℝ}

theorem Flat.diff (h : Flat g) : Flat (deriv g) := by
  refine ⟨(contDiff_infty_iff_deriv.mp h.smooth).2,fun t ht => ?_⟩
  have he : HasDerivWithinAt g 0 (Iic t) t :=
    (hasDerivWithinAt_const t (Iic t) (0:ℝ)).congr (fun x hx => h.van _ (le_trans hx ht))
      (h.van _ ht)
  rw [← he.derivWithin (uniqueDiffWithinAt_Iic t)]
  exact ((h.smooth.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)).symm

def half (S : ℝ) (g : ℝ → ℝ) (u : ℝ) := if u ≤ 0 then 0 else g (u^2/S)

theorem half_left (S : ℝ) (g : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) : half S g u = 0 :=
  ite_eq_left hu

theorem Flat.right (h : Flat g) (S : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    half S g u = g (u^2/S) := by
  rcases hu.eq_or_lt with he|he
  · subst u; simp [half,h.van 0 le_rfl]
  exact ite_eq_right he.not_ge

theorem Flat.half_deriv (h : Flat g) (S u : ℝ) :
    HasDerivAt (half S g) (half S (deriv g) u * (2*u/S)) u := by
  have hd : HasDerivAt (fun v => g (v^2/S)) (deriv g (u^2/S) * (2*u/S)) u := by
    have hu : HasDerivAt (fun v : ℝ => v^2/S) (2*u/S) u := by
      simpa using ((hasDerivAt_id' u).pow 2).div_const S
    exact (h.smooth.differentiable (by simp) _).hasDerivAt.comp u hu
  rcases lt_trichotomy u 0 with hn|rfl|hp
  · rw [half_left _ _ hn.le,zero_mul]
    apply (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with v hv
    exact half_left _ _ (le_of_lt hv)
  · simp only [mul_zero,zero_div] at hd ⊢
    apply hasDerivWithinAt_univ.mp
    rw [← (show Iic (0:ℝ) ∪ Ici 0 = univ from Iic_union_Ici)]
    apply HasDerivWithinAt.union
    · exact (hasDerivWithinAt_const _ _ (0:ℝ)).congr (fun _ ht => half_left _ _ ht)
        (half_left _ _ le_rfl)
    · exact hd.hasDerivWithinAt.congr (fun _ ht => h.right _ ht) (h.right _ le_rfl)
  · rw [h.diff.right _ hp.le]
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with v hv
    exact h.right _ (le_of_lt hv)

theorem Flat.half_smooth (h : Flat g) (S : ℝ) : ContDiff ℝ ∞ (half S g) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing g with
  | zero =>
    simpa using (show Continuous (half S g) from continuous_iff_continuousAt.mpr
      (fun t => (h.half_deriv S t).continuousAt))
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (h.half_deriv S t).differentiableAt,by simp,?_⟩
    rw [show deriv (half S g) = _ from funext fun u => (h.half_deriv S u).deriv]
    exact (ih h.diff).mul (by fun_prop)

def tail (S : ℝ) (g : ℝ → ℝ) (u : ℝ) := S * u * half S g u

theorem Flat.tail_smooth (h : Flat g) (S : ℝ) : ContDiff ℝ ∞ (tail S g) :=
  (contDiff_const.mul contDiff_id).mul (h.half_smooth S)

theorem Flat.third (h : Flat g) (hs : 0 < S) (u : ℝ) :
    iteratedDeriv 3 (tail S g) u =
      6 * half S (deriv g) u + 24*(u^2/S)*half S (deriv (deriv g)) u +
        8*(u^2/S)^2*half S (deriv (deriv (deriv g))) u := by
  have h₁ : deriv (tail S g) = fun v => S * half S g v + 2*v^2 * half S (deriv g) v := by
    ext v
    erw [show tail S g = (fun t => S*t * half S g t) from rfl,
      (((hasDerivAt_id' v).const_mul S).mul (h.half_deriv S v)).deriv]
    field_simp
  have h₂ : deriv (deriv (tail S g)) =
      fun v => 6*v * half S (deriv g) v + 4*v^3/S * half S (deriv (deriv g)) v := by
    ext v
    erw [h₁,(((h.half_deriv S v).const_mul S).add ((((hasDerivAt_id' v).pow 2).const_mul 2).mul
      (h.diff.half_deriv S v))).deriv]
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  erw [iteratedDeriv_succ',iteratedDeriv_succ',iteratedDeriv_one,h₂,
    ((((hasDerivAt_id' u).const_mul 6).mul (h.diff.half_deriv S u)).add
      (((((hasDerivAt_id' u).pow 3).const_mul 4).div_const S).mul
        (h.diff.diff.half_deriv S u))).deriv]
  simp only [Pi.pow_apply]
  push_cast
  field_simp
  ring

end AbelChebyshev.Bounded
end

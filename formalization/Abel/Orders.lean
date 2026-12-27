module

public import Abel.Return
public import Mathlib.Analysis.Analytic.Within
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Genuine finite order, isolation and leading signs

The basic equivalences are adapted from the independent diagnostic proofs
in proof-run/audit/evidence/ReturnChecks.lean. They are re-elaborated using
only the independent path theory and the frozen definitions.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace AbelChebyshev
namespace ReturnFacts

variable {T r : ℝ} {A B x : ℝ → ℝ} {m : ℕ}

/-- The zero solution is available even before any return-map assertion. -/
theorem originClosed (T : ℝ) (A B : ℝ → ℝ) : 0 ∈ closed T A B := by
  refine ⟨fun _ => 0, ⟨rfl, continuousOn_const, fun t _ => ?_⟩, rfl⟩
  simpa using hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)

theorem closedInDomain (h : r ∈ closed T A B) : r ∈ domain T A B := by
  obtain ⟨x,hx,_⟩ := h
  exact ⟨x,hx⟩

/-- Even solving the padded equation globally introduces no artificial fixed points. -/
theorem noExtraFixed (hf : ReturnFacts T A B) :
    displacement T A B r = 0 ↔ r ∈ closed T A B := by
  rw [displacement, sub_eq_zero]
  constructor
  · intro h
    by_cases hd : ∃ x, Solves T A B r x
    · obtain ⟨x,hx⟩ := hd
      exact ⟨x,hx,((hf.1 _ _ hx).1.trans h)⟩
    · rw [terminal, dite_eq_right hd] at h
      rw [← h]
      exact originClosed T A B
  · rintro ⟨x,hx,hr⟩
    exact (hf.1 _ _ hx).1.symm.trans hr

/-- Any other convention for extending the terminal values gives the same jets on D. -/
theorem paddingIndependent (hf : ReturnFacts T A B) (h : r ∈ domain T A B)
    {P : ℝ → ℝ} (hp : ∀ s u, Solves T A B s u → P s = u T) (n : ℕ) :
    iteratedDeriv n (displacement T A B) r = iteratedDeriv n (fun s => P s - s) r := by
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [hf.2.2.1.mem_nhds h] with s hs
  obtain ⟨u,hu⟩ := hs
  exact congrArg (· - s) (((hf.1 _ _ hu).1).symm.trans (hp s u hu).symm)

theorem deltaAnalytic (hf : ReturnFacts T A B) (h : r ∈ closed T A B) :
    AnalyticAt ℝ (displacement T A B) r :=
  (hf.2.2.2.2.1 r (closedInDomain h)).sub analyticAt_id

/-- Equivalence with a genuine analytic unit times a power, using no extra domain premise. -/
theorem factorTest (hf : ReturnFacts T A B) :
    AtOrder T A B r m ↔ Isolated T A B r ∧ 0 < m ∧
      ∃ u : ℝ → ℝ, AnalyticAt ℝ u r ∧ u r ≠ 0 ∧
        ∀ᶠ z in 𝓝 r, displacement T A B z = (z - r)^m * u z := by
  unfold AtOrder
  apply and_congr_right
  intro hi
  have ha := deltaAnalytic hf hi.1
  rw [← analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha, ha.analyticOrderAt_eq_natCast]
  simp only [smul_eq_mul]

/-- The sign belongs to the first nonzero scalar coefficient of a convergent series. -/
theorem seriesTest (hf : ReturnFacts T A B) (hm : AtOrder T A B r m) :
    ∃ c : ℕ → ℝ,
      HasFPowerSeriesAt (displacement T A B) (FormalMultilinearSeries.ofScalars ℝ c) r ∧
      (∀ j < m, c j = 0) ∧ c m ≠ 0 ∧ leadingSign T A B r m = Real.sign (c m) := by
  refine ⟨fun j => iteratedDeriv j (displacement T A B) r / (j.factorial : ℝ),
    (deltaAnalytic hf hm.1.1).hasFPowerSeriesAt, ?_, ?_, rfl⟩
  · intro j hj
    simp only [hm.2.2.1 j hj, zero_div]
  · exact div_ne_zero hm.2.2.2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

/-- A first order zero of the displacement has positive multiplier different from one. -/
theorem multiplier (hf : ReturnFacts T A B) (hm : AtOrder T A B r 1) :
    0 < deriv (terminal T A B) r ∧ deriv (terminal T A B) r ≠ 1 := by
  have hd := closedInDomain hm.1.1
  have h := (hf.2.2.2.2.1 r hd).differentiableAt.hasDerivAt.sub (hasDerivAt_id r)
  refine ⟨hf.2.2.2.2.2.1 r hd, fun he => hm.2.2.2 ?_⟩
  rw [iteratedDeriv_one]
  exact h.deriv.trans (sub_eq_zero.mpr he)

/-- The actual return has the order and sign properties of an increasing map through 0. -/
theorem returnOrder (hf : ReturnFacts T A B) :
    IsConnected (domain T A B) ∧ StrictMonoOn (terminal T A B) (domain T A B) ∧
    ∀ z ∈ domain T A B, Real.sign (terminal T A B z) = Real.sign z := by
  have hd := hf.2.1
  have hi := hf.2.2.2.1
  have hz : terminal T A B 0 = 0 := by
    simpa [displacement] using (noExtraFixed hf).mpr (originClosed T A B)
  have hmono : StrictMonoOn (terminal T A B) (domain T A B) :=
    strictMonoOn_of_deriv_pos hi.convex (fun z h => (hf.2.2.2.2.1 z h).continuousAt.continuousWithinAt)
      (fun z h => hf.2.2.2.2.2.1 z (interior_subset h))
  refine ⟨⟨⟨0,hd⟩,hi.isPreconnected⟩, hmono, fun z h => ?_⟩
  rcases lt_trichotomy z 0 with neg | rfl | pos
  · have hneg := hmono h hd neg
    rw [hz] at hneg
    rw [Real.sign_of_neg neg, Real.sign_of_neg hneg]
  · rw [hz]
  · have hpos := hmono hd h pos
    rw [hz] at hpos
    rw [Real.sign_of_pos pos, Real.sign_of_pos hpos]

/-- Positive finite analytic order on the actual domain already entails genuine isolation. -/
theorem exactOrder (hf : ReturnFacts T A B) :
    AtOrder T A B r m ↔ r ∈ domain T A B ∧ 0 < m ∧
      analyticOrderAt (displacement T A B) r = m := by
  constructor
  · intro h
    exact ⟨closedInDomain h.1.1, h.2.1,
      (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (deltaAnalytic hf h.1.1)).mpr h.2.2⟩
  · rintro ⟨hd,hm,ho⟩
    have ha : AnalyticAt ℝ (displacement T A B) r :=
      (hf.2.2.2.2.1 r hd).sub analyticAt_id
    have jets := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp ho
    have hv := jets.1 0 hm
    rw [iteratedDeriv_zero] at hv
    refine ⟨⟨(noExtraFixed hf).mp hv, ?_⟩, hm, jets⟩
    obtain ⟨u,hu,hn,he⟩ := ha.analyticOrderAt_eq_natCast.mp ho
    have hood := he.and (hu.continuousAt.eventually_ne hn)
    obtain ⟨eps,hp,ball⟩ := Metric.mem_nhds_iff.mp hood
    refine ⟨eps,hp,fun s _ hs hclosed => ?_⟩
    have hin : s ∈ Metric.ball r eps := by rwa [Metric.mem_ball, Real.dist_eq]
    have ball' : displacement T A B s = (s-r)^m • u s ∧ u s ≠ 0 := ball hin
    by_contra hne
    have hzero := (noExtraFixed hf).mpr hclosed
    rw [ball'.1, smul_eq_mul] at hzero
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hne)) ball'.2 hzero


theorem zero_terminal (hf : ReturnFacts T A B) : terminal T A B 0 = 0 :=
  by simpa [displacement] using hf.noExtraFixed.mpr (originClosed _ _ _)

theorem analytical (hf : ReturnFacts T A B) :
    AnalyticOnNhd ℝ (displacement T A B) (domain T A B) :=
  fun s hs => (hf.2.2.2.2.1 s hs).sub analyticAt_id

/-- The analytic alternative holds on the entire return domain. -/
theorem center_or_isolated (hf : ReturnFacts T A B) :
    EqOn (terminal T A B) id (domain T A B) ∨
      ∀ r ∈ closed T A B, ∃ m, AtOrder T A B r m := by
  by_cases he : EqOn (terminal T A B) id (domain T A B)
  · exact Or.inl he
  right
  unfold EqOn at he
  push Not at he
  obtain ⟨x,hx,hn⟩ := he
  have ho : analyticOrderAt (displacement T A B) x = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr (sub_ne_zero.mpr hn))
  intro y hy
  have hd := closedInDomain hy
  have hfin := hf.analytical.analyticOrderAt_ne_top_of_isPreconnected
    hf.returnOrder.1.isPreconnected hx hd (by rw [ho]; simp)
  have hp := (hf.analytical y hd).analyticOrderAt_ne_zero.mpr (hf.noExtraFixed.mpr hy)
  refine ⟨_, hf.exactOrder.mpr ⟨hd, ?_, (Nat.cast_analyticOrderNatAt hfin).symm⟩⟩
  exact Nat.pos_of_ne_zero fun e => hp (by rw [← Nat.cast_analyticOrderNatAt hfin, e, Nat.cast_zero])

end ReturnFacts
end AbelChebyshev
end

module

public import Abel.Reduced

/-!
# Further return-map consequences of the proof of Proposition 2.1

This companion uses only the general return theory already checked in
the independent proof. It has no dependence on the constructions.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
set_option autoImplicit false

namespace AbelChebyshev
open Arc

variable {T r : ℝ} {A B : ℝ → ℝ}

/-- Multiplier in the original physical coordinate, along any actual trajectory. -/
theorem terminal_multiplier (h : 0 < T) (hA : ContinuousOn A (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T)) {x : ℝ → ℝ} (hx : Solves T A B r x) :
    deriv (terminal T A B) r =
      Real.exp (∫ t in (0:ℝ)..T, (3*A t*x t^2 + 2*B t*x t)) := by
  have hd := (domain_iff h hA hB).mp (show r ∈ domain T A B from ⟨x,hx⟩)
  rw [terminal_eq h hA hB, (hd.eval_deriv (stop h)).deriv,
    (of_solves h hA hB hx).flow_eq, prim_apply]
  apply congrArg Real.exp
  apply intervalIntegral.integral_congr
  intro t ht
  change t ∈ uIcc 0 T at ht
  rw [uIcc_of_le h.le] at ht
  rw [extend_at h _ ht]
  change A t * (x t ^ 2 + x t * x t + x t ^ 2) + B t * (x t + x t) = _
  ring

/-- The uniform norm of the full path diverges at every finite boundary point. -/
theorem norm_tendsto_at_frontier (h : 0 < T) (hA : ContinuousOn A (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T)) (hr : r ∈ frontier (domain T A B)) :
    Tendsto (fun s => ‖flow h (s,ofOn hA,ofOn hB)‖) (𝓝[domain T A B] r) atTop := by
  have hn : r ∉ domain T A B := by
    rw [← (returnFacts h hA hB).2.2.1.interior_eq]
    exact hr.2
  refine tendsto_atTop.2 fun R => ?_
  have ho := (closed_tube h (ofOn hA) (ofOn hB) R).isOpen_compl
  have hout : r ∈ {s | ∃ x, IVP h (ofOn hA) (ofOn hB) s x ∧ ‖x‖ ≤ R}ᶜ := by
    rintro ⟨x,hx,_⟩
    exact hn ((domain_iff h hA hB).mpr ⟨x,hx⟩)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hout)]
    with s hs he
  exact le_of_not_ge fun hb => he ⟨_,((domain_iff h hA hB).mp hs).flow_ivp,hb⟩

/-- The boundary estimate applies to every solution in the original variables. -/
theorem large_trajectories_near_frontier (h : 0 < T) (hA : ContinuousOn A (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T)) (hr : r ∈ frontier (domain T A B)) (R : ℝ) :
    ∀ᶠ s in 𝓝[domain T A B] r, ∀ x, Solves T A B s x →
      ∃ t ∈ Icc 0 T, R < |x t| := by
  have hR := (norm_tendsto_at_frontier h hA hB hr).eventually
    (eventually_gt_atTop (max R 0))
  filter_upwards [hR] with s hs x hx
  rw [(of_solves h hA hB hx).flow_eq] at hs
  by_contra! hsmall
  apply hs.not_ge
  refine (ContinuousMap.norm_le _ (le_max_right R 0)).mpr fun t => ?_
  rw [Real.norm_eq_abs]
  exact (hsmall t t.property).trans (le_max_left _ _)

namespace ReturnFacts

/-- Any one finite order, in particular the order at zero, rules out a center. -/
theorem noncenter_of_order (hf : ReturnFacts T A B) {m : ℕ} (hm : AtOrder T A B r m) :
    ¬ EqOn (terminal T A B) id (domain T A B) := by
  intro he
  obtain ⟨hd,_,ho⟩ := hf.exactOrder.mp hm
  have hz : displacement T A B =ᶠ[𝓝 r] 0 := by
    filter_upwards [hf.2.2.1.mem_nhds hd] with s hs
    exact sub_eq_zero.mpr (he hs)
  rw [analyticOrderAt_congr hz, analyticOrderAt_zero] at ho
  simp at ho

/-- In the noncenter case every finite accumulation point lies on the frontier. -/
theorem accumulation_frontier (hf : ReturnFacts T A B)
    (hn : ¬ EqOn (terminal T A B) id (domain T A B))
    (ha : AccPt r (𝓟 (closed T A B))) : r ∈ frontier (domain T A B) := by
  have hq := accPt_iff_frequently.mp ha
  refine ⟨mem_closure_iff_frequently.mpr (hq.mono fun _ hy => closedInDomain hy.2), ?_⟩
  intro hi
  have hd := interior_subset hi
  have hc : r ∈ closed T A B := by
    by_contra hnc
    have he := (hf.analytical r hd).continuousAt.eventually_ne (hf.noExtraFixed.not.mpr hnc)
    obtain ⟨s,⟨_,hs⟩,hs'⟩ := (hq.and_eventually he).exists
    exact hs' (hf.noExtraFixed.mpr hs)
  obtain ⟨m,hm⟩ := hf.center_or_isolated.resolve_left hn r hc
  obtain ⟨ε,hε,hiso⟩ := hm.1.2
  obtain ⟨s,⟨hne,hs⟩,hb⟩ := (hq.and_eventually (Metric.ball_mem_nhds r hε)).exists
  exact hne (hiso s (closedInDomain hs) (by rwa [Real.dist_eq] at hb) hs)

/-- Finitely many closed initial values in each compact part of a noncenter domain. -/
theorem finite_on_compact (hf : ReturnFacts T A B)
    (hn : ¬ EqOn (terminal T A B) id (domain T A B))
    {K : Set ℝ} (hk : IsCompact K) (hd : K ⊆ domain T A B) :
    (K ∩ closed T A B).Finite := by
  by_contra hinf
  obtain ⟨s,hs,ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hk inter_subset_left
  have hb := hf.accumulation_frontier hn (ha.mono (principal_mono.mpr inter_subset_right))
  exact hb.2 (by rw [hf.2.2.1.interior_eq]; exact hd hs)

end ReturnFacts

/-- Every convergent sequence of distinct closed initial values for a noncenter
with a prescribed order at zero approaches a finite end with unbounded paths. -/
theorem closed_sequence_endpoint (h : 0 < T) (hA : ContinuousOn A (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T)) {m : ℕ} (hm : AtOrder T A B 0 m)
    {u : ℕ → ℝ} (hi : Function.Injective u) (hc : ∀ n, u n ∈ closed T A B)
    (hu : Tendsto u atTop (𝓝 r)) :
    r ∈ frontier (domain T A B) ∧
      Tendsto (fun n => ‖flow h (u n,ofOn hA,ofOn hB)‖) atTop atTop := by
  have hf := returnFacts h hA hB
  have hne : ∀ᶠ n in atTop, u n ≠ r := by
    by_cases hr : r ∈ range u
    · obtain ⟨j,rfl⟩ := hr
      filter_upwards [eventually_gt_atTop j] with n hn
      exact fun e => hn.ne' (hi e)
    exact Eventually.of_forall fun n e => hr ⟨n,e⟩
  have ha : AccPt r (𝓟 (closed T A B)) := by
    apply accPt_iff_frequently.mpr
    intro he
    obtain ⟨n,hn,hn'⟩ := (hne.and (hu.eventually he)).exists
    exact hn' ⟨hn,hc n⟩
  have hr := hf.accumulation_frontier (hf.noncenter_of_order hm) ha
  have ht : Tendsto u atTop (𝓝[domain T A B] r) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall fun n =>
      ReturnFacts.closedInDomain (hc n)⟩
  exact ⟨hr,(norm_tendsto_at_frontier h hA hB hr).comp ht⟩

end AbelChebyshev
end

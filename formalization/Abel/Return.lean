module

public import Abel.Flow
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Sequences

/-!
# Return facts for continuous time profiles (Proposition 2.1)

On a bounded set of paths the secant formula gives a uniform Lipschitz
bound in the initial coordinate. Completeness turns this into a continuation
criterion, which combines with order preservation to rule out gaps.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace AbelChebyshev
namespace Arc
variable {T : ℝ} (h : 0 < T) (a b : Arc T)

theorem uniform_bound (R : ℝ) :
    ∃ K : ℝ, ∀ {r s : ℝ} {x y : Arc T}, IVP h a b r x → IVP h a b s y →
      ‖x‖ ≤ R → ‖y‖ ≤ R → dist x y ≤ dist r s * K := by
  let _ : Nonempty (Icc (0 : ℝ) T) := ⟨start h⟩
  let L := ‖a‖ * (R^2 + R*R + R^2) + ‖b‖ * (R+R)
  refine ⟨Real.exp (‖prim h‖ * L), ?_⟩
  intro r s x y hx hy hxR hyR
  have hR := (norm_nonneg _).trans hxR
  have hL : ‖slope a b x y‖ ≤ L := by
    unfold slope L
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))))
    · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ?_ ?_)) ?_)
      · exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hxR _)
      · exact (norm_mul_le _ _).trans (mul_le_mul hxR hyR (norm_nonneg _) hR)
      · exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hyR _)
    · exact (norm_add_le _ _).trans (add_le_add hxR hyR)
  rw [dist_eq_norm, dist_eq_norm]
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).mpr
    fun t => ?_
  rw [ContinuousMap.sub_apply, hx.diff hy, norm_mul, Real.norm_eq_abs (Real.exp _),
    abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact ((prim h _).norm_coe_le_norm t).trans (((prim h).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hL (norm_nonneg _)))

theorem closed_tube (R : ℝ) :
    IsClosed {r : ℝ | ∃ x, IVP h a b r x ∧ ‖x‖ ≤ R} := by
  apply IsSeqClosed.isClosed
  intro r s hr hs
  change ∀ n, ∃ x, IVP h a b (r n) x ∧ ‖x‖ ≤ R at hr
  choose x hx hR using hr
  obtain ⟨K,hK⟩ := uniform_bound h a b R
  have hc : CauchySeq x := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have ht := (cauchySeq_iff_tendsto_dist_atTop_0.mp hs.cauchySeq).mul_const K
    rw [zero_mul] at ht
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => hK (hx n.1) (hx n.2) (hR n.1) (hR n.2)) ht
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y, IVP.iff_residual.mpr ?_, le_of_tendsto hy.norm (Eventually.of_forall hR)⟩
  have ht : Tendsto (fun n => ((r n,a,b),x n)) atTop (𝓝 ((s,a,b),y)) :=
    (hs.prodMk_nhds tendsto_const_nhds).prodMk_nhds hy
  have hz := (residual_regular h).continuous.continuousAt.tendsto.comp ht
  exact tendsto_nhds_unique hz (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (IVP.iff_residual.mp (hx n)).symm))

theorem open_domain : IsOpen {r | ExistsOn h (r,a,b)} :=
  isOpen_iff_mem_nhds.mpr fun _ hp => ExistsOn.fixed hp |>.2

theorem connected_domain : OrdConnected {r | ExistsOn h (r,a,b)} := by
  rw [ordConnected_iff]
  rintro r ⟨x,hx⟩ s ⟨y,hy⟩ hrs u hu
  let U := {v | ExistsOn h (v,a,b)}
  let C := {v | ∃ z, IVP h a b v z ∧ ‖z‖ ≤ max ‖x‖ ‖y‖}
  have small : ∀ v ∈ Icc r s, v ∈ U → v ∈ C := by
    rintro v hv ⟨z,hz⟩
    refine ⟨z,hz,(ContinuousMap.norm_le _ (le_sup_of_le_left (norm_nonneg _))).mpr ?_⟩
    intro t
    rw [Real.norm_eq_abs, abs_le]
    have xl := x.norm_coe_le_norm t
    have yl := y.norm_coe_le_norm t
    rw [Real.norm_eq_abs, abs_le] at xl yl
    exact ⟨(neg_le_neg (le_max_left _ _)).trans (xl.1.trans (IVP.mono hx hz hv.1 t)),
      (IVP.mono hz hy hv.2 t).trans (yl.2.trans (le_max_right _ _))⟩
  by_contra hn
  have cover : Icc r s ⊆ U ∪ Cᶜ := by
    intro v _
    by_cases hv : v ∈ C
    · obtain ⟨z,hz,_⟩ := hv
      exact Or.inl ⟨_,hz⟩
    · exact Or.inr hv
  have hu' : u ∈ Cᶜ := by
    rintro ⟨z,hz,_⟩
    exact hn ⟨_,hz⟩
  obtain ⟨v,hv,hvU,hvC⟩ := isPreconnected_Icc U Cᶜ (open_domain h a b)
    (closed_tube h a b _).isOpen_compl cover
    ⟨r,⟨le_rfl,hrs⟩,x,hx⟩ ⟨u,hu,hu'⟩
  exact hvC (small v hv hvU)

end Arc

open Arc

/-- The complete fixed-time return package on the maximal domain of full solutions. -/
theorem returnFacts {T : ℝ} (h : 0 < T) {A B : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) :
    ReturnFacts T A B := by
  let a := ofOn hA
  let b := ofOn hB
  have dom : domain T A B = {r | ExistsOn h (r,a,b)} :=
    Set.ext fun _ => domain_iff h hA hB
  have hp : ExistsOn h (0,a,b) := ⟨_,ivp_zero _ _ _⟩
  refine ⟨fun _ _ hz => ⟨solves_terminal h hA hB hz, fun _ => unique_solves h hA hB hz⟩,
    (domain_iff h hA hB).mpr hp, dom.symm ▸ open_domain h a b,
    dom.symm ▸ connected_domain h a b, ?_, ?_, ?_⟩
  · intro r hr
    rw [terminal_eq h hA hB]
    exact ((ContinuousMap.evalCLM ℝ (stop h) : Arc T →L[ℝ] ℝ).analyticAt _).comp
      ((domain_iff h hA hB).mp hr).fixed.1
  · intro r hr
    rw [terminal_eq h hA hB, (((domain_iff h hA hB).mp hr).eval_deriv (stop h)).deriv]
    exact Real.exp_pos _
  · rw [terminal_eq h hA hB, (hp.eval_deriv (stop h)).deriv]
    simp [(ivp_zero h a b).flow_eq, Arc.slope]

end AbelChebyshev
end

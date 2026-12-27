module

public import Abel.Finite.Perturb

/-!
# Stability of exact contacts and compact exclusion

Rolle applied successively to a fixed multiple zero and any further
zero forces a zero of the first nonvanishing derivative between them.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace AbelChebyshev

theorem no_second_zero {I : Set ℝ} (hi : OrdConnected I) {f : ℝ → ℝ}
    (ha : AnalyticOnNhd ℝ f I) {m : ℕ} {r : ℝ} (hr : r ∈ I)
    (hj : ∀ j < m, iteratedDeriv j f r = 0) (hn : ∀ t ∈ I, iteratedDeriv m f t ≠ 0)
    {s : ℝ} (hs : s ∈ I) (hz : f s = 0) : s = r := by
  induction m generalizing f s with
  | zero => exact False.elim (hn s hs (by simpa))
  | succ m ih =>
    have hv : f r = 0 := by simpa using hj 0 (Nat.succ_pos _)
    have hd : AnalyticOnNhd ℝ (deriv f) I := fun t ht => (ha t ht).deriv
    have hj' : ∀ j < m, iteratedDeriv j (deriv f) r = 0 := by
      intro j hj'
      rw [← iteratedDeriv_succ']
      exact hj _ (by omega)
    rw [iteratedDeriv_succ'] at hn
    have hc := ha.continuousOn
    rcases lt_trichotomy s r with h | h | h
    · obtain ⟨t,ht,he⟩ := exists_deriv_eq_zero h (hc.mono (hi.out hs hr)) (hz.trans hv.symm)
      have heq := ih hd hj' hn (hi.out hs hr (Ioo_subset_Icc_self ht)) he
      exact False.elim (ht.2.ne heq)
    · exact h
    · obtain ⟨t,ht,he⟩ := exists_deriv_eq_zero h (hc.mono (hi.out hr hs)) (hv.trans hz.symm)
      have heq := ih hd hj' hn (hi.out hr hs (Ioo_subset_Icc_self ht)) he
      exact False.elim (ht.1.ne' heq)

section Stability

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ → ℝ} {p : E} {r : ℝ} {m : ℕ}

/-- Both variables are free to move. The implication is uniform for all
nearby parameters for which the prescribed jets vanish exactly. -/
theorem stable_contact (hf : ContDiffAt ℝ ω (Function.uncurry F) (p,r))
    (ho : analyticOrderAt (F p) r = m) :
    ∀ᶠ z : E × ℝ in 𝓝 (p,r), (∀ j < m, iteratedDeriv j (F z.1) r = 0) →
      analyticOrderAt (F z.1) r = m ∧ (F z.1 z.2 = 0 → z.2 = r) := by
  have hn := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (regular_slice hf)).mp ho).2
  have he : ∀ᶠ z : E × ℝ in 𝓝 (p,r),
      AnalyticAt ℝ (F z.1) z.2 ∧ iteratedDeriv m (F z.1) z.2 ≠ 0 :=
    ((hf.eventually (by simp)).mono (fun _ h => regular_slice h)).and
      ((joint_iteratedDeriv hf m).continuousAt.eventually_ne hn)
  obtain ⟨U,hU,V,hV,hs⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨a,b,hr,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  filter_upwards [prod_mem_nhds hU (Ioo_mem_nhds hr.1 hr.2)] with z hz hj
  have ht (t : ℝ) (h : t ∈ Ioo a b) :
      AnalyticAt ℝ (F z.1) t ∧ iteratedDeriv m (F z.1) t ≠ 0 :=
    hs (a := (z.1,t)) ⟨hz.1,hi h⟩
  exact ⟨(analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (ht r hr).1).mpr ⟨hj,(ht r hr).2⟩,
    no_second_zero ordConnected_Ioo (fun t h => (ht t h).1) hr hj (fun t h => (ht t h).2) hz.2⟩

end Stability

namespace Finite.Grid
open Arc
variable {T : ℝ} {C : Scale T} {n : ℕ} {ι : Type} [Fintype ι] (G : Grid C n ι)
  {c : ℝ} {z : Param n}

theorem normalized_order (hc : c ≠ 0) {r : ℝ} (hr : r ∈ C.good) :
    analyticOrderAt (C.normalized c (0,z)) r = analyticOrderAt (C.model z) r :=
  analyticOrderAt_congr ((C.good_isOpen.eventually_mem hr).mono
    fun _ hs => C.normalized_zero hc z hs)

theorem nodes_stable (hc : c ≠ 0)
    (ho : ∀ i, analyticOrderAt (C.model z) (G.x i) = G.w i) :
    ∀ᶠ y : Variation n in 𝓝 (0,z), G.system c y = 0 →
      ∀ i, ExistsOn C.ht (C.data c y (G.x i)) ∧
        analyticOrderAt (C.normalized c y) (G.x i) = G.w i := by
  have he (i : ι) : ∀ᶠ y : Variation n in 𝓝 (0,z), G.system c y = 0 →
      ExistsOn C.ht (C.data c y (G.x i)) ∧
        analyticOrderAt (C.normalized c y) (G.x i) = G.w i := by
    have hreg := Scale.normalized_regular (Scale.local_base c z (G.good i))
    have ht : Tendsto (fun y => (y,G.x i)) (𝓝 ((0,z) : Variation n)) (𝓝 ((0,z),G.x i)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually (Scale.persists c z (G.good i)),
      ht.eventually (stable_contact hreg ((normalized_order hc (G.good i)).trans (ho i)))]
      with y h1 h2 hj
    exact ⟨h1,(h2 ((jet_zero_iff _ _ _).mp hj i)).1⟩
  filter_upwards [eventually_all.mpr he] with y hy hj i
  exact hy i hj

theorem compact_exclusion (hc : c ≠ 0)
    (ho : ∀ i, analyticOrderAt (C.model z) (G.x i) = G.w i)
    (hex : ∀ r ∈ C.good, C.model z r = 0 → r ∈ range G.x)
    {K : Set ℝ} (hk : IsCompact K) (hsub : K ⊆ C.good) :
    ∀ᶠ y : Variation n in 𝓝 (0,z), ∀ r ∈ K, G.system c y = 0 →
      C.normalized c y r = 0 → r ∈ range G.x := by
  apply hk.eventually_forall_of_forall_eventually
  intro r hr
  have hD := hsub hr
  have hreg := Scale.normalized_regular (Scale.local_base c z hD)
  by_cases h0 : C.model z r = 0
  · obtain ⟨i,rfl⟩ := hex r hD h0
    filter_upwards [stable_contact hreg ((normalized_order hc hD).trans (ho i))]
      with v hv hj he
    exact ⟨i, ((hv ((jet_zero_iff _ _ _).mp hj i)).2 he).symm⟩
  · have hn : Function.uncurry (C.normalized c) ((0,z),r) ≠ 0 := by
      simpa only [Function.uncurry,C.normalized_zero hc z hD]
    filter_upwards [hreg.continuousAt.eventually_ne hn] with v hv _ he
    exact False.elim (hv he)

end Finite.Grid
end AbelChebyshev
end

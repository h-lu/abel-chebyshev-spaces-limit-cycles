module

public import Abel.Global.Ordinary

/-!
# Finite order stability for smooth rescaled models

For a fixed positive scale it suffices to know the comparison formula
to the right of zero. Equality of one-sided limits then determines
all derivatives of the two smooth continuations.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global
open Inward Intercept Smooth

variable {k m n : ℕ} {f g : ℝ → ℝ} {r s : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {F : E → ℝ → ℝ}

def Hit (k : ℕ) (f : ℝ → ℝ) (r : ℝ) :=
  pin k f r = 0 ∧ iteratedDeriv k f r ≠ 0

theorem hit_iff (hf : AnalyticAt ℝ f r) : Hit k f r ↔ analyticOrderAt f r = k := by
  rw [Hit,pin_zero,analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf]

theorem no_extra {I : Set ℝ} (hi : OrdConnected I)
    (ha : ∀ t ∈ I, ContDiffAt ℝ (k:ℕ∞ω) f t) (hr : r ∈ I)
    (hj : ∀ j < k, iteratedDeriv j f r = 0) (hn : ∀ t ∈ I, iteratedDeriv k f t ≠ 0)
    (hs : s ∈ I) (hz : f s = 0) : s = r := by
  induction k generalizing f s with
  | zero => exact False.elim (hn s hs (by simpa))
  | succ k ih =>
    have hv : f r = 0 := by simpa using hj 0 (Nat.succ_pos _)
    have hd : ∀ t ∈ I, ContDiffAt ℝ (k:ℕ∞ω) (deriv f) t :=
      fun t ht => ((ha t ht).fderiv_right (m:=k) (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))
    have hj' : ∀ j < k, iteratedDeriv j (deriv f) r = 0 := by
      intro j hj'
      rw [← iteratedDeriv_succ']
      exact hj _ (by omega)
    rw [iteratedDeriv_succ'] at hn
    have hc : ContinuousOn f I := fun t ht => (ha t ht).continuousAt.continuousWithinAt
    rcases lt_trichotomy s r with h | h | h
    · obtain ⟨t,ht,he⟩ := exists_deriv_eq_zero h (hc.mono (hi.out hs hr)) (hz.trans hv.symm)
      have heq := ih hd hj' hn (hi.out hs hr (Ioo_subset_Icc_self ht)) he
      exact False.elim (ht.2.ne heq)
    · exact h
    · obtain ⟨t,ht,he⟩ := exists_deriv_eq_zero h (hc.mono (hi.out hr hs)) (hv.trans hz.symm)
      have heq := ih hd hj' hn (hi.out hr hs (Ioo_subset_Icc_self ht)) he
      exact False.elim (ht.1.ne' heq)

theorem Hit.stable (h : Hit k (F p) r)
    (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,r)) :
    ∀ᶠ z : E × ℝ in 𝓝 (p,r), pin k (F z.1) r = 0 →
        Hit k (F z.1) r ∧ (F z.1 z.2 = 0 → z.2 = r) := by
  have he : ∀ᶠ z : E × ℝ in 𝓝 (p,r),
      ContDiffAt ℝ (k:ℕ∞ω) (F z.1) z.2 ∧ iteratedDeriv k (F z.1) z.2 ≠ 0 :=
    (((hf.of_le (m:=k) (by simp)).eventually (by simp)).mono fun z hz =>
      hz.comp (f:=fun x => (z.1,x)) z.2 (by fun_prop)).and
      ((joint hf k).continuousAt.eventually_ne h.2)
  obtain ⟨U,hU,V,hV,hs⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨a,b,hr,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  filter_upwards [prod_mem_nhds hU (Ioo_mem_nhds hr.1 hr.2)] with z hz hj
  have ht (t : ℝ) (h : t ∈ Ioo a b) :
      ContDiffAt ℝ (k:ℕ∞ω) (F z.1) t ∧ iteratedDeriv k (F z.1) t ≠ 0 :=
    hs (a := (z.1,t)) ⟨hz.1,hi h⟩
  exact ⟨⟨hj,(ht r hr).2⟩,no_extra ordConnected_Ioo (fun t h => (ht t h).1)
    hr (pin_zero.mp hj) (fun t h => (ht t h).2) hz.2⟩

theorem Hit.near (h : Hit k (F p) r)
    (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,r)) :
    ∀ᶠ q in 𝓝 p, pin k (F q) r = 0 → Hit k (F q) r := by
  have ht : ContinuousAt (fun q => (q,r)) p := by fun_prop
  exact (ht.eventually (h.stable hf)).mono fun _ hu hv => (hu hv).1

theorem iter_cont (hf : ContDiffAt ℝ (k:ℕ∞ω) f r) {j : ℕ} (hj : j ≤ k) :
    ContinuousAt (iteratedDeriv j f) r := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) ℝ).symm.continuous.continuousAt.comp
    (hf.continuousAt_iteratedFDeriv (by exact_mod_cast hj))

theorem iter_right (hf : ContDiffAt ℝ (k:ℕ∞ω) f 0) (hg : ContDiffAt ℝ (k:ℕ∞ω) g 0)
    (he : f =ᶠ[𝓝[>] 0] g) {j : ℕ} (hj : j ≤ k) : iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
  have hc : iteratedDeriv j f =ᶠ[𝓝[>] 0] iteratedDeriv j g := by
    filter_upwards [((eventually_nhdsWithin_iff.mp he).eventually_nhds.filter_mono nhdsWithin_le_nhds),
      self_mem_nhdsWithin] with t ht hp
    have h : f =ᶠ[𝓝 t] g := (ht.and (isOpen_Ioi.mem_nhds hp)).mono fun _ hu => hu.1 hu.2
    exact h.iteratedDeriv_eq _
  exact tendsto_nhds_unique (((iter_cont hf hj).continuousWithinAt (s:=Ioi 0)).tendsto.congr' hc)
    ((iter_cont hg hj).continuousWithinAt (s:=Ioi 0)).tendsto

variable {β : Line} {ρ c : ℝ}

structure Blown (β : Line) (ρ c : ℝ) (f : ℝ → ℝ) (m : ℕ) : Prop where
  pos : 0 < ρ
  factor : c ≠ 0
  smooth : ContDiffAt ℝ (↑(2*m):ℕ∞ω) f 0
  eq : ∀ᶠ x in 𝓝[>] (0:ℝ), Inward.D β (ρ*x) = c*f x

namespace Blown
variable (h : Blown β ρ c f m)
include h

theorem derivatives (hb : Prepared n β) {j : ℕ} (hj : j ≤ 2*m) :
    ρ^j * iteratedDeriv j (continuation (Inward.D β)) 0 = c * iteratedDeriv j f 0 := by
  have ht : Tendsto (fun x : ℝ => ρ*x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun _ hx => mul_pos h.pos hx⟩
    simpa using! (show Continuous (fun x : ℝ => ρ*x) by fun_prop).continuousWithinAt.tendsto
      (x:=0) (s:=Ioi 0)
  have he : (fun x => continuation (Inward.D β) (ρ*x)) =ᶠ[𝓝[>] 0] fun x => c*f x :=
    ((ht.eventually hb.trace.2).and h.eq).mono fun _ hz => hz.1.symm.trans hz.2
  have ha : ContDiffAt ℝ ∞ (fun x => continuation (Inward.D β) (ρ*x)) 0 := by
    have hh := hb.analytic.contDiffAt (n:=∞)
    apply ContDiffAt.comp (g:=continuation (Inward.D β)) (f:=fun x => ρ*x)
    · simpa only [mul_zero]
    · fun_prop
  have hh := iter_right (ha.of_le ((show ∀ i : ℕ, (i:ℕ∞ω) ≤ ∞ from fun _ => by simp) _)) (contDiffAt_const.mul h.smooth) he hj
  rwa [scale_deriv,mul_zero,iteratedDeriv_const_mul_field] at hh

theorem rows (hb : Prepared n β) {j : ℕ} (hj : j ≤ m) :
    ρ^(2*j) * row j β = c * taylor (2*j) f := by
  rw [row,jet,taylor,taylor,← mul_div_assoc,← mul_div_assoc,h.derivatives hb (by omega)]

theorem vanish_iff (hb : Prepared n β) (hm : m ≤ n) :
    (∀ j < m, row j β = 0) ↔ pin (2*m) f 0 = 0 := by
  rw [pin_zero]
  constructor
  · intro hz j hj
    exact (mul_eq_zero.mp ((h.derivatives hb hj.le).symm.trans
      (mul_eq_zero_of_right _ (hb.vanish hm hz j hj)))).resolve_left h.factor
  intro hv j hj
  have he := h.rows hb hj.le
  rw [(taylor_eq_zero _ _).mpr (hv _ (by omega)),mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ h.pos.ne')

theorem leading (hb : Prepared n β) (hk : Hit (2*m) f 0) : row m β ≠ 0 := by
  intro e
  have he := h.rows hb le_rfl
  rw [e,mul_zero] at he
  exact hk.2 ((taylor_eq_zero _ _).mp ((mul_eq_zero.mp he.symm).resolve_left h.factor))
end Blown

end AbelChebyshev.Global
end

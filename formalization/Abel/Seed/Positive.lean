module

public import Abel.Seed.Compact
public import Abel.Finite.Stability

/-!
# Positivity near a prescribed multiple endpoint
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Inward Intercept Smooth

theorem positive_from_jet {m : ℕ} {d : ℝ} {f : ℝ → ℝ}
    (hd : 0 < d) (ha : AnalyticOnNhd ℝ f (Icc 0 d))
    (hz : ∀ i < m, iteratedDeriv i f 0 = 0)
    (hp : ∀ t ∈ Icc 0 d, 0 < iteratedDeriv m f t) :
    ∀ t ∈ Ioc 0 d, 0 < f t := by
  induction m generalizing f with
  | zero => exact fun t ht => by simpa using hp t (Ioc_subset_Icc_self ht)
  | succ n ih =>
    have hz' : ∀ i < n, iteratedDeriv i (deriv f) 0 = 0 := by
      intro i hi
      rw [← iteratedDeriv_succ']; exact hz _ (by omega)
    simp only [iteratedDeriv_succ'] at hp
    have hm := strictMonoOn_of_deriv_pos (convex_Icc _ _) ha.continuousOn
      (fun x hx => ih (fun t ht => (ha t ht).deriv) hz' hp x (by
        rw [interior_Icc] at hx; exact Ioo_subset_Ioc_self hx))
    have he : f 0 = 0 := by simpa using hz 0 (by omega)
    exact fun t ht => he.symm.trans_lt (hm (left_mem_Icc.mpr hd.le)
      (Ioc_subset_Icc_self ht) ht.1)

theorem increasing_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    {F : E → ℝ → ℝ} (hf : ContDiffAt ℝ ω (Function.uncurry F) (p,0))
    (hd : 0 < deriv (F p) 0) :
    ∀ᶠ v : E × ℝ in 𝓝 (p,0), 0 < v.2 → F v.1 0 < F v.1 v.2 := by
  have he := ((joint_deriv hf).continuousAt.eventually (lt_mem_nhds hd)).and
    (hf.eventually (by simp))
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨a,b,hab,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  filter_upwards [prod_mem_nhds hU (Ioo_mem_nhds hab.1 hab.2)] with v hw hy
  have hh (t : ℝ) (ht : t ∈ Ioo a b) := h (a:=(v.1,t)) ⟨hw.1,hv ht⟩
  exact strictMonoOn_of_deriv_pos (convex_Ioo a b)
    (show ContinuousOn (F v.1) (Ioo a b) from fun t ht =>
      (regular_slice (hh t ht).2).continuousAt.continuousWithinAt)
    (fun t ht => (hh t (interior_subset ht)).1) hab hw.2 hy

def top (u : ℝ × ℝ) (e : ℝ) := iteratedDeriv 10 (difference (tuned u.1 e)) u.2

theorem top_reg : ContDiffAt ℝ ω (Function.uncurry top) ((0,0),0) := by
  let v := fun w : (ℝ × ℝ) × ℝ => (tuned w.1.1 w.2,w.1.2)
  have hc : ContDiffAt ℝ ω v ((0,0),0) :=
    (tuned_reg.comp (f:=fun w : (ℝ × ℝ) × ℝ => (w.1.1,w.2)) ((0,0),0) (by fun_prop)).prodMk
      contDiffAt_fst.snd
  have hz : v ((0,0),0) = (0,0) := by simp [v]
  have h := joint_iteratedDeriv chart.reg 10
  rw [← hz] at h
  exact h.comp _ hc

theorem top_deriv : 0 < deriv (top (0,0)) 0 := by
  have hh := tuned_deriv.self_of_nhds
  rw [dir_zero] at hh
  have hv : HasFDerivAt (observation 5) (fderiv ℝ (observation 5) 0) (tuned 0 0) := by
    rw [tuned_zero]; exact ((observation_reg 5).differentiableAt (by simp)).hasFDerivAt
  have hd := (hv.comp_hasDerivAt 0 hh).deriv
  rw [last,variation] at hd
  have hq : 0 < deriv ((fun e => top (0,0) e) / (fun _ => ((10:ℕ).factorial:ℝ))) 0 :=
    hd.trans_gt (column_pos (Fin.last 5))
  change 0 < deriv (fun e => top (0,0) e / ((10:ℕ).factorial:ℝ)) 0 at hq
  rw [deriv_div_const] at hq
  exact (div_pos_iff_of_pos_right (by positivity : 0 < ((10:ℕ).factorial:ℝ))).mp hq

theorem top_zero :
    ∀ᶠ v : ℝ × ℝ in 𝓝 (0,0), 0 ≤ v.2 → top v 0 = 0 := by
  have ht : Tendsto (fun v : ℝ × ℝ => (tuned v.1 0,v.2)) (𝓝 (0,0)) (𝓝 (0,0)) := by
    have h := tuned_reg.continuousAt.comp (f:=fun v : ℝ × ℝ => (v.1,(0:ℝ))) (x:=(0,0))
      (by fun_prop)
    simpa [Function.comp_def,Function.uncurry] using! (h.prodMk_nhds continuousAt_snd)
  filter_upwards [ht.eventually chart.eq.eventually_nhds,continuousAt_fst.eventually odd_near,
    continuousAt_fst.eventually ((tuned_reg.continuousAt.comp
      (f:=fun l : ℝ => (l,(0:ℝ))) (x:=0) (by fun_prop)).eventually
        (show ∀ᶠ z in 𝓝 (tuned 0 0), Extends (Inward.D (line z)) (difference z) by
          rw [tuned_zero]; exact chart.near))] with v he hl ha hh
  have hz : difference (tuned v.1 0) =ᶠ[𝓝 v.2] (0 : ℝ → ℝ) := by
    rcases hh.eq_or_lt with h|h
    · rw [← h]
      have he' : Extends (Inward.D (line (tuned v.1 0))) 0 :=
        ⟨analyticAt_const,Eventually.of_forall fun t => by rw [hl]; exact odd_zero _ t⟩
      exact ha.unique he'
    · have hc : ContinuousAt (fun t => (tuned v.1 0,t)) v.2 := by fun_prop
      filter_upwards [hc.eventually he,lt_mem_nhds h] with t ht hp
      exact (ht hp).symm.trans (by rw [hl]; exact odd_zero _ t)
  rw [top,hz.iteratedDeriv_eq,iteratedDeriv_const_zero]

theorem top_pos :
    ∀ᶠ w : (ℝ × ℝ) × ℝ in 𝓝 ((0,0),0), 0 ≤ w.2 → 0 < w.1.2 →
      0 < iteratedDeriv 10 (difference (tuned w.1.1 w.1.2)) w.2 := by
  let f := fun w : (ℝ × ℝ) × ℝ => ((w.1.1,w.2),w.1.2)
  have h : ContinuousAt f ((0,0),0) := by unfold f; fun_prop
  filter_upwards [h.eventually (increasing_near top_reg top_deriv),h.fst.eventually top_zero]
    with w he hz hh hp
  exact (hz hh).symm.trans_lt (he hp)

end AbelChebyshev.Seed
end

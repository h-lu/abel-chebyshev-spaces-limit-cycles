module

public import Abel.Seed.Exclusion
public import Abel.Inward.Geometry

/-!
# Simple roots at the adjusted polynomial seed

At the limiting odd profile the determinant has a triple root.
Its perturbation is controlled by the value of the last even direction
at the origin.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Inward Intercept Smooth

def test (l : ℝ) (q : Point) (x : ℝ) := profile (l,q.1 • q.2) x

theorem test_eq (l : ℝ) (q : Point) (x : ℝ) :
    test l q x = l * (x/5+x^3) + q.1 * evenTerm q.2 x := by
  simp [test,profile,evenTerm,Finset.mul_sum,odd,mul_assoc]

theorem test_reg (l : ℝ) : ContDiff ℝ ω (Function.uncurry (test l)) :=
  profile_reg.comp (f:=fun z : Point × ℝ => ((l,z.1.1 • z.1.2),z.2)) (by fun_prop)

theorem test_d (l : ℝ) (q : Point) (x : ℝ) :
    deriv (test l q) x = l * (1/5 + 3*x^2) + q.1 * deriv (evenTerm q.2) x := by
  have h := ((regular_slice (even_reg.contDiffAt (x:=(q.2,x)))).differentiableAt.hasDerivAt)
  rw [funext (test_eq l q),((((hasDerivAt_id' x).div_const 5).fun_add
    ((hasDerivAt_id' x).fun_pow 3)).const_mul l |>.fun_add (h.const_mul q.1)).deriv]
  norm_num

theorem test_d₂ (l : ℝ) (q : Point) (x : ℝ) :
    iteratedDeriv 2 (test l q) x = 6*l*x + q.1 * iteratedDeriv 2 (evenTerm q.2) x := by
  have hf : ContDiff ℝ ∞ (evenTerm q.2) :=
    (even_reg.comp (f:=fun x => (q.2,x)) (by fun_prop)).of_le (by simp)
  have h := (contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) x
  rw [iteratedDeriv_succ,iteratedDeriv_one,funext (test_d l q),
    (((((hasDerivAt_id' x).fun_pow 2).const_mul 3).const_add (1/5)).const_mul l
      |>.fun_add (h.hasDerivAt.const_mul q.1)).deriv,iteratedDeriv_succ,iteratedDeriv_one]
  norm_num; ring

theorem test_d₃ (l : ℝ) (v : Weight) (x : ℝ) :
    iteratedDeriv 3 (test l (0,v)) x = 6*l := by
  rw [iteratedDeriv_succ,funext (test_d₂ l (0,v))]
  simp only [zero_mul,add_zero]
  simp

theorem test_turn (l : ℝ) (v : Weight) (x : ℝ) :
    turn (test l (0,v)) x = 2*l*x^3 := by
  rw [turn,test_d,test_eq]
  dsimp; ring

theorem simple_test {l w c a b d : ℝ} (hl : 0 < l) (hc : c ≠ 0)
    (h : w * (l*(1/5 + 3*w^2) + c*b) - (l*(w/5 + w^3) + c*a) = 0)
    (hp : 0 < (a-w*b) * (3*(a-w*b) + w^2*d)) :
    0 < w * (6*l*w + c*d) := by
  have h₁ : 2*l*w^3 = c*(a-w*b) := by linear_combination h
  have h₂ : w^2*(6*l*w + c*d) = c*(3*(a-w*b) + w^2*d) := by
    linear_combination 3 * h₁
  have he : 2*l*w^4 * (w * (6*l*w + c*d)) = c^2 * ((a-w*b) * (3*(a-w*b) + w^2*d)) := by
    calc
      _ = (2*l*w^3) * (w^2*(6*l*w+c*d)) := by ring
      _ = _ := by rw [h₁,h₂]; ring
  exact pos_of_mul_pos_right (he.trans_gt (mul_pos (sq_pos_of_ne_zero hc) hp)) (by positivity)

theorem test_simple {l : ℝ} {v : Weight} (hl : 0 < l) (hv : evenTerm v 0 ≠ 0)
    (x : ℝ) : ∀ᶠ z : Point × ℝ in 𝓝 ((0,v),x), z.1.1 ≠ 0 →
      turn (test l z.1) z.2 = 0 → 0 < z.2 * iteratedDeriv 2 (test l z.1) z.2 := by
  by_cases h : x = 0
  · subst x
    have ht : ContinuousAt (fun z : Point × ℝ => (z.1.2,z.2)) ((0,v),0) := by fun_prop
    have hf := even_reg.contDiffAt (x:=(v,0))
    have hx : ContinuousAt (@Prod.snd Point ℝ) ((0,v),0) := by fun_prop
    have ha := (hf.continuousAt.comp_of_eq ht rfl).sub (hx.mul ((joint_deriv hf).continuousAt.comp_of_eq ht rfl))
    have hd := (joint_iteratedDeriv hf 2).continuousAt.comp_of_eq ht rfl
    have hc := ha.mul ((ha.const_mul 3).add ((hx.pow 2).mul hd))
    have hp : 0 < (evenTerm v 0 - 0 * deriv (evenTerm v) 0) *
        (3 * (evenTerm v 0 - 0 * deriv (evenTerm v) 0) + 0^2 * iteratedDeriv 2 (evenTerm v) 0) := by
      nlinarith [sq_pos_of_ne_zero hv]
    filter_upwards [hc.eventually (lt_mem_nhds hp)] with z hz he h
    rw [turn,test_d,test_eq] at h
    rw [test_d₂]
    exact simple_test hl he h hz
  have hf := (test_reg l).contDiffAt (x:=((0,v),x))
  have hc := (continuousAt_snd.mul (joint_deriv hf).continuousAt).sub hf.continuousAt
  have hn : turn (test l (0,v)) x ≠ 0 := by
    rw [test_turn]; exact mul_ne_zero (by positivity) (pow_ne_zero _ h)
  filter_upwards [hc.eventually_ne hn] with z hz _ he
  exact (hz he).elim

theorem test_shape {l : ℝ} {v : Weight} (hl : 0 < l) (hv : evenTerm v 0 ≠ 0) :
    ∀ᶠ q : Point in 𝓝 (0,v), q.1 ≠ 0 → Shape (test l q) := by
  have hu : ∀ᶠ q : Point in 𝓝 (0,v), ∀ x ∈ Icc (-1:ℝ) 1,
      0 < deriv (test l q) x ∧ 0 < iteratedDeriv 3 (test l q) x ∧
      (q.1 ≠ 0 → turn (test l q) x = 0 → 0 < x * iteratedDeriv 2 (test l q) x) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x _
    have hf := (test_reg l).contDiffAt (x:=((0,v),x))
    have hp : 0 < deriv (test l (0,v)) x := by simp only [test_d,zero_mul,add_zero]; positivity
    have h₃ : 0 < iteratedDeriv 3 (test l (0,v)) x := by rw [test_d₃]; positivity
    exact ((joint_deriv hf).continuousAt.eventually (lt_mem_nhds hp)).and
      (((joint_iteratedDeriv hf 3).continuousAt.eventually (lt_mem_nhds h₃)).and
        (test_simple hl hv x))
  have hc (x : ℝ) : ContinuousAt (fun q => test l q x) (0,v) :=
    (test_reg l).continuous.continuousAt.comp_of_eq (f:=fun q => (q,x)) (by fun_prop) rfl
  have ht (x : ℝ) : ContinuousAt (fun q => turn (test l q) x) (0,v) :=
    (continuousAt_const.mul ((joint_deriv ((test_reg l).contDiffAt (x:=((0,v),x)))).continuousAt.comp_of_eq
      (f:=fun q => (q,x)) (by fun_prop) rfl)).sub (hc x)
  filter_upwards [hu,
    (hc (-1)).eventually (gt_mem_nhds (a:=0) (by simp only [test_eq]; linarith)),
    (hc 1).eventually (lt_mem_nhds (a:=0) (by simp only [test_eq]; linarith)),
    (ht (-1)).eventually (gt_mem_nhds (a:=0) (by simp only [test_turn]; linarith)),
    (ht 1).eventually (lt_mem_nhds (a:=0) (by simp only [test_turn]; linarith))]
    with q hu hn hp hn' hp' he
  exact ⟨fun t h => (hu t h).1,fun t h => (hu t h).2.1,hn,hp,hn',hp',fun t h => (hu t h).2.2 he⟩

theorem shape_near :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), Shape (profile (tuned l e)) := by
  have hc : ContinuousAt (fun l => evenTerm (dir l) 0) 0 :=
    even_reg.continuous.continuousAt.comp_of_eq (f:=fun l => (dir l,0))
      (dir_reg.continuousAt.prodMk_nhds continuousAt_const) rfl
  have hn : evenTerm (dir 0) 0 ≠ 0 := by rw [dir_zero,last,evenTerm_unit]; exact p_ne _
  filter_upwards [self_mem_nhdsWithin, (hc.eventually_ne hn).filter_mono nhdsWithin_le_nhds,
    tuned_deriv.filter_mono nhdsWithin_le_nhds,odd_near.filter_mono nhdsWithin_le_nhds]
    with l hl hv hd ho
  have ht : Tendsto (fun e : ℝ => (e,e⁻¹ • (tuned l e).2)) (𝓝[>] 0) (𝓝 (0,dir l)) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds ?_
    have h := (ContinuousLinearMap.snd ℝ ℝ Weight).hasFDerivAt.comp_hasDerivAt 0 hd
    simpa [ho] using h.tendsto_slope_zero_right
  filter_upwards [ht.eventually (test_shape hl hv),self_mem_nhdsWithin] with e he hp
  have hne : e ≠ 0 := ne_of_gt hp
  have h := he hne
  change Shape (profile (l,e • e⁻¹ • (tuned l e).2)) at h
  rw [smul_inv_smul₀ hne,show (l,(tuned l e).2) = tuned l e from rfl] at h
  exact h

theorem select_seed : ∃ z : Param, z.2 = 0 ∧ Initial (line (setting z)) ∧
    Shape (profile (setting z)) ∧ AnalyticAt ℝ setting z ∧
    (∀ᶠ β in 𝓝 (line (setting z)), Inward.Small β) ∧
    ∀ᶠ w in 𝓝 z, ∀ i : Fin 5, row i.val (line (setting w)) = w.2 i := by
  have ht : Tendsto (fun w : ℝ × ℝ => (w,(0:Ctrl))) (𝓝 (0,0)) (𝓝 0) :=
    (show Continuous (fun w : ℝ × ℝ => (w,(0:Ctrl))) by fun_prop).tendsto _
  have hp : Tendsto (line ∘ setting) (𝓝 0) (𝓝 0) :=
    (show Tendsto line (𝓝 0) (𝓝 0) by simpa using line_reg.continuous.tendsto 0).comp setting_near
  have he := ht.eventually ((setting_reg.analyticAt.eventually_analyticAt).and
    ((hp.eventually small_near.eventually_nhds).and setting_rows.eventually_nhds))
  rw [nhds_prod_eq] at he
  obtain ⟨l,hl,hs,hi⟩ := ((he.curry.filter_mono nhdsWithin_le_nhds).and
    (shape_near.and initial_near)).exists
  obtain ⟨e,⟨ha,hb,hc⟩,hg,hj⟩ :=
    ((hl.filter_mono nhdsWithin_le_nhds).and (hs.and hi)).exists
  exact ⟨((l,e),0),rfl,hj,hg,ha,hb,hc⟩

end AbelChebyshev.Seed
end

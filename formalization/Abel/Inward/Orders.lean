module

public import Abel.Inward.Physical
public import Abel.Smooth.Leading
public import Abel.Smooth.Division

/-!
# From the comparison to the order of the physical displacement
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Inward
open Arc Smooth

variable {T : ℝ} {b : C(ℝ,ℝ)} {β : Line} {x : ℝ} {n : ℕ} {g : Arc 1}

theorem Valid.analytic (hg : Valid g) (x : ℝ) : AnalyticAt ℝ (terminal g) x :=
  regular_slice (hg.terminal_reg x)

theorem terminal_zero (g : Arc 1) : terminal g 0 = 0 := by
  unfold terminal endpoint
  rw [(ivp_zero _ _ _).flow_eq]
  rfl

theorem terminal_one (g : Arc 1) : deriv (terminal g) 0 = 1 := by
  have h : ExistsOn one_pos (0,cubic,-g) := ⟨_,ivp_zero _ _ _⟩
  change deriv (fun x => flow one_pos (x,cubic,-g) (stop one_pos)) 0 = 1
  rw [(h.eval_deriv _).deriv]
  simp [(ivp_zero one_pos cubic (-g)).flow_eq,Arc.slope]

theorem Valid.terminal_two (hg : Valid g) :
    iteratedDeriv 2 (terminal g) 0 = -2 * total one_pos g := by
  let H := reduced one_pos cubic (-g)
  have ha := hg.analytic 0
  have hb : AnalyticAt ℝ H 0 := (hg.existsOn 0).reduced_analytic
  have he : terminal g - id =ᶠ[𝓝 0] (fun x => x * (terminal g x * H x)) :=
    Eventually.of_forall fun x => (hg.existsOn x).reduced_identity.trans (mul_assoc _ _ _)
  have hh := he.iteratedDeriv_eq 2
  rw [iteratedDeriv_sub ha.contDiffAt contDiffAt_id,
    mul_x_deriv (n:=1) (f:=fun x => terminal g x * H x) (ha.mul hb).contDiffAt,
    iteratedDeriv_one,deriv_fun_mul ha.differentiableAt hb.differentiableAt,
    terminal_one,terminal_zero,show H 0 = -total one_pos g by simp [H,reduced_zero],
    show iteratedDeriv 2 (id : ℝ → ℝ) 0 = 0 by simp [iteratedDeriv_id]] at hh
  norm_num at hh
  linarith

theorem Small.gap_two (hβ : Small β) :
    iteratedDeriv 2 (gap β) 0 = 2 * contrast β zero := by
  rw [gap,iteratedDeriv_sub (hβ.l.analytic _).contDiffAt (hβ.r.analytic _).contDiffAt,
    hβ.l.terminal_two,hβ.r.terminal_two,hβ.contrast_zero]
  ring

theorem Small.origin (hβ : Small β) (hp : 0 < contrast β zero) :
    analyticOrderAt (gap β) 0 = ↑(2:ℕ) := by
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hβ.analytic _)]
  refine ⟨fun j hj => ?_,by rw [hβ.gap_two]; positivity⟩
  rw [gap,iteratedDeriv_sub (hβ.l.analytic _).contDiffAt (hβ.r.analytic _).contDiffAt]
  interval_cases j <;> simp [terminal_zero,terminal_one]

theorem InwardMatch.factor (hm : InwardMatch (restrict b)) (ht : 0 < T) (x : ℝ) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f x ∧ 0 < f x ∧
      gap (restrict b) = displacement T (A T) (B T b) * f := by
  let g := right (restrict b)
  let X := fun t => flow one_pos (t,cubic,-g)
  let F := AbelChebyshev.terminal T (A T) (B T b)
  refine ⟨fun t => Real.exp (total one_pos (Arc.slope cubic (-g) (X (F t)) (X t))),
    ?_,Real.exp_pos _,?_⟩
  · have hF : AnalyticAt ℝ F x := (facts ht b).2.2.2.2.1 x (hm.joins ht x).1
    have hX (t : ℝ) : AnalyticAt ℝ X t := (hm.small.r.existsOn t).fixed.1
    have ha := (hX (F x)).comp hF
    have hb := hX x
    have hd : AnalyticAt ℝ (fun t => Arc.slope cubic (-g) (X (F t)) (X t)) x :=
      (analyticAt_const.mul (((ha.pow 2).add (ha.mul hb)).add (hb.pow 2))).add
        (analyticAt_const.mul (ha.add hb))
    exact analyticAt_rexp.comp (((total one_pos).analyticAt _).comp hd)
  · ext y
    rw [gap,Pi.sub_apply,(hm.joins ht y).2]
    exact (hm.small.r.existsOn (F y)).flow_ivp.diff (hm.small.r.existsOn y).flow_ivp (stop one_pos)

theorem InwardMatch.order (hm : InwardMatch (restrict b)) (ht : 0 < T)
    (hn : 0 < n) (ho : analyticOrderAt (gap (restrict b)) x = n) :
    AtOrder T (A T) (B T b) x n ∧
    ∃ c : ℝ, 0 < c ∧ iteratedDeriv n (gap (restrict b)) x =
      iteratedDeriv n (displacement T (A T) (B T b)) x * c := by
  obtain ⟨f,hf,hp,he⟩ := hm.factor ht x
  have hd := (hm.joins ht x).1
  have ha := (facts ht b).analytical x hd
  rw [he,analyticOrderAt_mul ha hf,hf.analyticOrderAt_eq_zero.mpr hp.ne',add_zero] at ho
  refine ⟨(facts ht b).exactOrder.mpr ⟨hd,hn,ho⟩,f x,hp,?_⟩
  rw [he,leading_mul ha hf ho.ge]

theorem InwardMatch.origin (hm : InwardMatch (restrict b)) (ht : 0 < T)
    (hp : 0 < contrast (restrict b) zero) :
    AtOrder T (A T) (B T b) 0 2 ∧ leadingSign T (A T) (B T b) 0 2 = 1 := by
  obtain ⟨ho,c,hc,he⟩ := hm.order ht (by decide) (hm.small.origin hp)
  rw [hm.small.gap_two] at he
  refine ⟨ho,Real.sign_of_pos (div_pos ?_ (by positivity))⟩
  exact pos_of_mul_pos_left (he ▸ mul_pos two_pos hp) hc.le

end AbelChebyshev.Inward
end

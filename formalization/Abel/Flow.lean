module

public import Abel.Volterra

/-!
# Solutions, uniqueness and joint analyticity on the domain of existence

The arguments use only continuity of the two time profiles. In particular
the time variable is never adjoined to an autonomous analytic system.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace AbelChebyshev.Arc
variable {T : ℝ} (h : 0 < T) (a b : Arc T)

/-- The path version of the initial value problem. -/
def IVP (r : ℝ) (x : Arc T) : Prop :=
  x (start h) = r ∧ D h x (a*x^3 + b*x^2)

def ExistsOn (p : Data T) : Prop := ∃ x, IVP h p.2.1 p.2.2 p.1 x

/-- Choice of the whole path, padded by the zero path off the domain. -/
def flow (p : Data T) : Arc T :=
  open Classical in if hp : ExistsOn h p then hp.choose else 0

def slope (x y : Arc T) : Arc T := a * (x^2 + x*y + y^2) + b * (x+y)

variable {h a b} {x y : Arc T} {r s : ℝ} {p : Data T}

theorem IVP.iff_residual :
    IVP h a b r x ↔ residual h ((r,a,b),x) = 0 := by
  unfold residual
  change _ ↔ x - prim h (a*x^3 + b*x^2) - scalar T r = 0
  rw [sub_eq_zero, sub_eq_iff_eq_add']
  constructor
  · rintro ⟨hs, hd⟩
    ext t
    rw [ContinuousMap.add_apply, hd.integral, hs, scalar_apply]
    ring
  · intro he
    refine ⟨by rw [he]; simp, ?_⟩
    have hed := ((D_prim h (a*x^3 + b*x^2)).add (D_scalar h r)).congr (add_zero _)
    rwa [← he] at hed

theorem IVP.diff (hx : IVP h a b r x) (hy : IVP h a b s y)
    (t : Icc (0 : ℝ) T) :
    x t - y t = (r-s) * Real.exp (prim h (slope a b x y) t) := by
  have hd : D h (x-y) (slope a b x y * (x-y)) :=
    (hx.2.sub hy.2).congr (by unfold slope; ring)
  simpa only [ContinuousMap.sub_apply, hx.1, hy.1] using hd.homogeneous t

theorem IVP.unique (hx : IVP h a b r x) (hy : IVP h a b r y) : x = y := by
  ext t
  exact sub_eq_zero.mp (by rw [hx.diff hy t, sub_self, zero_mul])

theorem IVP.mono (hx : IVP h a b r x) (hy : IVP h a b s y)
    (hrs : r ≤ s) (t : Icc (0 : ℝ) T) : x t ≤ y t := by
  rw [← sub_nonneg, hy.diff hx]
  exact mul_nonneg (sub_nonneg.mpr hrs) (Real.exp_pos _).le

theorem IVP.strictMono (hx : IVP h a b r x) (hy : IVP h a b s y)
    (hrs : r < s) (t : Icc (0 : ℝ) T) : x t < y t := by
  rw [← sub_pos, hy.diff hx]
  exact mul_pos (sub_pos.mpr hrs) (Real.exp_pos _)

theorem ivp_zero (h : 0 < T) (a b : Arc T) : IVP h a b 0 0 := by
  rw [IVP.iff_residual]
  simp [residual]

theorem IVP.nonzero (hx : IVP h a b r x) (hr : r ≠ 0)
    (t : Icc (0 : ℝ) T) : x t ≠ 0 := by
  rcases hr.lt_or_gt with hr|hr
  · exact (hx.strictMono (ivp_zero h a b) hr t).ne
  · exact ((ivp_zero h a b).strictMono hx hr t).ne'

theorem ExistsOn.flow_ivp (hp : ExistsOn h p) : IVP h p.2.1 p.2.2 p.1 (flow h p) := by
  rw [flow, dite_eq_left hp]
  exact hp.choose_spec

theorem IVP.flow_eq (hx : IVP h a b r x) : flow h (r,a,b) = x :=
  (ExistsOn.flow_ivp (p := (r,a,b)) ⟨x,hx⟩).unique hx

theorem ExistsOn.local_solution (hp : ExistsOn h p) :
    AnalyticAt ℝ (flow h) p ∧ ∀ᶠ q in 𝓝 p, ExistsOn h q := by
  have hr : residual h (p,flow h p) = 0 := IVP.iff_residual.mp hp.flow_ivp
  obtain ⟨ψ,ha,_,he⟩ := local_path h hr
  have hi : ∀ᶠ q in 𝓝 p, IVP h q.2.1 q.2.2 q.1 (ψ q) :=
    he.mono fun _ e => IVP.iff_residual.mpr e
  exact ⟨ha.congr (hi.mono fun _ e => e.flow_eq.symm), hi.mono fun _ e => ⟨_,e⟩⟩

theorem ExistsOn.analytic (hp : ExistsOn h p) : AnalyticAt ℝ (flow h) p :=
  hp.local_solution.1

theorem ExistsOn.fixed (hp : ExistsOn h (r,a,b)) :
    AnalyticAt ℝ (fun s => flow h (s,a,b)) r ∧ ∀ᶠ s in 𝓝 r, ExistsOn h (s,a,b) := by
  have ha : ContDiffAt ℝ ω (fun s => (s,a,b)) r := by fun_prop
  exact ⟨hp.analytic.comp (f := fun s => (s,a,b)) ha.analyticAt, ha.continuousAt.eventually hp.local_solution.2⟩

/-- Derivative in the original initial coordinate, at every observation time. -/
theorem ExistsOn.eval_deriv (hp : ExistsOn h (r,a,b)) (t : Icc (0 : ℝ) T) :
    HasDerivAt (fun s => flow h (s,a,b) t)
      (Real.exp (prim h (slope a b (flow h (r,a,b)) (flow h (r,a,b))) t)) r := by
  let X := fun s => flow h (s,a,b)
  let L := fun s => Real.exp (prim h (slope a b (X s) (X r)) t)
  have hd : DifferentiableAt ℝ X r := hp.fixed.1.differentiableAt
  have dl : DifferentiableAt ℝ L r := by
    change DifferentiableAt ℝ
      (fun s => Real.exp (ContinuousMap.evalCLM ℝ t (prim h (slope a b (X s) (X r))))) r
    unfold slope
    fun_prop
  have hl := (((hasDerivAt_id' r).sub_const r).mul dl.hasDerivAt).add_const (X r t)
  simp only [sub_self, one_mul, zero_mul, add_zero] at hl
  apply hl.congr_of_eventuallyEq
  filter_upwards [hp.fixed.2] with s hs
  exact (sub_eq_iff_eq_add.mp (hs.flow_ivp.diff hp.flow_ivp t))

section Representatives
variable {A B z : ℝ → ℝ} {hA : ContinuousOn A (Icc 0 T)} {hB : ContinuousOn B (Icc 0 T)}

theorem of_solves (h : 0 < T) (hA : ContinuousOn A (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T)) (hz : Solves T A B r z) :
    IVP h (ofOn hA) (ofOn hB) r (ofOn hz.2.1) := by
  refine ⟨hz.1, fun t ht => ?_⟩
  rw [extend_at h _ ht]
  apply (hz.2.2 t ht).congr
  · intro u hu
    rw [extend_at h _ hu]; rfl
  · rw [extend_at h _ ht]; rfl

theorem IVP.solves (hx : IVP h (ofOn hA) (ofOn hB) r x) :
    Solves T A B r (extend h x) := by
  refine ⟨(extend_start h x).trans hx.1, (continuous_extend h x).continuousOn, fun t ht => ?_⟩
  have hd := hx.2 t ht
  rw [extend_at h _ ht] at hd
  rw [extend_at h _ ht]
  exact hd

theorem domain_iff (h : 0 < T) (hA : ContinuousOn A (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T)) :
    r ∈ domain T A B ↔ ExistsOn h (r,ofOn hA,ofOn hB) := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_, of_solves h hA hB hz⟩
  · rintro ⟨x,hx⟩
    exact ⟨_, IVP.solves (hA := hA) (hB := hB) hx⟩

theorem unique_solves (h : 0 < T) (hA : ContinuousOn A (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T)) {w : ℝ → ℝ}
    (hz : Solves T A B r z) (hw : Solves T A B r w) : EqOn z w (Icc 0 T) := by
  intro t ht
  exact DFunLike.congr_fun ((of_solves h hA hB hz).unique (of_solves h hA hB hw)) ⟨t, ht⟩

theorem solves_terminal (h : 0 < T) (hA : ContinuousOn A (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T)) (hz : Solves T A B r z) :
    z T = terminal T A B r := by
  have he : ∃ w, Solves T A B r w := ⟨_,hz⟩
  rw [terminal, dite_eq_left he]
  exact unique_solves h hA hB hz he.choose_spec (stop h).property

theorem terminal_eq (h : 0 < T) (hA : ContinuousOn A (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T)) :
    terminal T A B = fun r => flow h (r,ofOn hA,ofOn hB) (stop h) := by
  funext r
  by_cases hp : ExistsOn h (r,ofOn hA,ofOn hB)
  · exact (solves_terminal h hA hB (IVP.solves (hA := hA) (hB := hB) hp.flow_ivp)).symm.trans (extend_stop _ _)
  · have hn : ¬∃ x, Solves T A B r x := mt (domain_iff h hA hB).mp hp
    rw [flow, dite_eq_right hp, terminal, dite_eq_right hn]; rfl

end Representatives
end AbelChebyshev.Arc
end

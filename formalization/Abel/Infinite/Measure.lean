module

public import Abel.Infinite.Normalize

/-!
# From limiting coordinates to observations of the whole solution

For a fixed positive z the divided observation is regular on all good
arcs, even for profiles without a gap in their support at time zero.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc Smooth

structure Aim (F : ℝ → ℝ) (T : Branches) : Prop where
  reg : ∀ x, AnalyticAt ℝ F x
  ends : ∀ i, AnalyticAt ℝ (T i) 0
  agree : ∀ i, ∀ᶠ z in 𝓝[>] 0, F (central i z) = T i z

def quotient (F : ℝ → ℝ) (i : Bool) (m : ℕ) (u : Arc 1) (z : ℝ) :=
  (observed 0 u (central i z) - F (central i z)) / z^m

def measure (F : ℝ → ℝ) (i : Bool) (m l : ℕ) (z : ℝ) (u : Arc 1) : Jets l :=
  fun j => factor m j.val * iteratedDeriv j.val (quotient F i m u) z

variable {d z : ℝ} {g : Profile} {i : Bool} {T : Branches} {F : ℝ → ℝ} {m l : ℕ}

theorem Aim.quotient_reg (ha : Aim F T) (hg : Good g) (hz : 0 < z) (i : Bool) (m : ℕ) :
    ContDiffAt ℝ ω (Function.uncurry (quotient F i m)) (slice g,z) := by
  have hc := (central_analytic i hz).contDiffAt (n:=ω) |>.comp
    (f:=Prod.snd) (slice g,z) contDiffAt_snd
  exact (((observed_regular hg le_rfl one_pos _).comp
    (f:=fun v : Arc 1 × ℝ => (v.1,central i v.2)) (slice g,z)
    (contDiffAt_fst.prodMk hc)).sub ((ha.reg _).contDiffAt.comp (slice g,z) hc)).div
      (contDiffAt_snd.pow m) (pow_ne_zero _ hz.ne')

theorem Aim.regular (ha : Aim F T) (hz : 0 < z) (i : Bool) (m l : ℕ) :
    Regular (measure F i m l z) := by
  intro g hg
  apply contDiffAt_pi.mpr
  intro j
  exact contDiffAt_const.mul ((iteratedDeriv_parameter (ha.quotient_reg hg hz i m)
    j.val).of_le (by simp))

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {O : Arc 1 → Y} {S : Finset Row} {G : Targets Y S × Jets l → Profile}

theorem Chart.low_eq (h : Chart O S d T i m l G) (hs : ∀ n, (i,n) ∈ S ↔ n < m) :
    ∀ᶠ v in 𝓝 (0:Jets l), ∀ n < m, reading d (i,n) (slice (G (0,v))) = requested T (i,n) := by
  have hh : Tendsto (fun v : Jets l => ((0:Targets Y S),v)) (𝓝 0) (𝓝 0) :=
    (show ContinuousAt (fun v : Jets l => ((0:Targets Y S),v)) 0 by fun_prop).tendsto
  filter_upwards [hh.eventually h.old] with v hv
  intro n hn
  have hj := (hs n).mpr hn
  have he := congrFun (congrArg Prod.snd hv) ⟨(i,n),hj⟩
  simpa only [Prod.snd_add,Pi.add_apply,Prod.snd_zero,Pi.zero_apply,
    add_zero,← h.low _ hj] using! he

theorem Chart.quotient_eq (h : Chart O S d T i m l G) (hs : ∀ n, (i,n) ∈ S ↔ n < m)
    (ha : Aim F T) :
    ∀ᶠ v : ℝ × Jets l in 𝓝 0, 0 < v.1 →
      quotient F i m (slice (G (0,v.2))) v.1 =
        drop m (diffEnd d i T (slice (G (0,v.2)))) v.1 := by
  have hh : Tendsto (fun v : ℝ × Jets l => ((0:Targets Y S),v.2)) (𝓝 0) (𝓝 0) :=
    (show ContinuousAt (fun v : ℝ × Jets l => ((0:Targets Y S),v.2)) 0 by fun_prop).tendsto
  have ht := ((h.family.at.1.regular.continuousAt.tendsto.comp hh).prodMk_nhds
    (continuous_fst.tendsto (0:ℝ × Jets l)))
  have he := ht.eventually (conditional_factor (diffEnd_reg h.family.at.2 (ha.ends i)) m)
  have hb := (continuous_fst.tendsto (0:ℝ × Jets l)).eventually (eventually_nhdsWithin_iff.mp
    ((central_out i h.family.at.2.pos).and (ha.agree i)))
  filter_upwards [hh.eventually h.family,he,hb,(continuous_snd.tendsto (0:ℝ × Jets l)).eventually
    (h.low_eq hs)] with v hg he hb hv hz
  obtain ⟨h₁,h₂⟩ := hb hz
  have hq := hg.2
  dsimp only [Function.comp_apply] at he
  have hz' := he (diffEnd_slice hq (ha.ends i)) (fun n hn => by
    rw [diffEnd_deriv hq (ha.ends i),hv n hn,sub_self])
  rw [quotient,observed_eq (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩),
    hq.good.split le_rfl hq.pos hq.lt,hq.out_eq le_rfl hq.pos le_rfl,h₁,h₂]
  rw [diffEnd,Pi.sub_apply,outer_eq ⟨hq.pos.le,hq.lt.le⟩,escape] at hz'
  rw [diffEnd,outer_eq ⟨hq.pos.le,hq.lt.le⟩,hz',mul_div_cancel_left₀ _ (pow_ne_zero _ hz.ne')]

theorem Chart.measure_eq (h : Chart O S d T i m l G) (hs : ∀ n, (i,n) ∈ S ↔ n < m)
    (ha : Aim F T) :
    ∀ᶠ v : ℝ × Jets l in 𝓝 0, 0 < v.1 →
      measure F i m l v.1 (slice (G (0,v.2))) = shifted d i T m l (slice (G (0,v.2))) v.1 := by
  filter_upwards [(h.quotient_eq hs ha).eventually_nhds] with v hv hz
  have hc : ContinuousAt (fun z => (z,v.2)) v.1 := by fun_prop
  have he : quotient F i m (slice (G (0,v.2))) =ᶠ[𝓝 v.1]
      drop m (diffEnd d i T (slice (G (0,v.2)))) := by
    filter_upwards [hc.eventually hv,lt_mem_nhds hz] with z he hz
    exact he hz
  ext j
  rw [measure,shifted,he.iteratedDeriv_eq]

end AbelChebyshev.Infinite
end

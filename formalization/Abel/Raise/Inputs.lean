module

public import Abel.Raise.Response

/-!
# Ordinary coordinates during the shrinking perturbation

The two short arcs tend to zero in the uniform norm. They enter as
independent parameters of the ordinary observations. The even rows
will instead use the short interval calculation.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Raise
open Global Intercept Smooth Inward Pulse

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {K : Set ℂ} {S : Sites} {O : Line → Y} {m n : ℕ} {G : Args Y m → Coeff}
  {u : Controls m} {A : ℝ} {r : ℝ → State Y m}

def inputs (m n : ℕ) (ρ : ℝ) : Exterior :=
  (ρ,arc (piece m n true ρ 0),arc (piece m n false ρ 0))

def augmented (n : ℕ) (G : Args Y m → Coeff) (z : Exterior × State Y m) : Line :=
  let b := G (point z.1.1 z.2)
  arc b + z.2.2.2 • z.1.2.1 + mismatch n b • z.1.2.2

theorem inputs_limit (hm : 5 ≤ m) (hn : m ≤ n) : Tendsto (inputs m n) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
    ((arc_small true hm hn).prodMk_nhds (arc_small false hm hn))

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem augmented_eq (n : ℕ) (G : Args Y m → Coeff) (ρ : ℝ) (v : State Y m) :
    augmented n G (inputs m n ρ,v) = curve n G (ρ,v) := by
  simp [augmented,curve,trial,adjust,inputs]

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
@[simp] theorem augmented_zero (n : ℕ) (G : Args Y m → Coeff) (v : State Y m) :
    augmented n G (0,v) = arc (G (v.1,0)) := by
  simp [augmented,point]

theorem augmented_reg (hg : Plot K G 0) (n : ℕ) (u : Controls m) :
    ContDiffAt ℝ ω (augmented n G) (0,0,u) := by
  let f := fun z : Exterior × State Y m => point z.1.1 z.2
  have hf : ContDiffAt ℝ ω f (0,0,u) :=
    point_reg.contDiffAt.comp (f:=fun z : Exterior × State Y m => (z.1.1,z.2)) (0,0,u) (by fun_prop)
  have he : f (0,0,u) = 0 := by simp [f,point]
  have hh := hg.comp_eq hf he
  exact ((hh.reg.add (contDiffAt_snd.snd.snd.smul contDiffAt_fst.snd.fst))).add
    ((mismatch_reg hh n).smul contDiffAt_fst.snd.snd)

omit [NormedSpace ℝ Y] in
theorem locations (hr : Tendsto r (𝓝[>] 0) (𝓝 (0,u))) :
    Tendsto (fun ρ => (ρ,r ρ)) (𝓝[>] 0) (𝓝 (0,0,u)) :=
  (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hr

theorem curve_limit (hg : Plot K G 0) (hm : 5 ≤ m) (hn : m ≤ n)
    (hr : Tendsto r (𝓝[>] 0) (𝓝 (0,u))) :
    Tendsto (fun ρ => curve n G (ρ,r ρ)) (𝓝[>] 0) (𝓝 (arc (G 0))) := by
  have hh := (augmented_reg hg n u).continuousAt.tendsto
  rw [augmented_zero] at hh
  exact (hh.comp ((inputs_limit hm hn).prodMk_nhds hr)).congr'
    (Eventually.of_forall fun _ => augmented_eq _ _ _ _)

theorem curve_ready (hK : Region K) (hg : Matched K n G 0) (hm : 5 ≤ m) (hn : m ≤ n)
    (hr : Tendsto r (𝓝[>] 0) (𝓝 (0,u))) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ v in 𝓝 (r ρ), Prepared (n+1) (curve n G (ρ,v)) := by
  have hh := (augmented_reg hg.plot n u).continuousAt.tendsto
  rw [augmented_zero] at hh
  have hv := ((inputs_limit hm hn).prodMk_nhds hr).eventually
    (hh.eventually hg.tiny).eventually_nhds
  have hq := (locations hr).eventually
    ((point_lim u.1 u.2).eventually hg.same).eventually_nhds
  filter_upwards [hv,hq,localized_near hK] with ρ hp hq hl
  have hv (v : Exterior) : ContinuousAt (fun x => (v,x)) (r ρ) := by fun_prop
  have hw : ContinuousAt (fun x => (ρ,x)) (r ρ) := by fun_prop
  filter_upwards [(hv _).eventually hp,hw.eventually hq] with v hb he
  have hs := same_adjust hl he m 0 v.2.2
  rw [← augmented_eq]
  refine ⟨hb,lower (trial n G ρ 0 v),upper (trial n G ρ 0 v),?_,?_,hs⟩ <;>
    rw [augmented_eq]
  · exact lower_fits _
  exact upper_fits _

end AbelChebyshev.Raise
end

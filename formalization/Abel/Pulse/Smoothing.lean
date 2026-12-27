module

public import Abel.Pulse.Restore

/-!
# Analytic restoration for the two shrinking pieces
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Pulse
open Global Inward Intercept

abbrev Exterior := ℝ × Line × Line

def external (m n : ℕ) (ρ η : ℝ) : Exterior :=
  (η,arc (piece m n true ρ η),arc (piece m n false ρ η))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → Coeff} {e : E → ℝ} {K : Set ℂ} {m n : ℕ} {p : E} {ρ η : ℝ}

def curves (m n : ℕ) (G : E → Coeff) (e : E → ℝ) (ρ : ℝ) (z : Exterior × E) :=
  adjust m n ρ z.1.1 (e z.2) (G z.2)

def varied (n : ℕ) (G : E → Coeff) (e : E → ℝ) (z : Exterior × E) : Line :=
  arc (G z.2) + e z.2 • z.1.2.1 + mismatch n (G z.2) • z.1.2.2

theorem external_lim (m n : ℕ) (ρ : ℝ) :
    Tendsto (external m n ρ) (𝓝 0) (𝓝 (external m n ρ 0)) :=
  tendsto_id.prodMk_nhds ((arc_limit m n true ρ).prodMk_nhds (arc_limit m n false ρ))

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem varied_eq (m n : ℕ) (G : E → Coeff) (e : E → ℝ) (ρ η : ℝ) (q : E) :
    varied n G e (external m n ρ η,q) = arc (adjust m n ρ η (e q) (G q)) := by
  simp [varied,external,adjust]

theorem varied_reg (hg : Plot K G p) (he : ContDiffAt ℝ ω e p) (n : ℕ) (w : Exterior) :
    ContDiffAt ℝ ω (varied n G e) (w,p) :=
  ((hg.reg.comp (f:=Prod.snd) (w,p) contDiffAt_snd).add
    ((he.comp (f:=Prod.snd) (w,p) contDiffAt_snd).smul contDiffAt_fst.snd.fst)).add
    (((mismatch_reg hg n).comp (f:=Prod.snd) (w,p) contDiffAt_snd).smul contDiffAt_fst.snd.snd)

theorem adjust_plot (h : localized K ρ) (hη : 0 < η) (hg : Plot K G p)
    (he : ContDiffAt ℝ ω e p) (m n : ℕ) :
    Plot K (fun q => adjust m n ρ η (e q) (G q)) p :=
  (hg.add (((piece_nice h hη m n true).constant p).smul he)).add
    (((piece_nice h hη m n false).constant p).smul (mismatch_reg hg n))

theorem curves_reg (h : localized K ρ) (hg : Plot K G p)
    (he : ContDiffAt ℝ ω e p) (m n : ℕ) (w : Exterior) :
    ContDiffAt ℝ ω (Function.uncurry (lower ∘ curves m n G e ρ)) ((w,p),0) ∧
    ContDiffAt ℝ ω (Function.uncurry (upper ∘ curves m n G e ρ)) ((w,p),0) := by
  let x : (Exterior × E) × ℝ := ((w,p),0)
  let a := fun z : (Exterior × E) × ℝ => (z.1.2,z.2)
  let b := fun z : (Exterior × E) × ℝ => (z.1.1.1,z.2)
  have ha : ContDiffAt ℝ ω a x := by unfold a; fun_prop
  have hb : ContDiffAt ℝ ω b x := by unfold b; fun_prop
  have h₁ := he.comp (f:=fun z : (Exterior × E) × ℝ => z.1.2) x contDiffAt_fst.snd
  have h₂ := (mismatch_reg hg n).comp (f:=fun z : (Exterior × E) × ℝ => z.1.2) x contDiffAt_fst.snd
  constructor
  · have hl := ((hg.lower_reg.comp x ha).add
      (h₁.mul ((lower_reg h m n true w.1).comp x hb))).add
        (h₂.mul ((lower_reg h m n false w.1).comp x hb))
    apply hl.congr_of_eventuallyEq
    apply Eventually.of_forall
    intro z
    simp [curves,adjust,Function.uncurry,lower,a,b]; ring
  exact ((hg.upper_reg.comp x ha).add
    (h₁.mul ((upper_reg m n true ρ w.1).comp x hb))).add
      (h₂.mul ((upper_reg m n false ρ w.1).comp x hb))

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [CompleteSpace E]
  {O : Line → Y} {S : Sites}

theorem smooth_stage (h : localized K ρ) (hg : Matched K n G p)
    (he : ContDiffAt ℝ ω e p) (ho : Observe S O) (hl : m+2 ≤ n)
    (hw : Window S (arc (adjust m n ρ 0 (e p) (G p))) 0)
    (hn : row (m+1) (arc (adjust m n ρ 0 (e p) (G p))) ≠ 0)
    (hr : Root (fun q => readings O (m+1) (arc (adjust m n ρ 0 (e q) (G q)))) p) :
    ∃ r : ℝ → E, Tendsto r (𝓝 0) (𝓝 p) ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      ∃ Q : Stage K S (m+1), Q.base = adjust m n ρ η (e (r η)) (G (r η)) := by
  let w := external m n ρ
  have hv (η q) : varied n G e (w η,q) = arc (adjust m n ρ η (e q) (G q)) :=
    varied_eq m n G e ρ η q
  have hh := curves_reg h hg.plot he m n (w 0)
  obtain ⟨_,hu⟩ := proxy (varied_reg hg.plot he n (w 0)) hh.1 hh.2 (hv 0 p)
    (by rw [hv]; exact hw.tiny)
  apply hu.restore (w:=w) ho (n:=n+1) (by omega) (external_lim m n ρ) hv
  · filter_upwards [continuousAt_snd.eventually hg.same] with z hz
    exact same_adjust h hz _ _ _
  · filter_upwards [continuousAt_snd.eventually hg.plot.near,
      continuousAt_snd.eventually (he.eventually (by simp))] with z hg he hp
    exact adjust_plot h hp hg he _ _
  · rwa [hv]
  · rwa [hv]
  exact hr.congr (Eventually.of_forall fun q => congrArg (readings O (m+1)) (hv 0 q))

end AbelChebyshev.Pulse
end

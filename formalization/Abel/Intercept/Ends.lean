module

public import Abel.Intercept.Parity

/-!
# Endpoint observations of a family

Each side uses an independent intercept and regular section.
The real coefficient arc controls the flow after the section.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Intercept
open Arc Inward

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : E → Line} {f g : E → ℝ → ℝ} {p : E}

def Ends (f g : E → ℝ → ℝ) (b : E → Line) (p : E) : Prop :=
  AnalyticAt ℝ (Function.uncurry f) (p,0) ∧ AnalyticAt ℝ (Function.uncurry g) (p,0) ∧
  AnalyticAt ℝ b p ∧ ∀ᶠ q in 𝓝 p, Small (b q) ∧ Fits (f q) (left (b q)) ∧ Fits (g q) (right (b q))

theorem Ends.trace [CompleteSpace E] (h : Ends f g b p) :
    ∃ U, Trace (fun q => Inward.D (b q)) U p := by
  let A : E → ℝ := fun _ => 1
  have hl : Germ A f p := ⟨analyticAt_const,h.1⟩
  have hr : Germ A g p := ⟨analyticAt_const,h.2.1⟩
  have he := h.2.2.2
  have h₁ := hl.frame.sectionAt.trace (b:=fun q => left (b q)) rfl
    (he.mono fun _ h => h.1.l) (he.mono fun _ h => h.2.1) ((left.analyticAt _).comp h.2.2.1)
  have h₂ := hr.frame.sectionAt.trace (b:=fun q => right (b q)) rfl
    (he.mono fun _ h => h.1.r) (he.mono fun _ h => h.2.2) ((right.analyticAt _).comp h.2.2.1)
  exact ⟨fun q => hl.frame.sectionAt.entry q (left (b q)) -
    hr.frame.sectionAt.entry q (right (b q)),h₁.reg.sub h₂.reg,
    (h₁.eq.and h₂.eq).mono fun _ h hp => congrArg₂ (·-·) (h.1 hp) (h.2 hp)⟩

theorem Ends.row_reg [CompleteSpace E] (h : Ends f g b p) (j : ℕ) :
    ContDiffAt ℝ ω (fun q => row j (b q)) p := by
  obtain ⟨_,hu⟩ := h.trace
  exact hu.jet_reg _

theorem Ends.row_family [CompleteSpace E] (h : Ends f g b p) (m : ℕ) :
    ContDiffAt ℝ ω (fun q => fun j : Fin m => row j.val (b q)) p :=
  contDiffAt_pi.mpr fun j => h.row_reg j.val

variable {β : Line} {n : ℕ}

theorem D_cont (h : Small β) : Continuous (Inward.D β) :=
  (h.l.output_cont.comp rim_cont).sub (h.r.output_cont.comp rim_cont)

theorem first_row {u : ℝ → ℝ} (h : Small β) (he : Extends (Inward.D β) u) :
    row 0 β = difference β high := by
  rw [row,mul_zero,he.jet,taylor_zero,he.value (D_cont h).continuousAt,Inward.D,rim_zero]

theorem Prepared.trace (h : Prepared n β) : Extends (Inward.D β) (continuation (Inward.D β)) := by
  obtain ⟨f,g,hf,hg,hs⟩ := h.matchEnds
  have h₁ := (extend_side hf h.small.l (fixed_germ hs.l).frame.sectionAt).1
  have h₂ := (extend_side hg h.small.r (fixed_germ hs.r).frame.sectionAt).1
  have he : Extends (Inward.D β) _ := h₁.sub h₂
  exact ⟨h.analytic,he.2.trans (he.germ.symm.filter_mono nhdsWithin_le_nhds)⟩

theorem Prepared.high (h : Prepared n β) : row 0 β = 0 ↔ contrast β high = 0 := by
  rw [first_row h.small h.trace,h.small.difference_zero]
  exact or_iff_right (by intro e; have := congrArg Subtype.val e; norm_num [Inward.high,zero] at this)

end AbelChebyshev.Intercept
end

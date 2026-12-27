module

public import Abel.Pulse.Matching
public import Abel.Global.Regular

/-!
# Endpoint observations with independent arc parameters

The real time germs vary analytically near the two endpoints, even at
zero regularization. The full paths only need to vary continuously.
They are first treated as independent variables. The extension agrees
with the actual endpoint difference when the parameters are consistent.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Pulse
open Inward Intercept Global Arc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : E → Line} {G : E → Coeff} {p : E} {U : E → ℝ → ℝ}

structure Proxy (G : E → Coeff) (b : E → Line) (U : E → ℝ → ℝ) (p : E) : Prop where
  consistent : b p = arc (G p)
  arcs : ContDiffAt ℝ ω b p
  reg : ContDiffAt ℝ ω (Function.uncurry U) (p,0)
  eq : ∀ᶠ w : E × ℝ in 𝓝 (p,0), b w.1 = arc (G w.1) →
    0 < w.2 → Inward.D (b w.1) w.2 = U w.1 w.2

theorem proxy [CompleteSpace E] (hb : ContDiffAt ℝ ω b p)
    (hl : ContDiffAt ℝ ω (Function.uncurry (lower ∘ G)) (p,0))
    (hr : ContDiffAt ℝ ω (Function.uncurry (upper ∘ G)) (p,0))
    (he : b p = arc (G p)) (ht : Tiny (b p)) :
    ∃ U, Proxy G b U p := by
  let A : E → ℝ := fun _ => 1
  have H₁ : Germ A (lower ∘ G) p := ⟨analyticAt_const,hl.analyticAt⟩
  have H₂ : Germ A (upper ∘ G) p := ⟨analyticAt_const,hr.analyticAt⟩
  let L := H₁.frame.sectionAt
  let R := H₂.frame.sectionAt
  have h₁ := L.ready_inward (β:=left (b p)) rfl (by rw [he]; exact lower_fits _) ht.small.l
  have h₂ := R.ready_inward (β:=right (b p)) rfl (by rw [he]; exact upper_fits _) ht.small.r
  have hc := hb.comp (f:=Prod.fst) (p,(0:ℝ)) contDiffAt_fst
  refine ⟨fun q y => L.entry q (left (b q)) y - R.entry q (right (b q)) y,he,hb,?_,?_⟩
  · exact ((L.entry_reg analyticAt_const h₁).comp
      (f:=fun z : E × ℝ => ((z.1,left (b z.1)),z.2)) (p,0)
      ((contDiffAt_fst.prodMk (left.contDiff.contDiffAt.comp _ hc)).prodMk contDiffAt_snd)).sub
      ((R.entry_reg analyticAt_const h₂).comp
        (f:=fun z : E × ℝ => ((z.1,right (b z.1)),z.2)) (p,0)
        ((contDiffAt_fst.prodMk (right.contDiff.contDiffAt.comp _ hc)).prodMk contDiffAt_snd))
  filter_upwards [L.entry_eq,R.entry_eq,hc.continuousAt.eventually ht] with z hL hR hv he hy
  have hL' := hL hy (left (b z.1)) (by rw [he]; exact lower_fits _)
    (by change ExistsOn _ (_,coeff 1,_); rw [coeff_one]; exact hv.l.existsOn _)
  have hR' := hR hy (right (b z.1)) (by rw [he]; exact upper_fits _)
    (by change ExistsOn _ (_,coeff 1,_); rw [coeff_one]; exact hv.r.existsOn _)
  change run 1 _ _ = _ at hL' hR'
  rw [run,coeff_one] at hL' hR'
  change Inward.Small (b z.1) at hv
  rw [Inward.D,difference,rim_eq hy,← hv.l.output_eq,← hv.r.output_eq]
  exact congrArg₂ (·-·) hL' hR'

namespace Proxy
variable (h : Proxy G b U p)
include h

theorem near :
    ∀ᶠ q in 𝓝 p, b q = arc (G q) → Extends (Inward.D (b q)) (U q) := by
  have he := h.eq
  rw [nhds_prod_eq] at he
  have ht : ContinuousAt (fun q : E => (q,(0:ℝ))) p := by fun_prop
  filter_upwards [ht.eventually (h.reg.eventually (by simp)),he.curry] with q hq he hc
  refine ⟨regular_slice hq,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hp
  exact hy hc hp

theorem center : Extends (Inward.D (b p)) (U p) :=
  h.near.self_of_nhds h.consistent

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Line → Y}
  {S : Sites} {m n : ℕ}

omit h in
def system (O : Line → Y) (m : ℕ) (b : E → Line) (U : E → ℝ → ℝ) (q : E) : Args Y m :=
  (O (b q), fun i => taylor (2*i.val) (U q))

theorem system_reg (ho : Observe S O) (ht : Tiny (b p)) (m : ℕ) :
    ContDiffAt ℝ ω (system O m b U) p :=
  ((ho.reg _ ht).comp p h.arcs).prodMk (contDiffAt_pi.mpr fun _ =>
    (iteratedDeriv_parameter h.reg _).div_const _)

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem system_eq (O : Line → Y) (m : ℕ) :
    ∀ᶠ q in 𝓝 p, b q = arc (G q) → system O m b U q = readings O m (b q) :=
  h.near.mono fun _ hv he => Prod.ext rfl (funext fun _ => ((hv he).jet _).symm)

theorem preserve (ho : Observe S O) (hm : m ≤ n)
    (hp : ∀ᶠ q in 𝓝 p, b q = arc (G q) → Prepared n (b q))
    (hw : Window S (b p) 0) (hz : readings O m (b p) = 0) (hn : row m (b p) ≠ 0) :
    ∀ᶠ q in 𝓝 p, b q = arc (G q) → readings O m (b q) = 0 →
      Window S (b q) 0 ∧ row m (b q) ≠ 0 := by
  have rows {q : E} (he : readings O m (b q) = 0) (i) (hi : i < m) : row i (b q) = 0 :=
    congrFun (congrArg Prod.snd he) ⟨i,hi⟩
  have hx := (hp.self_of_nhds h.consistent).exact_order hm (rows hz) hn h.center
  obtain ⟨V,hV,W,hW,hu⟩ := mem_nhds_prod_iff.mp ((stable_contact h.reg hx).and h.eq)
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp hW
  have ht : taylor (2*m) (U p) ≠ 0 := (h.center.jet _).symm ▸ hn
  have hc : ContinuousAt (fun q => taylor (2*m) (U q)) p :=
    ((iteratedDeriv_parameter h.reg (2*m)).div_const _).continuousAt
  filter_upwards [hV,hp,h.near,h.arcs.continuousAt.eventually (hw.persist ho.finite hd),
    hc.eventually_ne ht] with q hq hp he hw hl ha hz
  have hv := (hp ha).vanish_of_extends hm (rows hz) (he ha)
  have h₁ := hw ((ho.zero _).mp (congrArg Prod.fst hz))
  refine ⟨⟨h₁.tiny,h₁.sep,h₁.exact,?_⟩,fun e => hl (((he ha).jet _).symm.trans e)⟩
  intro x hx _ he
  rcases le_or_gt d x with hd|hd
  · exact h₁.clear x hx hd he
  have hw : x ∈ W := hsub (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx])
  have hv' := hu (a:=(q,x)) ⟨hq,hw⟩
  exact (hx.ne' ((hv'.1 hv).2 ((hv'.2 ha hx).symm.trans he))).elim

end Proxy
end AbelChebyshev.Pulse
end

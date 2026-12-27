module

public import Abel.Global.Scaling
public import Abel.Finite.Stability

/-!
# Ordinary contacts of the inward difference

A node is specified in positive reciprocal amplitude. All derivatives
at such nodes are ordinary derivatives, continuous in the whole time arc.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global
open Inward Intercept

abbrev Sites := Set (ℝ × ℕ)

def Tiny (β : Line) := ∀ᶠ γ in 𝓝 β, Inward.Small γ

def pin (k : ℕ) (f : ℝ → ℝ) (x : ℝ) : Vec k :=
  fun j => iteratedDeriv j.val f x

def Pins (S : Sites) (β : Line) :=
  ∀ p ∈ S, pin p.2 (Inward.D β) p.1 = 0

def Exact (S : Sites) (β : Line) :=
  ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ analyticOrderAt (Inward.D β) p.1 = p.2

def Clear (S : Sites) (β : Line) (d : ℝ) :=
  ∀ h : ℝ, 0 < h → d ≤ h → Inward.D β h = 0 → ∃ k, (h,k) ∈ S

def Separate (β : Line) := ∀ r : Coord, r.val ≤ 0 → 0 < contrast β r

structure Window (S : Sites) (β : Line) (d : ℝ) : Prop where
  tiny : Tiny β
  sep : Separate β
  exact : Exact S β
  clear : Clear S β d

variable {S : Sites} {β : Line} {d h : ℝ} {k : ℕ} {f : ℝ → ℝ}

theorem pin_zero : pin k f h = 0 ↔ ∀ j < k, iteratedDeriv j f h = 0 :=
  ⟨fun e i hi => congrFun e ⟨i,hi⟩,fun e => funext fun i => e i.val i.isLt⟩

theorem pin_reg {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Y → ℝ → ℝ} {p : Y} (hf : ContDiffAt ℝ ω (Function.uncurry F) (p,h)) (k : ℕ) :
    ContDiffAt ℝ ω (fun q => pin k (F q) h) p :=
  contDiffAt_pi.mpr fun j => iteratedDeriv_parameter hf j.val

namespace Tiny
theorem small (hb : Tiny β) : Inward.Small β := hb.self_of_nhds
theorem near (hb : Tiny β) : ∀ᶠ γ in 𝓝 β, Tiny γ := hb.eventually_nhds

theorem reg (hb : Tiny β) (hh : 0 < h) :
    ContDiffAt ℝ ω (Function.uncurry Inward.D) (β,h) := by
  have hc := (hb.small.gap_reg (1/h)).comp (f:=fun z : Line × ℝ => (z.1,1/z.2))
    (β,h) (by fun_prop (disch:=exact hh.ne'))
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually hb,continuousAt_snd.eventually (lt_mem_nhds hh)]
    with z hz ht
  exact hz.D_eq ht

theorem analytic (hb : Tiny β) (hh : 0 < h) : AnalyticAt ℝ (Inward.D β) h :=
  regular_slice (hb.reg hh)

theorem order_eq (hb : Tiny β) (hh : 0 < h) :
    analyticOrderAt (Inward.D β) h = analyticOrderAt (gap β) (1/h) := by
  have he : Inward.D β =ᶠ[𝓝 h] gap β ∘ (fun t => 1/t) :=
    (lt_mem_nhds hh).mono fun _ ht => hb.small.D_eq ht
  have ha : AnalyticAt ℝ (fun t => 1/t) h := analyticAt_const.div analyticAt_id hh.ne'
  have hd : deriv (fun t : ℝ => 1/t) h ≠ 0 := by
    simp only [one_div,deriv_inv]; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hh.ne'))
  rw [analyticOrderAt_congr he,analyticOrderAt_comp_of_deriv_ne_zero ha hd]

theorem pins (hb : Tiny β) (he : Exact S β) : Pins S β := by
  intro p hp
  obtain ⟨h,_,ho⟩ := he p hp
  exact pin_zero.mpr ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hb.analytic h)).mp ho).1

theorem contrast_cont (hb : Tiny β) (r : Coord) :
    ContinuousAt (fun z : Line × Coord => contrast z.1 z.2) (β,r) := by
  have hc := hb.small.contrast_reg.continuousAt
  exact continuous_eval.continuousAt.comp_of_eq
    ((hc.comp_of_eq (f:=Prod.fst) continuousAt_fst rfl).prodMk_nhds continuousAt_snd) rfl

theorem persist_sep (hb : Tiny β) (hs : Separate β) :
    ∀ᶠ γ in 𝓝 β, Separate γ := by
  change ∀ᶠ γ in 𝓝 β, ∀ r ∈ {r : Coord | r.val ≤ 0}, 0 < contrast γ r
  apply (isClosed_le continuous_subtype_val continuous_const).isCompact.eventually_forall_of_forall_eventually
  intro r hr
  exact (hb.contrast_cont r).eventually (lt_mem_nhds (hs r hr))

theorem large (hb : Tiny β) (hs : Separate β) :
    ∃ H : ℝ, ∀ᶠ γ in 𝓝 β, ∀ h : ℝ, H ≤ h → 0 < h → 0 < Inward.D γ h := by
  have ht : Tendsto (fun t : ℝ => coord (1/t)) atTop (𝓝 zero) := by
    simpa only [coord_zero] using! coord_cont.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop (show Tendsto (id : ℝ → ℝ) atTop atTop from tendsto_id)
        (a:=(1:ℝ)))
  have hp := ((tendsto_fst (f:=𝓝 β) (g:=atTop (α:=ℝ))).prodMk_nhds
    (ht.comp tendsto_snd)).eventually
    ((hb.contrast_cont zero).eventually (lt_mem_nhds (hs zero le_rfl)))
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp hp
  obtain ⟨H,hH⟩ := eventually_atTop.1 hV
  refine ⟨H,?_⟩
  filter_upwards [hb,hU] with γ hg hu t ht th
  rw [hg.D_eq th,hg.gap_eq]
  exact hg.difference_pos (by rw [← coord_zero]; apply coord_inj.ne; positivity)
    (h (a:=(γ,t)) ⟨hu,hH t ht⟩)
end Tiny

namespace Window

variable (w : Window S β 0)
include w

theorem persist_exact (hs : S.Finite) : ∀ᶠ γ in 𝓝 β, Pins S γ → Exact S γ := by
  have hi : ∀ᶠ γ in 𝓝 β, ∀ p ∈ S, Pins S γ →
      0 < p.1 ∧ 0 < p.2 ∧ analyticOrderAt (Inward.D γ) p.1 = p.2 := by
    apply hs.eventually_all.mpr
    intro p hp
    obtain ⟨hh,hk,ho⟩ := w.exact p hp
    have ht : ContinuousAt (fun γ => (γ,p.1)) β := by fun_prop
    filter_upwards [ht.eventually (stable_contact (w.tiny.reg hh) ho)] with γ hg hp'
    exact ⟨hh,hk,(hg (pin_zero.mp (hp' p hp))).1⟩
  exact hi.mono fun _ h hj p hp => h p hp hj

theorem persist_compact (hd : 0 < d) (H : ℝ) :
    ∀ᶠ γ in 𝓝 β, ∀ h ∈ Icc d H, Pins S γ → Inward.D γ h = 0 → ∃ k, (h,k) ∈ S := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro h hh
  have hp := hd.trans_le hh.1
  have hf := w.tiny.reg hp
  by_cases e : Inward.D β h = 0
  · obtain ⟨k,hk⟩ := w.clear h hp hp.le e
    filter_upwards [stable_contact hf (w.exact (h,k) hk).2.2] with z hz hj he
    have hu := (hz (pin_zero.mp (hj (h,k) hk))).2 he
    exact ⟨k,hu.symm ▸ hk⟩
  filter_upwards [hf.continuousAt.eventually_ne e] with z hz _ he
  exact (hz he).elim

theorem persist (hs : S.Finite) (hd : 0 < d) :
    ∀ᶠ γ in 𝓝 β, Pins S γ → Window S γ d := by
  obtain ⟨H,hH⟩ := w.tiny.large w.sep
  filter_upwards [w.tiny.near,w.tiny.persist_sep w.sep,w.persist_exact hs,
    w.persist_compact hd H,hH] with γ ht hg he hu hv hp
  refine ⟨ht,hg,he hp,fun h hh hr hz => ?_⟩
  rcases le_total h H with h₁|h₁
  · exact hu h ⟨hr,h₁⟩ hp hz
  exact ((hv h h₁ hh).ne' hz).elim

end Window

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Observe (S : Sites) (O : Line → Y) : Prop where
  finite : S.Finite
  reg : ∀ β, Tiny β → ContDiffAt ℝ ω O β
  zero : ∀ β, O β = 0 ↔ Pins S β

theorem observe_nil : Observe ∅ (fun _ => (0:Vec 0)) :=
  ⟨finite_empty,fun _ _ => contDiffAt_const,fun _ => by simp [Pins]⟩

def extend (O : Line → Y) (h : ℝ) (k : ℕ) (β : Line) := (O β,pin k (Inward.D β) h)

theorem Observe.extend {O : Line → Y} (ho : Observe S O) (hh : 0 < h) (k : ℕ) :
    Observe (insert (h,k) S) (Global.extend O h k) := by
  refine ⟨ho.finite.insert _,fun β hb => (ho.reg β hb).prodMk (pin_reg (hb.reg hh) _),?_⟩
  intro β
  simp only [Global.extend,Prod.mk_eq_zero,ho.zero,Pins,forall_mem_insert]
  exact and_comm

end AbelChebyshev.Global
end

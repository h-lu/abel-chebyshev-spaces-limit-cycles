module

public import Abel.Global.Exclusion
public import Abel.Smooth.Profile
public import Mathlib.Analysis.Complex.Basic

/-!
# Finite analytic families with complex extensions

The real profile is defined on the entire real line. For each finite
family we keep a common open set of holomorphy around the real axis
and the previously chosen compact set. Only the restricted real profile
in the sup norm enters the ordinary flow.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global
open Inward Intercept Smooth

abbrev Coeff := Profile × (ℂ → ℂ)
def arc (b : Coeff) : Line := restrict b.1

@[simp] theorem arc_add (b c : Coeff) : arc (b+c) = arc b + arc c := map_add Inward.restrict _ _
@[simp] theorem arc_smul (a : ℝ) (b : Coeff) : arc (a • b) = a • arc b := map_smul Inward.restrict _ _

def ComplexDomain (K U : Set ℂ) := IsOpen U ∧ K ⊆ U ∧ ∀ x : ℝ, (x:ℂ) ∈ U

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K U V : Set ℂ}
  {G H : E → Coeff} {p : E} {q : F}

theorem ComplexDomain.inter (h : ComplexDomain K U) (k : ComplexDomain K V) :
    ComplexDomain K (U ∩ V) :=
  ⟨h.1.inter k.1,subset_inter h.2.1 k.2.1,fun x => ⟨h.2.2 x,k.2.2 x⟩⟩

structure OnDomain (U : Set ℂ) (G : E → Coeff) (p : E) : Prop where
  reg : ContDiffAt ℝ ω (arc ∘ G) p
  time : ∀ x : ℝ, ContDiffAt ℝ ω (fun z : E × ℝ => (G z.1).1 z.2) (p,x)
  hol : ∀ z ∈ U, DifferentiableAt ℂ (G p).2 z
  cont : ∀ z ∈ U, ContinuousAt (fun v : E × ℂ => (G v.1).2 v.2) (p,z)
  real : ∀ x : ℝ, (G p).2 x = ↑((G p).1 x)

def Plot (K : Set ℂ) (G : E → Coeff) (p : E) :=
  ∃ U, ComplexDomain K U ∧ ∀ᶠ p' in 𝓝 p, OnDomain U G p'

structure Nice (K : Set ℂ) (b : Coeff) : Prop where
  time : ContDiff ℝ ω b.1
  hol : ∃ U, ComplexDomain K U ∧ DifferentiableOn ℂ b.2 U
  real : ∀ x : ℝ, b.2 x = ↑(b.1 x)

namespace OnDomain
variable (h : OnDomain U G p)

theorem sub (h : OnDomain U G p) (hs : V ⊆ U) : OnDomain V G p :=
  ⟨h.reg,h.time,fun z hz => h.hol z (hs hz),fun z hz => h.cont z (hs hz),h.real⟩

theorem add (h : OnDomain U G p) (k : OnDomain U H p) : OnDomain U (G+H) p := by
  have he : arc ∘ (G+H) = arc ∘ G + arc ∘ H := funext fun _ => arc_add _ _
  refine ⟨by rw [he]; exact h.reg.add k.reg,fun x => (h.time x).add (k.time x),
    fun z hz => (h.hol z hz).add (k.hol z hz),fun z hz => (h.cont z hz).add (k.cont z hz),?_⟩
  intro x; simp [h.real,k.real]

theorem smul (h : OnDomain U G p) {a : E → ℝ} (ha : ContDiffAt ℝ ω a p) :
    OnDomain U (fun v => a v • G v) p := by
  have he : arc ∘ (fun v => a v • G v) = fun v => a v • arc (G v) :=
    funext fun _ => arc_smul _ _
  refine ⟨by rw [he]; exact ha.smul h.reg,
    fun x => (ha.comp (f:=Prod.fst) (p,x) contDiffAt_fst).mul (h.time x),?_,?_,?_⟩
  · intro z hz
    exact (h.hol z hz).const_smul (a p)
  · intro z hz
    exact (ha.continuousAt.comp_of_eq (f:=Prod.fst) continuousAt_fst rfl).smul (h.cont z hz)
  intro x
  simp [Complex.real_smul,h.real]

theorem comp {g : F → E} (h : OnDomain U G (g q)) (hg : ContDiffAt ℝ ω g q) :
    OnDomain U (G ∘ g) q := by
  refine ⟨h.reg.comp _ hg,?_,h.hol,?_,h.real⟩
  · intro x
    exact (h.time x).comp (f:=fun z : F × ℝ => (g z.1,z.2)) (q,x)
      ((hg.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  intro z hz
  exact (h.cont z hz).comp_of_eq (f:=fun v : F × ℂ => (g v.1,v.2))
    ((hg.continuousAt.comp_of_eq continuousAt_fst rfl).prodMk_nhds continuousAt_snd) rfl

end OnDomain

theorem Nice.constant {b : Coeff} (h : Nice K b) (p : E) : Plot K (fun _ => b) p := by
  obtain ⟨U,hu,hd⟩ := h.hol
  have ha (z) (hz : z ∈ U) := hd.differentiableAt (hu.1.mem_nhds hz)
  refine ⟨U,hu,Eventually.of_forall fun v => ⟨contDiffAt_const,?_,ha,?_,h.real⟩⟩
  · exact fun _ => (h.time.comp (f:=Prod.snd (α:=E)) contDiff_snd).contDiffAt
  exact fun z hz => (ha z hz).continuousAt.comp_of_eq continuousAt_snd rfl

namespace Plot

theorem near (h : Plot K G p) : ∀ᶠ v in 𝓝 p, Plot K G v := by
  obtain ⟨U,hu,hv⟩ := h
  exact hv.eventually_nhds.mono fun _ hv => ⟨U,hu,hv⟩

theorem at_point (h : Plot K G p) : ∃ U, ComplexDomain K U ∧ OnDomain U G p := by
  obtain ⟨U,hu,hv⟩ := h
  exact ⟨U,hu,hv.self_of_nhds⟩

theorem reg (h : Plot K G p) : ContDiffAt ℝ ω (arc ∘ G) p :=
  h.at_point.choose_spec.2.reg

theorem time (h : Plot K G p) (x : ℝ) :
    ContDiffAt ℝ ω (fun z : E × ℝ => (G z.1).1 z.2) (p,x) :=
  h.at_point.choose_spec.2.time x

theorem nice (h : Plot K G p) : Nice K (G p) := by
  obtain ⟨U,hu,hv⟩ := h.at_point
  exact ⟨contDiff_iff_contDiffAt.mpr fun x =>
    (hv.time x).comp (f:=fun x => (p,x)) x (by fun_prop),
    ⟨U,hu,fun z hz => (hv.hol _ hz).differentiableWithinAt⟩,hv.real⟩

theorem cont (h : Plot K G p) {z : ℂ} (hz : z ∈ K) :
    ContinuousAt (fun v : E × ℂ => (G v.1).2 v.2) (p,z) := by
  obtain ⟨U,hu,hv⟩ := h.at_point
  exact hv.cont _ (hu.2.1 hz)

theorem add (h : Plot K G p) (k : Plot K H p) : Plot K (G+H) p := by
  obtain ⟨U,hu,h⟩ := h
  obtain ⟨V,hv,k⟩ := k
  exact ⟨_,hu.inter hv,(h.and k).mono fun _ hg =>
    (hg.1.sub inter_subset_left).add (hg.2.sub inter_subset_right)⟩

theorem smul (h : Plot K G p) {a : E → ℝ} (ha : ContDiffAt ℝ ω a p) :
    Plot K (fun v => a v • G v) p := by
  obtain ⟨U,hu,h⟩ := h
  exact ⟨U,hu,(h.and (ha.eventually (by simp))).mono fun _ hv => hv.1.smul hv.2⟩

theorem comp {g : F → E} (h : Plot K G (g q)) (hg : ContDiffAt ℝ ω g q) :
    Plot K (G ∘ g) q := by
  obtain ⟨U,hu,h⟩ := h
  exact ⟨U,hu,((hg.continuousAt.eventually h).and (hg.eventually (by simp))).mono
    fun _ hv => hv.1.comp hv.2⟩

theorem comp_eq {g : F → E} (h : Plot K G p) (hg : ContDiffAt ℝ ω g q) (he : g q = p) :
    Plot K (G ∘ g) q := (he.symm ▸ h : Plot K G (g q)).comp hg

end Plot
end AbelChebyshev.Global
end

module

public import Abel.Infinite.Variation

/-!
# Outward endpoint maps at a regular section

The section time d is explicit. It can be moved freely before the first
support. No choice of an extension at infinity enters the proof.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc

structure Entry (d : ℝ) (g : C(ℝ,ℝ)) : Prop where
  pos : 0 < d
  lt : d < 1
  good : Good g
  van : ∀ t ∈ Icc 0 d, g t = 0

def escape (i : Bool) (d : ℝ) (g : C(ℝ,ℝ)) (z : ℝ) :=
  out g d 1 (sectionX i d z)

variable {d l r : ℝ} {g f : C(ℝ,ℝ)}

theorem Good.out_eq (hg : Good g) (hf : Good f) (hl : 0 ≤ l) (hr : l < r)
    (he : EqOn g f (Icc l r)) (x : ℝ) : out g l r x = out f l r x := by
  apply (hg.connects hl hr x).unique _ hr
  apply (hf.connects hl hr x).congr _ (eqOn_refl _ _)
  intro t ht
  rw [A_apply,A_apply,he ht]

theorem Entry.out_eq (h : Entry d g) (hl : 0 ≤ l) (hr : l < r) (hd : r ≤ d) (x : ℝ) :
    out g l r x = out 0 l r x :=
  h.good.out_eq base_good hl hr (fun t ht => h.van t (Icc_subset_Icc hl hd ht)) _

theorem Entry.shorten (h : Entry d g) (hl : 0 < l) (hld : l ≤ d) : Entry l g :=
  ⟨hl,hld.trans_lt h.lt,h.good,fun _ ht => h.van _ (Icc_subset_Icc_right hld ht)⟩

variable (i : Bool)

theorem Entry.equals (h : Entry d g) :
    ∀ᶠ z in 𝓝[>] 0, final g (central i z) = escape i d g z := by
  filter_upwards [central_out i h.pos] with z he
  rw [final,h.good.split le_rfl h.pos h.lt, h.out_eq le_rfl h.pos le_rfl,he,escape]

theorem Entry.invariant (h : Entry d g) (hl : 0 < l) (hld : l < d) :
    escape i l g =ᶠ[𝓝 0] escape i d g := by
  filter_upwards [section_out i hl hld] with z he
  rw [escape,h.good.split hl.le hld h.lt,h.out_eq hl.le hld le_rfl,he,escape]

theorem Entry.analytic (h : Entry d g) : AnalyticAt ℝ (escape i d g) 0 :=
  (h.good.analytic h.pos.le h.lt _).comp (section_analytic i h.pos)

theorem Entry.deriv_ne (h : Entry d g) : deriv (escape i d g) 0 ≠ 0 := by
  have hh := (h.good.analytic h.pos.le h.lt (sectionX i d 0)).differentiableAt.hasDerivAt.comp
    0 (section_analytic i h.pos).differentiableAt.hasDerivAt
  change deriv (out g d 1 ∘ sectionX i d) 0 ≠ 0
  rw [hh.deriv]
  exact mul_ne_zero (h.good.deriv_pos h.pos.le h.lt _).ne' (section_deriv_ne i h.pos)

theorem escape_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {G : E → C(ℝ,ℝ)} {m : ℕ∞ω} (h : Entry d (G p))
    (hc : ContDiffAt ℝ m (fun v => block d 1 (G v)) p) :
    ContDiffAt ℝ m (Function.uncurry (fun v => escape i d (G v))) (p,0) := by
  apply out_regular (G:=fun v : E × ℝ => G v.1) (X:=fun v => sectionX i d v.2)
    h.good h.pos.le h.lt
  · exact hc.comp (f:=Prod.fst) (p,(0:ℝ)) contDiffAt_fst
  · exact (section_analytic i h.pos).contDiffAt.comp (f:=Prod.snd) (p,(0:ℝ)) contDiffAt_snd

theorem escape_value_sign (h : Entry d g) : 0 < sign i / escape i d g 0 :=
  out_sign i h.good h.pos.le h.lt (section_sign i h.pos).self_of_nhds

end AbelChebyshev.Infinite
end

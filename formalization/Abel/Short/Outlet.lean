module

public import Abel.Short.Actual

/-!
# A regular outgoing reciprocal for each regime

At a positive limiting input the ordinary solution suffices. At zero
input the ratio is fixed at one, and the short equation has the cubic
coefficient s²w−1. Its regular intercept supplies the outgoing value.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Short
open Arc Inward Intercept Global Pulse

abbrev Input (E : Type) := Index E × ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → Coeff} {K : Set ℂ} {m n : ℕ} {x e a : ℝ}

def source (e a x : ℝ) : Input E := ((0,0,e,a),x)

structure Outlet (m n : ℕ) (G : E → Coeff) (e a x : ℝ) where
  V : Input E → ℝ → ℝ
  reg : ContDiffAt ℝ ω (Function.uncurry V) (source e a x,0)
  eq : ∀ᶠ w : Input E × ℝ in 𝓝 (source e a x,0),
    (w.1.1.2.2.2 = 1 ∨ 0 < x) → 0 < w.1.2 →
    ExistsOn one_pos (1/w.1.2,cubicPart w.1.1.1 w.1.1.2.2.2,-damping m n G w.1.1 w.2) →
      V w.1 w.2 = direct m n G w.1.1 w.1.2 w.2

def ordinary (hg : Plot K G 0) (hn : m ≤ n) (e a : ℝ) (hx : 0 < x) :
    Outlet m n G e a x := by
  refine ⟨fun v μ => direct m n G v.1 v.2 μ,?_,Eventually.of_forall fun _ _ _ _ => rfl⟩
  let d := fun w : Input E × ℝ => (w.1.2,cubicPart w.1.1.1 w.1.1.2.2.2,damping m n G w.1.1 w.2)
  have he : d (source e a x,0) = (x,plain a,0) := by simp [d,source,damping_base hn]
  apply ContDiffAt.comp (g:=fun p : Data 1 => outgoing p.2.1 p.2.2 p.1) (f:=d)
  · rw [he]; exact outgoing_reg a hx
  unfold d
  refine contDiffAt_fst.snd.prodMk (ContDiffAt.prodMk ?_ ?_)
  · unfold cubicPart coeff; fun_prop
  exact (damping_reg hg m n e a).comp (f:=fun w : Input E × ℝ => (w.1.1,w.2)) (source e a x,0) (by fun_prop)

section Flat
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {α : P → ℝ}
  {g : P → ℝ → ℝ} {p : P} {C : Frame α g p} (S : Section C)

theorem entry_pos {b : Arc 1} (hr : S.Ready b) : 0 < S.entry p b 0 := by
  rw [Section.entry,Frame.Z_zero,neg_zero]
  exact (ivp_zero _ _ _).strictMono (ExistsOn.flow_ivp hr) (one_div_pos.mpr S.positive) _

end Flat

def flat [CompleteSpace E] (hg : Plot K G 0) (m n : ℕ) (e : ℝ) :
    Outlet m n G e 1 0 := by
  let p : Index E × ℝ := ((0,0,e,1),0)
  let α := fun w : Index E × ℝ => w.1.1^2
  let b := Function.uncurry (damping m n G)
  have h : Germ α (timeDamping m n G) p :=
    ⟨(show ContDiffAt ℝ ω α p by unfold α; fun_prop).analyticAt,
      (timeDamping_reg hg m n e 1).analyticAt⟩
  let S := h.frame.sectionAt
  have hr := S.ready_flat (by simp [α,p]) (b p)
  let v := fun w : Input E × ℝ => (w.1.1,w.2)
  let q : Input E × ℝ := (source e 1 0,0)
  have hv : ContDiffAt ℝ ω v q := by unfold v; fun_prop
  have hb : ContDiffAt ℝ ω (b ∘ v) q := (damping_reg hg m n e 1).comp q hv
  refine ⟨fun z μ => 1/S.entry (z.1,μ) (b (z.1,μ)) z.2,?_,?_⟩
  · have hc := (S.entry_reg h.coeff hr).comp
      (f:=fun w : Input E × ℝ => ((v w,b (v w)),w.1.2)) q
      ((hv.prodMk hb).prodMk contDiffAt_fst.snd)
    exact contDiffAt_const.div hc (entry_pos S hr).ne'
  have ht : ContinuousAt (fun w : Input E × ℝ => (v w,w.1.2)) q := by unfold v; fun_prop
  filter_upwards [ht.eventually S.entry_eq] with w hw ha hx he
  have ha' := ha.resolve_right (lt_irrefl _)
  have he' : cubicPart w.1.1.1 w.1.1.2.2.2 = coeff (α (v w)) := by rw [ha',cubicPart_one]
  rw [he'] at he
  have hu := hw hx (b (v w)) (damping_fits m n G _) he
  rw [direct,he',outgoing]
  exact congrArg (fun u => 1/u) hu.symm

end AbelChebyshev.Short
end

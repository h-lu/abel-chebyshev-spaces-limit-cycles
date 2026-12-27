module

public import Abel.Intercept.Ready

/-!
# The right analytic germ at infinity

A germ is specified by its values for strictly positive reciprocal
amplitudes. In particular the reflected values of a compactification
do not enter any jet. The observations are normalized Taylor coefficients.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Intercept
open Arc Inward

def Extends (f u : ℝ → ℝ) := AnalyticAt ℝ u 0 ∧ f =ᶠ[𝓝[>] 0] u

def continuation (f : ℝ → ℝ) : ℝ → ℝ :=
  open Classical in if h : ∃ u, Extends f u then h.choose else 0

def taylor (j : ℕ) (f : ℝ → ℝ) := iteratedDeriv j f 0 / (j.factorial:ℝ)
def jet (j : ℕ) (f : ℝ → ℝ) := taylor j (continuation f)
def row (j : ℕ) (β : Line) := jet (2*j) (Inward.D β)

variable {f u v : ℝ → ℝ}

theorem Extends.unique (h : Extends f u) (k : Extends f v) : u =ᶠ[𝓝 0] v :=
  (h.1.frequently_eq_iff_eventually_eq k.1).mp
    (((h.2.symm.trans k.2).frequently).filter_mono
      (nhdsWithin_mono 0 (show Ioi 0 ⊆ ({0}ᶜ:Set ℝ) from fun _ h => ne_of_gt h)))

theorem Extends.germ (h : Extends f u) : continuation f =ᶠ[𝓝 0] u := by
  have he : ∃ v, Extends f v := ⟨_,h⟩
  rw [continuation,dite_eq_left he]
  exact Extends.unique he.choose_spec h

theorem Extends.jet (h : Extends f u) (j : ℕ) : jet j f = taylor j u :=
  congrArg (· / (j.factorial:ℝ)) (h.germ.iteratedDeriv_eq j)

theorem Extends.value (h : Extends f u) (hc : ContinuousAt f 0) : u 0 = f 0 :=
  tendsto_nhds_unique (h.1.continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto)
    ((hc.continuousWithinAt (s:=Ioi 0)).tendsto.congr' h.2)

@[simp] theorem taylor_zero (f : ℝ → ℝ) : taylor 0 f = f 0 := by simp [taylor]
theorem taylor_eq_zero (j : ℕ) (f : ℝ → ℝ) :
    taylor j f = 0 ↔ iteratedDeriv j f 0 = 0 := by simp [taylor,div_eq_zero_iff,Nat.factorial_ne_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : E} {F U : E → ℝ → ℝ}

structure Trace (F U : E → ℝ → ℝ) (p : E) : Prop where
  reg : ContDiffAt ℝ ω (Function.uncurry U) (p,0)
  eq : ∀ᶠ w : E × ℝ in 𝓝 (p,0), 0 < w.2 → F w.1 w.2 = U w.1 w.2

theorem Trace.near (h : Trace F U p) :
    ∀ᶠ q in 𝓝 p, Extends (F q) (U q) := by
  have he : ∀ᶠ q in 𝓝 p, ∀ᶠ y in 𝓝 0, 0 < y → F q y = U q y := by
    have hv := h.eq
    rw [nhds_prod_eq] at hv
    exact hv.curry
  have ht : ContinuousAt (fun q : E => (q,(0:ℝ))) p := by fun_prop
  filter_upwards [ht.eventually (h.reg.eventually (by simp)),he] with q hq he
  refine ⟨regular_slice hq,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hp
  exact hy hp

theorem Trace.at (h : Trace F U p) : Extends (F p) (U p) := h.near.self_of_nhds

theorem Trace.jet_reg (h : Trace F U p) (j : ℕ) :
    ContDiffAt ℝ ω (fun q => jet j (F q)) p := by
  have ht : ContDiffAt ℝ ω (fun q => taylor j (U q)) p :=
    (iteratedDeriv_parameter h.reg j).div_const _
  exact ht.congr_of_eventuallyEq (h.near.mono fun _ hu => hu.jet j)

namespace Section

variable {a : E → ℝ} {g : E → ℝ → ℝ} {C : Frame a g p} (S : Section C)
  {β : Arc 1}

def entry (q : E) (b : Arc 1) (h : ℝ) := S.finish q b (C.Z q (0,h))

theorem entry_reg (ha : AnalyticAt ℝ a p) (hb : S.Ready β) :
    ContDiffAt ℝ ω (fun v : (E × Arc 1) × ℝ => S.entry v.1.1 v.1.2 v.2) ((p,β),0) := by
  let w := fun v : (E × Arc 1) × ℝ => (v.1.1,v.1.2,C.Z v.1.1 (0,v.2))
  have hz := (C.Z_reg.contDiffAt (n:=ω)).comp
    (f:=fun v : (E × Arc 1) × ℝ => (v.1.1,(0:ℝ),v.2)) ((p,β),0) (by fun_prop)
  have hw : ContDiffAt ℝ ω w ((p,β),0) :=
    contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk hz)
  have he : w ((p,β),0) = (p,β,0) := by simp [w]
  exact (show ContDiffAt ℝ ω (fun v : E × Arc 1 × ℝ => S.finish v.1 v.2.1 v.2.2)
    (w ((p,β),0)) by rw [he]; exact S.finish_reg ha hb).comp _ hw

theorem entry_eq :
    ∀ᶠ v : E × ℝ in 𝓝 (p,0), 0 < v.2 →
      ∀ b : Arc 1, Fits (g v.1) b → ExistsOn one_pos (1/v.2,coeff (a v.1),-b) →
        run (a v.1) b (1/v.2) = S.entry v.1 b v.2 := by
  have ht : ContinuousAt (fun w : E × ℝ => (w.1,(0:ℝ),w.2)) (p,0) := by fun_prop
  filter_upwards [ht.eventually S.passage] with v hv hy b hb he
  exact hv le_rfl hy b hb _ (journey hy he)

theorem trace {b : E → Arc 1} (ha : a = fun _ => 1) (hv : ∀ᶠ q in 𝓝 p, Valid (b q))
    (hf : ∀ᶠ q in 𝓝 p, Fits (g q) (b q)) (hb : AnalyticAt ℝ b p) :
    Trace (fun q h => output (b q) (rim h)) (fun q => S.entry q (b q)) p := by
  subst a
  have h := S.ready_inward rfl hf.self_of_nhds hv.self_of_nhds
  refine ⟨(S.entry_reg analyticAt_const h).comp (f:=fun v : E × ℝ => ((v.1,b v.1),v.2))
    (p,0) (contDiffAt_fst.prodMk (hb.contDiffAt.comp _ contDiffAt_fst) |>.prodMk contDiffAt_snd),?_⟩
  filter_upwards [S.entry_eq,continuousAt_fst.eventually hv,continuousAt_fst.eventually hf]
    with v he hg hk hh
  rw [rim_eq hh,← hg.output_eq]
  have hs := he hh _ hk (by rw [coeff_one]; exact hg.existsOn _)
  rw [run,coeff_one] at hs
  exact hs

end Section
end AbelChebyshev.Intercept
end

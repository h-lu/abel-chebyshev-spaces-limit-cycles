module

public import Abel.Short.Leading

/-!
# The old section beyond the support of the pulse

The old analytic transport is used twice, at the outgoing reciprocals of
the short equations with μ zero and with μ equal to the required power.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Short
open Arc Inward Intercept Global Pulse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → Coeff} {K : Set ℂ} {m n : ℕ} {x e a : ℝ}

structure Tail (G : E → Coeff) where
  Q : Pack E → ℝ
  F : E → ℝ → ℝ
  regQ : ContDiffAt ℝ ∞ Q (0,0,0)
  half : Q (0,0,0) = 1/2
  reg : ContDiffAt ℝ ∞ (Function.uncurry F) (0,0)
  orientation : deriv (F 0) 0 < 0
  passage : ∀ᶠ v : Pack E in 𝓝 (0,0,0), 0 ≤ v.2.1 → 0 < v.2.2 →
    ∀ y, Journey 1 (right (arc (G v.1))) v.2.1 v.2.2 y →
      y = F v.1 (-v.2.1 + v.2.2^2 * Q v)

def tail [CompleteSpace E] (hg : Matched K n G 0) : Tail G := by
  have h : Germ (fun _ : E => (1:ℝ)) (upper ∘ G) 0 :=
    ⟨analyticAt_const,hg.plot.upper_reg.analyticAt⟩
  let C := h.frame
  let S := C.sectionAt
  let b := fun q => right (arc (G q))
  have hr := S.ready_inward (β:=b 0) rfl (upper_fits _) hg.tiny.small.r
  refine ⟨C.Q,fun q => S.finish q (b q),C.Q_reg.contDiffAt,C.Q_zero,?_,S.orientation_out hr,?_⟩
  · have hb : ContDiffAt ℝ ω b 0 := right.contDiff.contDiffAt.comp 0 hg.plot.reg
    exact ((S.finish_reg h.coeff hr).comp
      (f:=fun v : E × ℝ => (v.1,b v.1,v.2)) (0,0)
      (contDiffAt_fst.prodMk ((hb.comp (f:=Prod.fst) ((0:E),(0:ℝ)) contDiffAt_fst).prodMk contDiffAt_snd))).of_le (by simp)
  filter_upwards [S.passage] with v hv ht hy y hj
  exact hv ht hy _ (upper_fits _) _ hj

namespace Tail

variable (T : Tail G) (V : Outlet m n G e a x)

def strength := -deriv (T.F 0) 0

theorem strength_pos : 0 < T.strength := neg_pos.mpr T.orientation

def transfer (w : Input E × ℝ) : Pack E :=
  (w.1.1.2.1, scale w.1.1 ^ 2, w.1.1.1 * V.V w.1 w.2)

def R (v : Input E) (μ : ℝ) :=
  -(v.1.2.2.2 ^ 2) + V.V v μ ^ 2 * T.Q (transfer V (v,μ))

theorem transfer_reg : ContDiffAt ℝ ∞ (transfer V) (source e a x,0) :=
  (ContDiffAt.prodMk (by fun_prop)
    (ContDiffAt.prodMk (by unfold scale; fun_prop)
      (ContDiffAt.mul (by fun_prop) (V.reg.of_le (by simp)))))

@[simp] theorem transfer_zero (b y μ : ℝ) :
    transfer V (source b a y,μ) = (0,0,0) := by simp [transfer,source,scale]

theorem R_reg : ContDiffAt ℝ ∞ (Function.uncurry (T.R V)) (source e a x,0) := by
  have hq : ContDiffAt ℝ ∞ T.Q (transfer V (source e a x,0)) := by
    rw [transfer_zero]; exact T.regQ
  exact (ContDiffAt.add (by fun_prop) ((V.reg.of_le (by simp)).pow _ |>.mul
    (hq.comp _ (transfer_reg V))))

theorem R_zero (b y μ : ℝ) :
    T.R V (source b a y) μ = -(a^2) + V.V (source b a y) μ ^ 2 / 2 := by
  rw [R,transfer_zero,T.half]
  change -(a^2) + _ = _
  ring

theorem transport :
    ∀ᶠ w : Input E × ℝ in 𝓝 (source e a x,0), (w.1.1.2.2.2 = 1 ∨ 0 < x) →
      0 < w.1.1.1 → 0 < w.1.2 → ∀ y, Reaches m n G w.1.1 w.1.2 w.2 y →
        y = T.F w.1.1.2.1 (w.1.1.1^2 * T.R V w.1 w.2) := by
  have ht := (transfer_reg V).continuousAt.tendsto
  rw [transfer_zero] at ht
  filter_upwards [ht.eventually T.passage,V.eq] with w hp he ha hs hx y hy
  have hh := he ha hx hy.1
  have hv : 0 < (transfer V w).2.2 := mul_pos hs (hh.symm ▸ hy.2.1)
  have hj := hy.2.2
  rw [← hh] at hj
  have ho := hp (sq_nonneg _) hv y hj
  refine ho.trans (congrArg (T.F w.1.1.2.1) ?_)
  simp only [transfer,R,scale]
  ring

end Tail
end AbelChebyshev.Short
end

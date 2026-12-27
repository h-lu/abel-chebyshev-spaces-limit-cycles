module

public import Abel.Intercept.Agreement

/-!
# Even leading order in the range forced by endpoint matching

The two maps need not themselves be even. To the required order
their difference is a single analytic function of one intercept.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Intercept
open Arc Inward

variable {β : Line} {j m n : ℕ} {u v f g : ℝ → ℝ}

structure Prepared (n : ℕ) (β : Line) : Prop where
  small : Small β
  matchEnds : ∃ f g, Fits f (left β) ∧ Fits g (right β) ∧ Same n f g

theorem Extends.sub {w : ℝ → ℝ} (h : Extends f u) (k : Extends g w) :
    Extends (f-g) (u-w) := ⟨h.1.sub k.1,h.2.sub k.2⟩

theorem Same.sub_left {w : ℝ → ℝ} (h : Same n f g) (hw : AnalyticAt ℝ w 0) :
    Same n (w-f) (w-g) := by
  refine ⟨hw.sub h.l,hw.sub h.r,fun i hi => ?_⟩
  rw [iteratedDeriv_sub hw.contDiffAt h.l.contDiffAt,iteratedDeriv_sub hw.contDiffAt h.r.contDiffAt,
    h.eq i hi]

def fixed (f : ℝ → ℝ) := fun _ : ℝ => f

theorem fixed_germ (hf : AnalyticAt ℝ f 0) :
    Germ (fun _ => 1) (fixed f) 0 :=
  ⟨analyticAt_const,hf.comp (f:=Prod.snd) analyticAt_snd⟩


theorem extend_side {b : Arc 1} (hf : Fits f b) (hv : Valid b)
    {C : Frame (fun _ => 1) (fixed f) 0} (S : Section C) :
    Extends (fun h => output b (rim h)) (S.entry 0 b) ∧ AnalyticAt ℝ (S.finish 0 b) 0 := by
  have h := S.ready_inward rfl hf hv
  refine ⟨(S.trace (b:=fun _ => b) rfl (Eventually.of_forall fun _ => hv)
    (Eventually.of_forall fun _ => hf) analyticAt_const).at,?_⟩
  exact ((S.finish_reg analyticAt_const h).comp (f:=fun z => ((0:ℝ),b,z)) 0 (by fun_prop)).analyticAt

theorem Prepared.factor (h : Prepared n β) :
    ∃ v : ℝ → ℝ, Same (2*n) (continuation (Inward.D β)) v ∧
      ∃ k : ℕ∞, analyticOrderAt v 0 = k*2 := by
  obtain ⟨f,g,hf,hg,hs⟩ := h.matchEnds
  let C := (fixed_germ hs.l).frame
  let D := (fixed_germ hs.r).frame
  let S := C.sectionAt
  let T := D.sectionAt
  obtain ⟨h₁,ha⟩ := extend_side hf h.small.l S
  obtain ⟨h₂,hb⟩ := extend_side hg h.small.r T
  have he : Extends (Inward.D β) (S.entry 0 (left β) - T.entry 0 (right β)) := h₁.sub h₂
  have ht : Same (2*n) D.intercept C.intercept := D.intercept_same C
    (fixed_germ hs.r) (fixed_germ hs.l) ⟨hs.r,hs.l,fun i hi => (hs.eq _ hi).symm⟩
  let W := S.finish 0 (left β) - T.finish 0 (right β)
  refine ⟨W ∘ C.intercept,?_,analyticOrderAt W 0,?_⟩
  · have hk := ht.comp (L:=T.finish 0 (right β)) (by simp) (by rw [D.intercept_zero]; exact hb)
    have hl := (show AnalyticAt ℝ (S.finish 0 (left β)) (C.intercept 0) by
      rw [C.intercept_zero]; exact ha).comp C.intercept_reg
    exact (hk.sub_left hl).congr he.germ EventuallyEq.rfl
  · have hw : AnalyticAt ℝ W (C.intercept 0) := by rw [C.intercept_zero]; exact ha.sub hb
    rw [hw.analyticOrderAt_comp C.intercept_reg,C.intercept_zero]
    simp [C.intercept_order]

theorem Prepared.analytic (h : Prepared n β) :
    AnalyticAt ℝ (continuation (Inward.D β)) 0 := by
  obtain ⟨_,hs,_⟩ := h.factor
  exact hs.l

theorem Prepared.vanish (h : Prepared n β) (hm : m ≤ n)
    (hz : ∀ i < m, row i β = 0) :
    ∀ j < 2*m, iteratedDeriv j (continuation (Inward.D β)) 0 = 0 := by
  obtain ⟨v,hs,k,hk⟩ := h.factor
  have ho : ↑(2*m) ≤ analyticOrderAt v 0 := by
    rw [hk]
    by_cases ht : k = ⊤
    · simp [ht]
    obtain ⟨l,rfl⟩ := ENat.ne_top_iff_exists.mp ht
    by_cases hl : m ≤ l
    · exact_mod_cast (by omega : 2*m ≤ l*2)
    have hm' := lt_of_not_ge hl
    have he : analyticOrderAt v 0 = ↑(2*l) := by rw [mul_comm 2 l]; push_cast; exact hk
    have hn := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hs.r).mp he).2
    exact (hn ((hs.eq (2*l) (by omega)).symm.trans ((taylor_eq_zero _ _).mp (hz l hm')))).elim
  intro i hi
  exact (hs.eq i (by omega)).trans ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hs.r).mp ho i hi)

theorem Prepared.vanish_of_extends (h : Prepared n β) (hm : m ≤ n)
    (hz : ∀ i < m, row i β = 0) (hu : Extends (Inward.D β) u) :
    ∀ j < 2*m, iteratedDeriv j u 0 = 0 :=
  fun j hj => (hu.germ.iteratedDeriv_eq j).symm.trans (h.vanish hm hz j hj)

theorem Prepared.exact_order (h : Prepared n β) (hm : m ≤ n)
    (hz : ∀ i < m, row i β = 0) (hn : row m β ≠ 0)
    (hu : Extends (Inward.D β) u) : analyticOrderAt u 0 = ↑(2*m) := by
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hu.1]
  exact ⟨h.vanish_of_extends hm hz hu, fun e => hn ((hu.jet _).trans ((taylor_eq_zero _ _).mpr e))⟩

end AbelChebyshev.Intercept
end

module

public import Abel.Intercept.Box

/-!
# Inversion at a regular section and its orientation
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Intercept
open Arc Inward

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E → ℝ} {g : E → ℝ → ℝ} {p : E}

omit [NormedSpace ℝ E] in
theorem rectangle {R : Pack E → Prop} (hr : ∀ᶠ v in 𝓝 (base p), R v) :
    ∃ b d : ℝ, 0 < b ∧ d ∈ Ioo (0:ℝ) 1 ∧ d < b^2/8 ∧
      ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc 0 d, ∀ y ∈ Icc 0 b, R (q,t,y) := by
  obtain ⟨U,hU,V,hV,h₁⟩ := mem_nhds_prod_iff.mp hr
  obtain ⟨W,hW,L,hL,h₂⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨k,l,hkl,h₃⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
  obtain ⟨m,n,hmn,h₄⟩ := mem_nhds_iff_exists_Ioo_subset.mp hL
  obtain ⟨b,hb,hbn⟩ := exists_between hmn.2
  obtain ⟨d,hd,h⟩ := exists_between (lt_min (lt_min hkl.2 one_pos)
    (by positivity : (0:ℝ) < b^2/8))
  obtain ⟨hdl,hd₁⟩ := lt_min_iff.mp (lt_min_iff.mp h).1
  refine ⟨b,d,hb,⟨hd,hd₁⟩,(lt_min_iff.mp h).2,?_⟩
  filter_upwards [hU] with q hq
  intro t ht y hy
  exact h₁ ⟨hq,h₂ ⟨h₃ ⟨hkl.1.trans_le ht.1,ht.2.trans_lt hdl⟩,
    h₄ ⟨hmn.1.trans_le hy.1,hy.2.trans_lt hbn⟩⟩⟩

theorem Frame.boxes (C : Frame a g p) :
    ∃ d b : ℝ, (∀ᶠ q in 𝓝 p, Box (a q) (g q) (C.Z q) d b) ∧
      ∀ y ∈ Icc 0 b, AnalyticAt ℝ (Function.uncurry C.Z) (p,d,y) := by
  have hq : ∀ᶠ v in 𝓝 (base p), 1/4 < C.Q v :=
    C.Q_reg.continuousAt.eventually (lt_mem_nhds (by rw [C.Q_zero]; norm_num))
  obtain ⟨b,d,hb,hd,hd',hr⟩ := rectangle (C.field_near.and
    (C.vertical.and (hq.and C.Z_reg.eventually_analyticAt)))
  refine ⟨d,b,?_,fun y hy =>
    (hr.self_of_nhds d (right_mem_Icc.mpr hd.1.le) y hy).2.2.2⟩
  filter_upwards [hr] with q h
  have h₀ := h d (right_mem_Icc.mpr hd.1.le)
  refine ⟨hb,hd,?_,fun t ht y hy => (h t ht y (Ioc_subset_Icc_self hy)).1 hy.1.ne',
    C.Z_zero q d,?_,fun y hy => (h₀ y (Ioc_subset_Icc_self hy)).2.1 hy.1⟩
  · intro t ht
    have e : 1/4 < C.Q (q,t,b) := (h t ht b (right_mem_Icc.mpr hb.le)).2.2.1
    simp only [Z]
    linarith [ht.2,mul_lt_mul_of_pos_left e (sq_pos_of_pos hb)]
  · intro y hy
    exact ((h₀ y hy).2.2.2.continuousAt.comp (f:=fun z => (q,d,z)) (by fun_prop)).continuousWithinAt

structure Section (C : Frame a g p) where
  d : ℝ
  b : ℝ
  Y : E → ℝ → ℝ
  box : ∀ᶠ q in 𝓝 p, Box (a q) (g q) (C.Z q) d b
  reg : AnalyticAt ℝ (Function.uncurry Y) (p,0)
  pos : Y p 0 ∈ Ioo 0 b
  coord : ∀ᶠ v : E × ℝ in 𝓝 (p,0), C.Z v.1 (d,Y v.1 v.2) = v.2
  orientation : 0 < deriv (Y p) 0

def Frame.sectionAt [CompleteSpace E] (C : Frame a g p) : Section C := by
  let d := C.boxes.choose
  let b := C.boxes.choose_spec.choose
  have hb : ∀ᶠ q in 𝓝 p, Box (a q) (g q) (C.Z q) d b := C.boxes.choose_spec.choose_spec.1
  let x := hb.self_of_nhds.root.choose
  have hx : x ∈ Ioo 0 b := hb.self_of_nhds.root.choose_spec.1
  have he : C.Z p (d,x) = 0 := hb.self_of_nhds.root.choose_spec.2
  let F := fun q : E => fun y : ℝ => C.Z q (d,y)
  have ha : ContDiffAt ℝ ω (Function.uncurry F) (p,x) :=
    (C.boxes.choose_spec.choose_spec.2 x (Ioo_subset_Icc_self hx)).contDiffAt.comp
      (f:=fun w : E × ℝ => (w.1,d,w.2)) (p,x) (by fun_prop)
  have hd : 0 < deriv (F p) x := hb.self_of_nhds.slope _ (Ioo_subset_Ioc_self hx)
  have hf := (regular_slice ha).differentiableAt.hasDerivAt
  let hs := solve_analytic ha (real_deriv_bijective hf hd.ne')
  let Y := Function.curry hs.choose
  have hy : AnalyticAt ℝ (Function.uncurry Y) (p,0) := hs.choose_spec.1
  have hy₀ : Y p 0 = x := hs.choose_spec.2.1
  have hcoord : ∀ᶠ v : E × ℝ in 𝓝 (p,0), C.Z v.1 (d,Y v.1 v.2) = v.2 := by
    filter_upwards [hs.choose_spec.2.2] with v hv
    exact hv.trans (by change C.Z p (d,x) + v.2 = _; rw [he,zero_add])
  refine ⟨d,b,Y,hb,hy,hy₀.symm ▸ hx,hcoord,?_⟩
  have hh : F p ∘ Y p =ᶠ[𝓝 0] id :=
    (show Continuous (fun z : ℝ => (p,z)) by fun_prop).continuousAt.eventually hcoord
  rw [← hy₀] at hf hd
  have hi := (hf.comp 0 (regular_slice hy.contDiffAt).differentiableAt.hasDerivAt).deriv
  rw [hh.deriv_eq,deriv_id] at hi
  exact pos_of_mul_pos_right (hi ▸ one_pos) hd.le

namespace Section
variable {C : Frame a g p} (S : Section C)

theorem time : S.d ∈ Ioo (0:ℝ) 1 := S.box.self_of_nhds.time
theorem positive : 0 < S.Y p 0 := S.pos.1

theorem transport :
    ∀ᶠ v : Pack E in 𝓝 (base p), 0 ≤ v.2.1 → 0 < v.2.2 →
      v.2.1 < S.d ∧ ∀ y, Reciprocal (a v.1) (g v.1) v.2.1 S.d y → y v.2.1 = v.2.2 →
        y S.d = S.Y v.1 (C.Z v.1 v.2) := by
  have hb := S.box.self_of_nhds.pos
  have ht : Tendsto (fun v : Pack E => (v.1,C.Z v.1 v.2)) (𝓝 (base p)) (𝓝 (p,0)) := by
    have hz : Function.uncurry C.Z (base p) = 0 := by simp [Function.uncurry,base]
    exact (continuous_fst.tendsto (base p)).prodMk_nhds (hz ▸ C.Z_reg.continuousAt.tendsto)
  have hz : ∀ᶠ v in 𝓝 (base p), C.Z v.1 v.2 < S.b^2/8 :=
    C.Z_reg.continuousAt.eventually (gt_mem_nhds (by simp [Function.uncurry,base]; positivity))
  filter_upwards [continuousAt_fst.eventually S.box,ht.eventually S.coord,
    ht.eventually (S.reg.continuousAt.eventually (Ioo_mem_nhds S.pos.1 S.pos.2)),
    hz,continuousAt_snd.fst.eventually (gt_mem_nhds S.time.1),
    continuousAt_snd.snd.eventually (gt_mem_nhds hb)] with v h he hy hz hd hb ht _
  refine ⟨hd,fun y hq e => ?_⟩
  have hk := h.transport ⟨ht,le_of_lt hd⟩ hq (e.trans_lt hb) (by rw [e]; exact hz)
  exact h.mono.injOn (Ioc_subset_Icc_self hk.1) (Ioo_subset_Icc_self hy) (hk.2.trans (by rw [e]; exact he.symm))

end Section
end AbelChebyshev.Intercept
end

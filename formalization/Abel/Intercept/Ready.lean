module

public import Abel.Intercept.Passage

/-!
# Continuation from the limiting section

For the original inward equation the known compactified paths have
a uniform bound behind every fixed positive time. This allows passage
to the limiting data in the closed tube of ordinary initial values.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Intercept
open Arc Inward

variable {β : Arc 1} {d x R : ℝ}

theorem restricted_tube {A B : C(ℝ,ℝ)} {X : ℝ → ℝ} (hd : d < 1)
    (hs : Segment A B (Icc d 1) X) (he : X d = x) (hR : 0 ≤ R)
    (hb : ∀ s ∈ Icc d 1, ‖X s‖ ≤ R) :
    ∃ Y, IVP one_pos (block d 1 A) (block d 1 B) x Y ∧ ‖Y‖ ≤ R := by
  let w := fun s => d+(1-d)*s
  have hw : MapsTo w (Icc 0 1) (Icc d 1) := by
    intro t ht
    dsimp only [w]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hd.le) ht.1),
      by nlinarith [ht.2]⟩
  have h := hs.retime (A':=fun t => (1-d)*A (w t)) (B':=fun t => (1-d)*B (w t))
    w (fun _ => 1-d) hw (fun t _ => by
      simpa only [mul_one,w] using!
        ((((hasDerivAt_id' t).const_mul (1-d)).const_add d).hasDerivWithinAt (s:=Icc 0 1)))
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hA : ContinuousOn (fun t => (1-d)*A (w t)) (Icc 0 1) := by unfold w; fun_prop
  have hB : ContinuousOn (fun t => (1-d)*B (w t)) (Icc 0 1) := by unfold w; fun_prop
  have hsol : Solves 1 (fun t => (1-d)*A (w t)) (fun t => (1-d)*B (w t)) x
      (fun t => X (w t)) := ⟨by simp [w,he],h.cont,h⟩
  exact ⟨_,of_solves one_pos hA hB hsol,(ContinuousMap.norm_le _ hR).mpr
    fun t => hb (w t) (hw t.property)⟩

theorem uniform_late (h : Valid β) (hd : 0 < d) {s : ℝ} (hs : s ∈ Icc d 1) (x : ℝ) :
    ‖extend one_pos (flow one_pos (x,cubic,-β)) s‖ ≤ 2/Real.sqrt d := by
  have ht : s ∈ Icc (0:ℝ) 1 := ⟨hd.le.trans hs.1,hs.2⟩
  let t : Time := ⟨s,ht⟩
  let r := coord x
  have hl : Real.sqrt d ≤ w (r,t) := by
    rw [← Real.sqrt_sq (w_nonneg _)]
    exact Real.sqrt_le_sqrt (hs.1.trans (w_time r t))
  have hw := h.W_pos (inside_coord x) t
  have hp := Real.sqrt_pos.mpr hd
  have hc : |r.val| ≤ 1 := abs_le.mpr r.property
  rw [extend_at _ _ ht,h.flow_at,Real.norm_eq_abs,abs_div,abs_of_pos hw,div_le_div_iff₀ hw hp]
  change |r.val| * _ ≤ 2*W β (r,t)
  rw [W,ContinuousMap.mul_apply]
  nlinarith [mul_le_mul_of_nonneg_right hc hp.le,
    mul_le_mul_of_nonneg_left (h.pos (r,t)).le (w_nonneg (r,t))]

namespace Section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E → ℝ} {g : E → ℝ → ℝ} {p : E}
  {C : Frame a g p} (S : Section C)

theorem ready_flat (ha : a p = 0) (β : Arc 1) : S.Ready β := by
  have hd := sub_pos.mpr S.time.2
  apply damped _ _ hd
  intro t
  change (1-S.d) * coeff (a p) (move S.d t) ≤ _
  rw [coeff_apply,ha,zero_mul,zero_sub]
  nlinarith [t.property.2]

theorem ready_inward (ha : a p = 1) (hb : Fits (g p) β) (hv : Valid β) :
    S.Ready β := by
  let f := fun h => S.input p (C.Z p (0,h))
  have h₁ : Tendsto (fun h : ℝ => (p,(0:ℝ),h)) (𝓝[>] 0) (𝓝 (base p)) :=
    (show Continuous (fun h : ℝ => (p,(0:ℝ),h)) by fun_prop).continuousWithinAt
  have hz : Tendsto (fun h => C.Z p (0,h)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def,Function.uncurry,base] using!
      C.Z_reg.continuousAt.tendsto.comp h₁
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (S.input p 0)) :=
    (regular_slice S.input_reg.contDiffAt).continuousAt.tendsto.comp hz
  have hd := S.time.1
  have hc := closed_tube one_pos (slab S.d (coeff (a p))) (slab S.d (-β)) (2/Real.sqrt S.d)
  suffices he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ Y, IVP one_pos
      (slab S.d (coeff (a p))) (slab S.d (-β)) (f h) Y ∧ ‖Y‖ ≤ 2/Real.sqrt S.d by
    obtain ⟨Y,hY,_⟩ := hc.mem_of_tendsto hf he
    exact ⟨Y,hY⟩
  filter_upwards [h₁.eventually S.cross,self_mem_nhdsWithin] with h hq hh
  have he : ExistsOn one_pos (1/h,coeff (a p),-β) := by rw [ha,coeff_one]; apply hv.existsOn
  let X := extend one_pos (flow one_pos (1/h,coeff (a p),-β))
  have hs : Segment (extArc (coeff (a p))) (extArc (-β)) (Icc 0 1) X := by
    intro s hs
    simp only [extArc,ContinuousMap.coe_mk]
    rw [extend_at _ (coeff _) hs,extend_at _ (-β) hs]
    exact he.flow_ivp.derivative hs
  have hp (s) (hu : s ∈ Icc 0 1) : 0 < X s := by
    unfold X; rw [extend_at _ _ hu]
    exact (ivp_zero _ _ _).strictMono he.flow_ivp (one_div_pos.mpr hh) _
  have hX : X S.d = f h := (hq le_rfl hh β hb X hs
    ((extend_start _ _).trans he.flow_ivp.1) hp).2
  apply restricted_tube S.time.2 (hs.restrict (Icc_subset_Icc_left hd.le)) hX (by positivity)
  intro s hs
  unfold X
  rw [ha,coeff_one]
  exact uniform_late hv hd hs _

end Section
end AbelChebyshev.Intercept
end

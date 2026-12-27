module

public import Abel.Boundary.Track

/-!
# A logarithmic lower barrier for the scaled difference

It starts at time d > 0, so all its applications are to nonsingular
closed intervals. Only the choice of d uses a limit at zero.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace AbelChebyshev.Boundary

variable {H : ℝ} {E : Type} [TopologicalSpace E]
  {P : Ramp H} {F G : Force E} {z : E}

theorem Ramp.dominate (P : Ramp H) {f : ℝ → ℝ} (hc : Continuous f) (h : f 0 < 0) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 H, f t < M*P.p t := by
  have hu : ∀ᶠ a : ℝ in 𝓝 0, ∀ t ∈ Icc 0 H, f t < 0 ∨ a * f t < P.p t := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    rcases ht.1.eq_or_lt with he | hi
    · subst t
      have hv : ContinuousAt (fun v : ℝ × ℝ => f v.2) (0,0) := by fun_prop
      exact (hv.eventually (gt_mem_nhds h)).mono fun v hv => .inl hv
    · have hv : ContinuousAt (fun v : ℝ × ℝ => P.p v.2 - v.1*f v.2) (0,t) := by fun_prop
      filter_upwards [hv.eventually (lt_mem_nhds (a:=0) (by simpa using P.pos t ⟨hi,ht.2⟩))]
        with v hv
      exact .inr (sub_pos.mp hv)
  obtain ⟨a,ha,ha'⟩ := (Eventually.and (eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0))
    (hu.filter_mono nhdsWithin_le_nhds)).exists
  change 0 < a at ha
  refine ⟨a⁻¹,fun t ht => ?_⟩
  rw [lt_inv_mul_iff₀ ha]
  rcases ha' t ht with hi|hi
  · exact (mul_neg_of_pos_of_neg ha hi).trans_le (P.nonneg ht)
  exact hi

/-- Comparison on both pieces, with the limiting reciprocal profile. -/
structure Test (P : Ramp H) (F G : Force E) (z : E) where
  d : ℝ
  hd : d ∈ Ioo 0 H
  b : ℝ → ℝ
  db : ℝ → ℝ
  diff : ∀ t ∈ Icc d H, HasDerivAt b (db t) t
  cont : ∀ t ∈ Icc d H, ContinuousAt db t
  first : b d = 0
  last : 0 < b H
  early : ∀ t ∈ Icc 0 d,
    0 < (F.a z - G.a z) * P.p t + (F.g z t - G.g z t)
  late : ∀ t ∈ Icc d H,
    db t < F.a z + F.g z t / P.p t - (G.a z + G.g z t / P.p t)

theorem log_test (P : Ramp H) (h : G.g z 0 < F.g z 0) : Nonempty (Test P F G z) := by
  let J := fun t => (F.a z - G.a z) * P.p t + (F.g z t - G.g z t)
  have cj : Continuous J := by unfold J; fun_prop
  have j₀ : 0 < J 0 := by simpa [J] using h
  have hk : ∀ᶠ k : ℝ in 𝓝 0, k*P.q 0 - J 0 < 0 :=
    (show ContinuousAt (fun k : ℝ => k*P.q 0 - J 0) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using j₀))
  obtain ⟨k,hk,hk'⟩ := (Eventually.and (eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0))
    (hk.filter_mono nhdsWithin_le_nhds)).exists
  change 0 < k at hk
  obtain ⟨M,hM⟩ := P.dominate (f:=fun t => k*P.q t - J t) (by fun_prop) hk'
  have hl := (Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (neg_neg_of_pos hk)).atTop_add
    (show Tendsto (fun d => k*Real.log H - M*(H-d)) (𝓝[>] 0)
      (𝓝 (k*Real.log H - M*(H-0))) from
      (show ContinuousWithinAt (fun d : ℝ => k*Real.log H - M*(H-d)) (Ioi 0) 0 by fun_prop))
  obtain ⟨l,r,⟨hl₀,hr₀⟩,hpos⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (cj.continuousAt.eventually (lt_mem_nhds j₀))
  have hi : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo 0 (min H r) := Ioo_mem_nhdsGT (lt_min P.h hr₀)
  obtain ⟨d,⟨hd,hdr⟩,hdl⟩ := (hi.and (hl.eventually (eventually_gt_atTop 0))).exists
  refine ⟨d,⟨hd,lt_of_lt_of_le hdr (min_le_left ..)⟩,
    fun t => k*(Real.log t - Real.log d) - M*(t-d),
    fun t => k*t⁻¹ - M,?_,?_,by simp,by linarith,?_,?_⟩
  · intro t ht
    simpa only [mul_one] using!
      ((((Real.hasDerivAt_log (hd.trans_le ht.1).ne').sub_const (Real.log d)).const_mul k).sub
        (((hasDerivAt_id' t).sub_const d).const_mul M))
  · intro t ht
    exact (continuousAt_const.mul (continuousAt_id.inv₀ (hd.trans_le ht.1).ne')).sub continuousAt_const
  · intro t ht
    exact hpos ⟨hl₀.trans_le ht.1,ht.2.trans_lt (lt_of_lt_of_le hdr (min_le_right ..))⟩
  · intro t ht
    have ht' := hd.trans_le ht.1
    have hp := P.pos t ⟨ht',ht.2⟩
    have he : t⁻¹ * P.p t = P.q t := by rw [P.quotient,inv_mul_cancel_left₀ ht'.ne']
    have hh := hM t ⟨ht'.le,ht.2⟩
    dsimp only [J] at hh
    rw [← he] at hh
    apply lt_of_mul_lt_mul_right _ hp.le
    simp only [sub_mul,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith

end AbelChebyshev.Boundary
end

module

public import Abel.Infinite.Substitute

/-!
# Adjoin one sufficiently high derivative at infinity

The value of this derivative is arbitrary. Its weight exceeds all the
weights in the old set. The ordinary observations are retained exactly.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc Smooth

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {O : Arc 1 → Y} {S : Finset Row} {d e L ρ ε : ℝ} {g : Profile}
  {G : Targets Y S → Profile} {j : Row}

abbrev Extra (Y : Type) (S : Finset Row) := Targets Y S × ℝ

theorem free_insert {H : Extra Y S → Profile} (hH : Family d H 0)
    (h : ∀ᶠ v in 𝓝 0, augmented O S d j (slice (H v)) =
      augmented O S d j (slice (H 0)) + v) : Free O (insert j S) d (H 0) := by
  let f := fun v : Targets Y (insert j S) => ((v.1,
    fun l : ↥S => v.2 ⟨l.1,Finset.mem_insert_of_mem l.2⟩), v.2 ⟨j,Finset.mem_insert_self ..⟩)
  have hf : ContDiffAt ℝ 1 f 0 := by
    unfold f
    fun_prop
  have he : f 0 = 0 := rfl
  refine ⟨_,rfl,hH.comp hf he,?_⟩
  have hh := hf.continuousAt.eventually h
  filter_upwards [hh] with p hp
  refine Prod.ext ?_ ?_
  · have he' := congrArg (fun v => v.1.1) hp
    exact he'
  funext l
  obtain ⟨l,hl⟩ := l
  rcases Finset.mem_insert.mp hl with rfl|hl
  · have he' := congrArg Prod.snd hp
    exact he'
  · have he' := congrFun (congrArg (fun v => v.1.2) hp) ⟨l,hl⟩
    exact he'

theorem inserted_near (hG : Family d G 0) {v : ℝ → Extra Y S}
    (hv : Tendsto v (𝓝[>] 0) (𝓝 (0,e))) {k : ℕ} (hk : (k : ℝ) < L + 1) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] 0, Near k ε (insertProfile G L ρ (v ρ)) (G 0) := by
  have hg := hG.at.1
  have hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 2*ρ < 1 :=
    ((show ContinuousAt (fun ρ : ℝ => 2*ρ) 0 by fun_prop).eventually
      (gt_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
  filter_upwards [scaled_near hv.snd_nhds hk (half_pos hε),hv.fst_nhds.eventually
    (hg.close k (half_pos hε)),hv.fst_nhds.eventually hG,hp,eventually_mem_nhdsWithin]
    with ρ hs ho hq h₁ hρ
  apply Near.triangle _ ho
  intro n hn
  have hc := (scaled_compact hρ h₁ L).smul (v ρ).2
  unfold insertProfile
  rw [timeJet_add hq.1.compact.smooth hc.smooth,dist_eq_norm,add_sub_cancel_left]
  simpa using hs n hn

theorem inserted_family (hG : Family d G 0) {R : External S × Extra Y S → Extra Y S}
    (hc : ContDiffAt ℝ 1 R (0,0)) (he : R (0,0) = (0,e)) (hL : 0 < L)
    (hS : ∀ l ∈ S, cost l < L) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, Family ρ
      (fun v => insertProfile G L ρ (R (extParam S L ρ,v))) 0 := by
  have hξ := extParam_zero hL hS
  have hξ₀ := hξ.prodMk_nhds (tendsto_const_nhds (x:=(0:Extra Y S)))
  have hr := hc.continuousAt.tendsto.comp hξ₀
  rw [he] at hr
  have hu := ((power_zero hL).mul hr.snd_nhds).abs
  have hd := hG.at.2.pos
  have hdt : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 2*ρ < d :=
    ((show ContinuousAt (fun ρ : ℝ => 2*ρ) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hd))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hξ₀.eventually (hc.eventually (by simp)),
    hr.fst_nhds.eventually hG.eventually_nhds,
    hu.eventually (gt_mem_nhds (a:=a/2) (by simpa using half_pos a_pos)),
    hdt,eventually_mem_nhdsWithin] with ρ hr hf hu hd hρ
  have hq : ContDiffAt ℝ 1 (fun v => R (extParam S L ρ,v)) 0 :=
    hr.comp (f:=fun v => (extParam S L ρ,v)) 0 (by fun_prop)
  exact Family.insert (Family.comp hf hq.fst rfl) hq.snd hρ hd hu

theorem model_actual (hG : Family d G 0) {R : External S × Extra Y S → Extra Y S}
    (hc : ContDiffAt ℝ 1 R (0,0)) (he : R (0,0) = (0,e))
    (hj : 0 < cost j) (hS : ∀ l ∈ S, cost l < cost j)
    (hsol : ∀ᶠ w in 𝓝 (0,0), model O S d j G w.1 (R w) =
      model O S d j G 0 (0,e) + w.2) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᶠ v in 𝓝 0,
      augmented O S ρ j (slice (insertProfile G (cost j) ρ (R (extParam S (cost j) ρ,v)))) =
        model O S d j G 0 (0,e) + v := by
  let l : Filter (ℝ × Extra Y S) := (𝓝[>] 0) ×ˢ 𝓝 0
  have hρ : Tendsto Prod.fst l (𝓝[>] 0) := tendsto_fst
  have hv : Tendsto Prod.snd l (𝓝 0) := tendsto_snd
  have hξ := ((extParam_zero hj hS).comp hρ).prodMk_nhds hv
  have hr := hc.continuousAt.tendsto.comp hξ
  rw [he] at hr
  have ha := (hρ.prodMk hr).eventually (model_eval hG hj e O)
  exact (ha.and (hξ.eventually hsol) |>.mono fun _ h => h.1.trans h.2).curry

variable [CompleteSpace Y]

/-- Increase a single escape jet to any value, preserving the old rows
and the ability to vary all the rows in the enlarged system. -/
theorem Free.raise (h : Free O S d g) (ho : Regular O) (hj : 0 < cost j)
    (hS : ∀ l ∈ S, cost l < cost j) (target : ℝ)
    {k : ℕ} (hk : (k : ℝ) < cost j + 1) (hε : 0 < ε) :
    ∃ d' g', Free O (insert j S) d' g' ∧ Near k ε g' g ∧
      bundle O S d' (slice g') = bundle O S d (slice g) ∧
      reading d' j (slice g') = target := by
  obtain ⟨G,rfl,hG,h⟩ := h
  have hj' : 0 < j.2 := by
    by_contra! h
    unfold cost weight at hj
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_sub,mul_neg,mul_one] at hj
    exact (neg_neg_of_pos (exponent_pos j.1)).not_gt hj
  let e := (target - reading d j (slice (G 0))) / gain d j (slice (G 0))
  have ht : model O S d j G 0 (0,e) = (bundle O S d (slice (G 0)),target) := by
    rw [model_zero]
    simp only [e,div_mul_cancel₀ _ (gain_ne hG.at.2 hj'),add_sub_cancel]
  obtain ⟨R,hc,he,hs⟩ := solve (model_regular ho hG j e) (model_inverse ho hG h j hj' e)
  have hr := hc.continuousAt.tendsto.comp
    ((extParam_zero hj hS).prodMk_nhds (tendsto_const_nhds (x:=(0:Extra Y S))))
  rw [he] at hr
  obtain ⟨ρ,hf,ha,hn⟩ := ((inserted_family hG hc he hj hS).and
    ((model_actual hG hc he hj hS hs).and (inserted_near hG hr hk hε))).exists
  let H := fun v => insertProfile G (cost j) ρ (R (extParam S (cost j) ρ,v))
  have heq : augmented O S ρ j (slice (H 0)) = model O S d j G 0 (0,e) := by
    simpa using ha.self_of_nhds
  refine ⟨ρ,H 0, free_insert (H:=H) hf ?_,hn,?_,?_⟩
  · rw [heq]
    exact ha
  · exact congrArg Prod.fst (heq.trans ht)
  · exact congrArg Prod.snd (heq.trans ht)

end AbelChebyshev.Infinite
end

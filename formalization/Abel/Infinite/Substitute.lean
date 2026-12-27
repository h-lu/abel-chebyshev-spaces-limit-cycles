module

public import Abel.Infinite.Model

/-!
# Evaluation of the regular system on the actual scales
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc Smooth

def extParam (S : Finset Row) (L ρ : ℝ) : External S :=
  (slice (scaled L ρ), ρ^L, fun i => ρ^exponent i, fun j => ρ^(L-cost j))

variable {L d e : ℝ} {g : Profile} {S : Finset Row}

theorem extParam_zero (hL : 0 < L) (hS : ∀ j ∈ S, cost j < L) :
    Tendsto (extParam S L) (𝓝[>] 0) (𝓝 0) :=
  (scaled_slice hL).prodMk_nhds ((power_zero hL).prodMk_nhds
    ((tendsto_pi_nhds.mpr fun i => power_zero (exponent_pos i)).prodMk_nhds
    (tendsto_pi_nhds.mpr fun j => power_zero (sub_pos.mpr (hS j j.2)))))

theorem factor_power {ρ : ℝ} (hρ : 0 < ρ) (L e : ℝ) (j : Row) :
    ρ^exponent j.1 * (ρ^L * e) / (ρ^exponent j.1)^j.2 = ρ^(L-cost j) * e := by
  rw [← Real.rpow_mul_natCast hρ.le,← mul_assoc,← Real.rpow_add hρ,
    mul_div_right_comm,← Real.rpow_sub hρ]
  unfold cost weight
  ring_nf

variable {D : Type} {l : Filter D} {ρ u : D → ℝ} {f : D → Profile}

theorem pulse_reading (h : Entry d g) (hL : 0 < L)
    (hρ : Tendsto ρ l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 e))
    (hf : Tendsto (fun q => slice (f q)) l (𝓝 (slice g)))
    (he : ∀ᶠ q in l, Entry d (f q)) (j : Row) :
    ∀ᶠ q in l, reading (ρ q) j (slice (f q + u q • scaled L (ρ q))) =
      change d j (slice (f q)) ((ρ q)^exponent j.1) ((ρ q)^L) ((ρ q)^(L-cost j)) (u q) := by
  have ht := ((power_zero hL).comp hρ).mul hu
  rw [zero_mul] at ht
  have ht' : Tendsto (fun q => (ρ q)^L*u q) l (𝓝 0) := ht
  have hrs := hρ.mono_right nhdsWithin_le_nhds
  have hj := (hf.prodMk_nhds (((power_zero (exponent_pos j.1)).comp hρ).prodMk_nhds ht')).eventually
    (incoming_jet ((outer_regular h j.1).of_le (by simp))
      ((transition_regular j.1).of_le (by simp)) (transition_id j.1) j.2)
  have hi := (hrs.prodMk_nhds ht').eventually (insertion j.1 h.pos)
  have hw := (hrs.const_mul 2).eventually (gt_mem_nhds (a:=d) (by simpa using h.pos))
  have hv := ht'.abs.eventually (gt_mem_nhds (a:=a/2) (by simpa using half_pos a_pos))
  filter_upwards [hρ.eventually eventually_mem_nhdsWithin,he,hi,hj,hw,hv]
    with q hρ hf hi hj hd hu
  have hp := hf.add_pulse hρ hd hu
  have htr := hi hρ _ hf
  have hr := hj (Real.rpow_pos_of_pos hρ (exponent j.1)).ne'
  dsimp only [Function.comp_apply] at hr htr
  rw [mul_scaled,reading_eq hp,htr.iteratedDeriv_eq]
  have heq := outer_eq ⟨hf.pos.le,hf.lt.le⟩ j.1 (f q)
  unfold incoming at hr
  simp only [heq] at hr
  rw [factor_power hρ L (u q) j] at hr
  unfold incoming change reading
  rw [heq]
  exact hr

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {O : Arc 1 → Y} {G : Targets Y S → Profile}

def augmented (O : Arc 1 → Y) (S : Finset Row) (d : ℝ) (j : Row) (u : Arc 1) :
    Targets Y S × ℝ := (bundle O S d u,reading d j u)

def insertProfile (G : Targets Y S → Profile) (L ρ : ℝ) (p : Targets Y S × ℝ) :=
  G p.1 + p.2 • scaled L ρ

theorem model_eval (hG : Family d G 0) {j : Row} (hj : 0 < cost j) (e : ℝ)
    (O : Arc 1 → Y) :
    ∀ᶠ w : ℝ × (Targets Y S × ℝ) in (𝓝[>] 0) ×ˢ 𝓝 (0,e),
      augmented O S w.1 j (slice (insertProfile G (cost j) w.1 w.2)) =
        model O S d j G (extParam S (cost j) w.1) w.2 := by
  let l : Filter (ℝ × (Targets Y S × ℝ)) := (𝓝[>] 0) ×ˢ 𝓝 (0,e)
  have hr : Tendsto Prod.fst l (𝓝[>] 0) := tendsto_fst
  have hv : Tendsto Prod.snd l (𝓝 ((0:Targets Y S),e)) := tendsto_snd
  have hp := hv.fst_nhds
  have he : ∀ᶠ w in l, Entry d (G w.2.1) := hp.eventually (hG.mono fun _ h => h.2)
  have ht : Tendsto (fun w => slice (G w.2.1)) l (𝓝 (slice (G 0))) :=
    hG.at.1.regular.continuousAt.tendsto.comp hp
  have hh := pulse_reading (f:=fun w => G w.2.1) hG.at.2 hj hr hv.snd_nhds ht he
  filter_upwards [hh j,eventually_all.mpr (fun r : ↥S => hh r.1)] with w hj hS
  refine Prod.ext (Prod.ext ?_ (funext fun r => hS r)) ?_
  · simp only [augmented,insertProfile,bundle,model,extParam,map_add,map_smul]
  · simpa only [augmented,model,extParam,insertProfile,sub_self,Real.rpow_zero] using! hj

end AbelChebyshev.Infinite
end

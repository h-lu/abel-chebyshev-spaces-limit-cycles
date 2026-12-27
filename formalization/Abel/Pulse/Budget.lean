module

public import Abel.Pulse.Smoothing

/-!
# Real derivative and complex error budget after solving the equations
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Pulse
open Global Inward Intercept

variable {K : Set ℂ} {l n m : ℕ} {ε a ρ η : ℝ} {b c : Coeff}

theorem small_move (hb : ContDiff ℝ ω b.1) (hc : ContDiff ℝ ω c.1)
    (h : Close K l ε c 0) (ha : 0 < a) {e : ℝ} (he : ‖e‖ < a) :
    Close K l (a*ε) (b + e • c) b := by
  have hmul {r : ℝ} (hr : 0 ≤ r) (hr' : r < ε) : ‖e‖ * r < a*ε :=
    (mul_le_mul_of_nonneg_right he.le hr).trans_lt (mul_lt_mul_of_pos_left hr' ha)
  constructor
  · intro j hj x hx
    have hv := h.real j hj x hx
    change dist (iteratedDeriv j c.1 x) (iteratedDeriv j 0 x) < ε at hv
    rw [iteratedDeriv_const_zero,dist_zero_right] at hv
    change dist (iteratedDeriv j (((b.1):ℝ → ℝ) + fun t => e*c.1 t) x)
      (iteratedDeriv j b.1 x) < a*ε
    rw [iteratedDeriv_add (hb.contDiffAt.of_le (by simp))
      ((contDiffAt_const.mul hc.contDiffAt).of_le (by simp)),iteratedDeriv_const_mul_field,
      dist_eq_norm,add_sub_cancel_left,norm_mul]
    exact hmul (norm_nonneg _) hv
  intro z hz
  have hv := h.complex z hz
  change dist (c.2 z) 0 < ε at hv
  rw [dist_zero_right] at hv
  change dist (b.2 z + e • c.2 z) (b.2 z) < a*ε
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul]
  exact hmul (norm_nonneg _) hv

theorem adjust_near (h : localized K ρ) (hη : 0 < η) (ha : 0 < a) (hb : Nice K b)
    (h₁ : Close K l (ε/2/a) (piece m n true ρ η) 0)
    (h₂ : Close K l (ε/2/a) (piece m n false ρ η) 0)
    {e : ℝ} (he : ‖e‖ < a) (hd : ‖mismatch n b‖ < a) :
    Close K l ε (adjust m n ρ η e b) b := by
  have hp := (piece_nice h hη m n true).time
  have hc := (piece_nice h hη m n false).time
  have ht : ContDiff ℝ ω (b + e • piece m n true ρ η).1 :=
    hb.time.add (contDiff_const.mul hp)
  have hq := (small_move ht hc h₂ ha hd).triangle (small_move hb.time hp h₁ ha he)
  rwa [mul_div_cancel₀ _ ha.ne',add_halves] at hq

abbrev State (Y : Type) (m : ℕ) := Y × Vec m × ℝ

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {G : Args Y m → Coeff} {S : Sites} {O : Line → Y} {v : Vec m} {e : ℝ}

def point (ρ : ℝ) (r : State Y m) : Args Y m := rescale ρ (r.1,r.2.1)

def trial (n : ℕ) (G : Args Y m → Coeff) (ρ η : ℝ) (r : State Y m) :=
  adjust m n ρ η r.2.2 (G (point ρ r))

theorem point_reg : ContDiff ℝ ω (Function.uncurry (point (Y:=Y) (m:=m))) :=
  rescale_reg.comp (f:=fun z : ℝ × State Y m => (z.1,z.2.1,z.2.2.1)) (by fun_prop)

theorem point_at (ρ : ℝ) : ContDiff ℝ ω (point (Y:=Y) (m:=m) ρ) :=
  point_reg.comp (f:=fun r => (ρ,r)) (by fun_prop)

theorem point_lim (v : Vec m) (e : ℝ) :
    Tendsto (Function.uncurry point) (𝓝 (0,(0:Y),v,e)) (𝓝 0) := by
  simpa [Function.uncurry,point] using! (point_reg (Y:=Y) (m:=m)).continuous.tendsto (0,0,v,e)

theorem trial_near (hK : Region K) (hg : Plot K G 0) (hn : m ≤ n)
    (hl : l+2 ≤ m) (he : 0 < ε) {u : ℝ → State Y m}
    (hu : Tendsto u (𝓝[>] 0) (𝓝 (0,v,e))) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ z : ℝ × State Y m in 𝓝 (0,u ρ),
      0 < z.1 → Close K l ε (trial n G ρ z.1 z.2) (G 0) := by
  obtain ⟨a,ha'⟩ := exists_gt (max ‖e‖ ‖mismatch n (G 0)‖)
  have ha : 0 < a := (norm_nonneg _).trans_lt ((max_lt_iff.mp ha').1)
  have hd : 0 < ε/2/2/a := by positivity
  have h₁ : ∀ᶠ z : ℝ × State Y m in 𝓝 (0,0,v,e), ‖z.2.2.2‖ < a ∧
      ‖mismatch n (G (point z.1 z.2))‖ < a ∧ Nice K (G (point z.1 z.2)) ∧
      Close K l (ε/2) (G (point z.1 z.2)) (G 0) := by
    have ht := point_lim (Y:=Y) v e
    have h₀ : ‖e‖ < a ∧ ‖mismatch n (G 0)‖ < a := max_lt_iff.mp ha'
    have hc : ContinuousAt (fun z : ℝ × State Y m => ‖z.2.2.2‖) (0,0,v,e) := by fun_prop
    exact (hc.eventually (gt_mem_nhds h₀.1)).and
      ((ht.eventually ((mismatch_reg hg n).continuousAt.norm.eventually (gt_mem_nhds h₀.2))).and
        ((ht.eventually (hg.near.mono fun _ h => h.nice)).and
          (ht.eventually (hg.close hK.compact l (half_pos he)))))
  have ht : Tendsto (fun ρ => (ρ,u ρ)) (𝓝[>] 0) (𝓝 (0,0,v,e)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hu
  filter_upwards [localized_near hK,ht.eventually h₁.eventually_nhds,
    piece_close hK true hn hl hd,piece_close hK false hn hl hd] with ρ hρ hr h₁ h₂
  have hj : ContinuousAt (fun z : ℝ × State Y m => (ρ,z.2)) (0,u ρ) := by fun_prop
  filter_upwards [continuousAt_fst.eventually h₁,continuousAt_fst.eventually h₂,
    hj.eventually hr] with z hp hc ⟨hr,hd,hb,ht⟩ hη
  exact (adjust_near hρ hη ha hb hp hc hr hd).halves ht

end AbelChebyshev.Pulse
end

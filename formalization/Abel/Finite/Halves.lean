module

public import Abel.Finite.Shape
public import Abel.Boundary.Separation

/-!
# Application of the two-track comparison to the actual Abel equation

For positive initial data start at the two endpoints and move to the
midpoint. For negative initial data start at the midpoint and move to
the two endpoints. Both reference profiles are then increasing.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace AbelChebyshev.Finite.Scale
open Arc Boundary
variable {T : ℝ} (C : Scale T) {n : ℕ}

def posRamp : Ramp (T/2) where
  h := half_pos C.ht
  p := C.s
  dp := fun t => -C.δ * u T t
  q := fun t => C.δ * (T-t)/2
  diff := C.s_deriv
  quotient := by intro t; unfold s; ring
  cont := by fun_prop
  pos := by
    intro t ht
    have := C.pos
    have := ht.1
    have : 0 < T - t := by linarith [ht.1,ht.2]
    unfold s
    positivity

def negRamp : Ramp (T/2) where
  h := half_pos C.ht
  p := fun t => C.δ * t^2/2
  dp := fun t => C.δ * t
  q := fun t => C.δ * t/2
  diff := by
    intro t
    convert! (((hasDerivAt_id' t).fun_pow 2).const_mul C.δ).div_const 2 using 1
    norm_num
    ring
  quotient := by intro t; ring
  cont := by fun_prop
  pos := fun t ht => div_pos (mul_pos C.pos (sq_pos_of_pos ht.1)) two_pos

@[simp] theorem negRamp_end : C.negRamp.p (T/2) = C.peak := by
  change C.δ * (T/2)^2/2 = _
  unfold peak
  ring

def force (n : ℕ) (c θ τ : ℝ) (w : ℝ → ℝ) (hw : Continuous w) : Force (Param n) where
  a := fun z => -θ*τ*c*z.1
  g := fun z t => -τ*C.gen c z (w t)
  ca := by fun_prop
  cg := by
    have hc : Continuous (fun v : Param n × ℝ => C.gen c v.1 (w v.2)) :=
      C.F_regular.continuous.comp (f:=fun v : Param n × ℝ => ((c,0,v.1),w v.2)) (by fun_prop)
    exact continuous_const.mul hc

def posL (n : ℕ) (c : ℝ) := C.force n c 1 1 id continuous_id
def posR (n : ℕ) (c : ℝ) := C.force n c 1 (-1) (fun t => T-t) (by fun_prop)
def negL (n : ℕ) (c : ℝ) := C.force n c (-1) (-1) (fun t => T/2-t) (by fun_prop)
def negR (n : ℕ) (c : ℝ) := C.force n c (-1) 1 (fun t => T/2+t) (by fun_prop)

variable {C} {c r θ τ : ℝ} {x : Arc T} {y : Variation n}

theorem coeff_derivative (hx : IVP C.ht (C.cubic c y) (C.affine c y) r x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (extend C.ht x)
      (y.1 * C.gen c y.2 t * extend C.ht x t ^3 +
        (C.δ * u T t + y.1*c*y.2.1) * extend C.ht x t ^2) (Icc 0 T) t := by
  have hd := hx.2 t ht
  rw [extend_at _ _ ht] at hd
  rw [extend_at _ _ ht]
  simp only [cubic,affine,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul,scalar_apply,
    generator_apply,linear_apply] at hd
  exact hd

theorem track (hx : IVP C.ht (C.cubic c y) (C.affine c y) r x)
    (hs : θ = 1 ∧ 0 < r ∨ θ = -1 ∧ r < 0)
    (P : Ramp (T/2)) (w : ℝ → ℝ) (hw : ∀ t, HasDerivAt w τ t)
    (map : MapsTo w (Icc 0 (T/2)) (Icc 0 T))
    (hp : ∀ t, P.dp t = -θ * τ * C.δ * u T (w t)) :
    Track P (C.force n c θ τ w (continuous_iff_continuousAt.mpr fun t =>
      (hw t).continuousAt)) y (fun t => θ / extend C.ht x (w t)) := by
  have hθ : θ ≠ 0 := by rcases hs with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  have hh : θ^2 = 1 := by rcases hs with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  constructor
  · intro t ht
    rw [extend_at _ _ (map ht)]
    rcases hs with ⟨rfl,hr⟩|⟨rfl,hr⟩
    · exact div_pos one_pos ((ivp_zero C.ht _ _).strictMono hx hr _)
    · exact div_pos_of_neg_of_neg neg_one_lt_zero (hx.strictMono (ivp_zero C.ht _ _) hr _)
  · intro t ht
    have hn : extend C.ht x (w t) ≠ 0 := by
      rw [extend_at _ _ (map ht)]
      exact hx.nonzero (hs.elim (fun h => h.2.ne') (fun h => h.2.ne)) _
    have hd := (coeff_derivative hx (map ht)).comp t (hw t).hasDerivWithinAt map
    have hq := (hasDerivWithinAt_const t (Icc 0 (T/2)) θ).div hd hn
    rw [hp]
    convert! hq using 1
    simp only [Function.comp_apply,force]
    field_simp
    grind [= pow_two]

variable {z : Param n}

theorem positive_guard (hf : C.gen c z 0 < 0) (hs : C.gen c z 0 + C.gen c z T ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ y : Variation n in 𝓝 (0,z), 0 < y.1 →
      ∀ r : ℝ, 0 < r → ∀ x, IVP C.ht (C.cubic c y) (C.affine c y) r x →
      x (stop C.ht) = r → a ≤ 1/r := by
  have hp : 0 < (C.posL n c).g z 0 := by simpa [posL,force] using hf
  have hn : (C.posL n c).g z 0 ≠ (C.posR n c).g z 0 := by
    simp only [posL,posR,force,id_eq,sub_zero]
    intro e
    exact hs (by linarith)
  obtain ⟨a,ha,h⟩ := separated C.posRamp (.inl hp) hn
  refine ⟨a,ha,?_⟩
  filter_upwards [h] with y hy hε r hr x hx hclos
  have hl : MapsTo id (Icc 0 (T/2)) (Icc 0 T) :=
    fun _ hi => ⟨hi.1,hi.2.trans (half_le_self C.ht.le)⟩
  have hL := track hx (θ:=1) (.inl ⟨rfl,hr⟩) C.posRamp id hasDerivAt_id hl
    (by intro t; change -C.δ * u T t = -1 * 1 * C.δ * u T t; ring)
  have hR := track hx (θ:=1) (.inl ⟨rfl,hr⟩) C.posRamp (fun t => T-t)
    (fun t => (hasDerivAt_id' t).const_sub T) (fun _ hi => reflect_mem (hl hi))
    (by intro t; change -C.δ * u T t = -1 * -1 * C.δ * u T (T-t); rw [reflect_u]; ring)
  have hg := (hy hε _ _ hL hR (by simp [hx.1,hclos])
    (by simp [show T-T/2 = T/2 by ring])).1
  simpa [hx.1] using hg

theorem negative_guard (hs : C.gen c z (T/2) ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ y : Variation n in 𝓝 (0,z), 0 < y.1 →
      ∀ r : ℝ, r < 0 → ∀ x, IVP C.ht (C.cubic c y) (C.affine c y) r x →
      x (stop C.ht) = r → C.peak + b ≤ -1/r := by
  have hp : 0 < (C.negL n c).g z 0 ∨ 0 < (C.negR n c).g z 0 := by
    simp only [negL,negR,force,add_zero,sub_zero]
    rcases hs.lt_or_gt with h|h
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  have hn : (C.negL n c).g z 0 ≠ (C.negR n c).g z 0 := by
    simp only [negL,negR,force,add_zero,sub_zero]
    intro e
    exact hs (by linarith)
  obtain ⟨b,hb,h⟩ := separated C.negRamp hp hn
  refine ⟨b,hb,?_⟩
  filter_upwards [h] with y hy hε r hr x hx hclos
  have ht := C.ht
  have hl : MapsTo (fun t => T/2-t) (Icc 0 (T/2)) (Icc 0 T) :=
    fun t hi => ⟨by linarith [hi.2],by linarith [hi.1]⟩
  have hm : MapsTo (fun t => T/2+t) (Icc 0 (T/2)) (Icc 0 T) :=
    fun t hi => ⟨by linarith [hi.1],by linarith [hi.2]⟩
  have hL := track hx (θ:=-1) (.inr ⟨rfl,hr⟩) C.negRamp (fun t => T/2-t)
    (fun t => (hasDerivAt_id' t).const_sub (T/2)) hl
    (by intro t; change C.δ*t = - -1 * -1 * C.δ * u T (T/2-t); unfold u; ring)
  have hR := track hx (θ:=-1) (.inr ⟨rfl,hr⟩) C.negRamp (fun t => T/2+t)
    (fun t => (hasDerivAt_id' t).const_add (T/2)) hm
    (by intro t; change C.δ*t = - -1 * 1 * C.δ * u T (T/2+t); unfold u; ring)
  have hg := (hy hε _ _ hL hR (by simp)
    (by simp [show T/2+T/2 = T by ring,hx.1,hclos])).2
  simpa [hx.1] using hg

/-- Exhaust the entire domain by combining the two reciprocal estimates
with compact exclusion for the normalized reduced displacement. -/
theorem compact_guard (hf : C.gen c z 0 < 0) (hs : C.gen c z 0 + C.gen c z T ≠ 0)
    (hm : C.gen c z (T/2) ≠ 0) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ C.good ∧
      ∀ᶠ y : Variation n in 𝓝 (0,z), 0 < y.1 →
        ∀ r x, IVP C.ht (C.cubic c y) (C.affine c y) r x → x (stop C.ht) = r → r ∈ K := by
  obtain ⟨a,ha,h₁⟩ := positive_guard hf hs
  obtain ⟨b,hb,h₂⟩ := negative_guard hm
  have hp := C.peak_pos
  have hp' := add_pos hp hb
  refine ⟨Icc (-1 / (C.peak+b)) (1/a),isCompact_Icc,?_,?_⟩
  · intro r hr
    have h := mul_le_mul_of_nonneg_right hr.1 hp.le
    have h' : 0 < 1 + -1/(C.peak+b)*C.peak := by
      field_simp
      linarith
    exact h'.trans_le (add_le_add_right h 1)
  · filter_upwards [h₁,h₂] with y h₁ h₂ hε r x hx he
    have hl : -1/(C.peak+b) < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hp'
    have hu : 0 < 1/a := one_div_pos.mpr ha
    rcases lt_trichotomy r 0 with hr|rfl|hr
    · have hh := (le_div_iff_of_neg hr).mp (h₂ hε r hr x hx he)
      exact ⟨(div_le_iff₀ hp').mpr (by linarith),(hr.trans hu).le⟩
    · exact ⟨hl.le,hu.le⟩
    · have hh := (le_div_iff₀ hr).mp (h₁ hε r hr x hx he)
      exact ⟨(hl.trans hr).le,(le_div_iff₀ ha).mpr (by linarith)⟩

end AbelChebyshev.Finite.Scale
end

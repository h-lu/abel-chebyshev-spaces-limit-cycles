module

public import Abel.Infinite.Outward

/-!
# A first integral on each signed half

The same identity, with a source term, controls the derivative of a
localized change to the cubic coefficient.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc

def χ (i : Bool) (t v : ℝ) := (v-α i*t)*(v+β i*t)^q i
def kernel (i : Bool) (t v : ℝ) := exponent i * (v+β i*t)^(q i-1)
def coord (i : Bool) (t x : ℝ) := χ i t (sign i/x)

variable (i : Bool) {t v x : ℝ}

@[simp] theorem χ_zero (hv : 0 < v) : χ i 0 v = v^exponent i := by
  simp [χ,exponent,Real.rpow_add hv]
@[simp] theorem χ_root (i : Bool) (t : ℝ) : χ i t (α i * t) = 0 := by simp [χ]

theorem χ_scale {c : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hv : 0 < v) :
    χ i (c*t) (c*v) = c^exponent i * χ i t v := by
  have h := add_nonneg hv.le (mul_nonneg (β_pos i).le ht)
  unfold χ exponent
  rw [show c*v+β i*(c*t) = c*(v+β i*t) by ring,Real.mul_rpow hc.le h,
    Real.rpow_add hc,Real.rpow_one]
  ring

theorem χ_deriv (hw : 0 < v+β i*t) :
    HasDerivAt (χ i t) (v*kernel i t v) v := by
  have hd := ((hasDerivAt_id' v).sub_const (α i*t)).mul
    (((hasDerivAt_id' v).add_const (β i*t)).rpow_const (p:=q i) (.inl hw.ne'))
  convert! hd using 1
  unfold kernel exponent
  rw [Real.rpow_sub_one hw.ne']
  field_simp
  linear_combination t * q_mul i

theorem χ_strict (ht : 0 ≤ t) : StrictMonoOn (χ i t) (Ioi 0) := by
  have h (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) := χ_deriv i (t:=t)
    (add_pos_of_pos_of_nonneg hs (mul_nonneg (β_pos i).le ht))
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun s hs =>
    (h s hs).continuousAt.continuousWithinAt)
  intro s hs
  have hp : 0 < s := interior_subset hs
  rw [(h s hp).deriv]
  exact mul_pos hp (mul_pos (exponent_pos i)
    (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hp (mul_nonneg (β_pos i).le ht)) _))

theorem χ_smooth (hw : 0 < v+β i*t) :
    ContDiffAt ℝ ω (Function.uncurry (χ i)) (t,v) := by
  unfold Function.uncurry χ
  exact (by fun_prop :
      ContDiffAt ℝ ω (fun w : ℝ × ℝ => w.2 - α i*w.1) (t,v)).mul
    ((show ContDiffAt ℝ ω (fun w : ℝ × ℝ => w.2 + β i*w.1) (t,v) by fun_prop).rpow
      contDiffAt_const hw.ne')

theorem χ_source {s : Set ℝ} {V : ℝ → ℝ} {g : ℝ} (ht : 0 ≤ t) (hv : 0 < V t)
    (hd : HasDerivWithinAt V (sign i*b + (a*t+g)/V t) s t) :
    HasDerivWithinAt (fun u => χ i u (V u)) (g * kernel i t (V t)) s t := by
  have hw := add_pos_of_pos_of_nonneg hv (mul_nonneg (β_pos i).le ht)
  have hi := (hasDerivAt_id' t).hasDerivWithinAt (s:=s)
  have he := (hd.sub (hi.const_mul (α i))).mul
    ((hd.add (hi.const_mul (β i))).rpow_const (p:=q i) (.inl hw.ne'))
  convert! he using 1
  simp only [Pi.add_apply,Pi.sub_apply,mul_one]
  unfold kernel exponent
  rw [Real.rpow_sub_one hw.ne', ← α_sub_β,← α_mul_β i]
  unfold q
  have ha := α_pos i
  field_simp
  ring

theorem coord_source {s : Set ℝ} {X : ℝ → ℝ} {g : C(ℝ,ℝ)}
    (hX : Segment (A g) B s X) (hs : t ∈ s) (ht : 0 ≤ t)
    (hv : 0 < sign i / X t) :
    HasDerivWithinAt (fun u => coord i u (X u))
      (g t * kernel i t (sign i/X t)) s t := by
  apply χ_source i (V:=fun u => sign i/X u) ht hv
  have hn : X t ≠ 0 := by intro h; simp [h] at hv
  have he := (hasDerivWithinAt_const t s (sign i)).div (hX t hs) hn
  convert! he using 1
  simp only [A_apply,B_apply]
  have hθ := sign_ne i
  field_simp
  ring_nf
  simp

theorem signed_of_mono {f : ℝ → ℝ} (hf : StrictMono f) (h₀ : f 0 = 0)
    (hx : 0 < sign i/x) : 0 < sign i/f x := by
  rcases div_pos_iff.mp hx with ⟨h,hx⟩ | ⟨h,hx⟩
  · exact div_pos h (h₀.symm.trans_lt (hf hx))
  · exact div_pos_of_neg_of_neg h ((hf hx).trans_eq h₀)

variable {l r : ℝ} {g : C(ℝ,ℝ)}

theorem out_sign (hg : Good g) (hl : 0 ≤ l) (hr : l < r)
    (hx : 0 < sign i/x) : 0 < sign i/out g l r x :=
  signed_of_mono i (hg.mono hl hr) (hg.zero hl hr) hx

theorem segment_sign (hg : Good g) (hl : 0 ≤ l) {X : ℝ → ℝ} (hx : Segment (A g) B (Icc l r) X)
    (h : 0 < sign i/X l) (ht : t ∈ Icc l r) : 0 < sign i/X t := by
  rcases ht.1.eq_or_lt with ht'|ht'
  · rwa [← ht']
  have he : Connects (A g) B l t (X l) (X t) :=
    ⟨X,hx.restrict (Icc_subset_Icc_right ht.2),rfl,rfl⟩
  rw [he.unique (hg.connects hl ht' _) ht']
  exact out_sign i hg hl ht' h

/-- The unperturbed outgoing flow is translation in the invariant coordinate
with zero source, also for a starting time strictly after 0. -/
theorem base_conserves (hl : 0 ≤ l) (hr : l < r) (hx : 0 < sign i/x) :
    coord i r (out 0 l r x) = coord i l x := by
  obtain ⟨X,hX,rfl',he⟩ := base_good.connects hl hr x
  rw [← he,← rfl']
  rw [← rfl'] at hx
  have hd (s) (hs : s ∈ Icc l r) :
      HasDerivWithinAt (fun t => coord i t (X t)) 0 (Icc l r) s := by
    simpa using coord_source i hX hs (hl.trans hs.1) (segment_sign i base_good hl hX hx hs)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f':=fun _ => (0:ℝ)) hd (C:=0) (by simp) r (right_mem_Icc.mpr hr.le)
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

theorem coord_injective (ht : 0 ≤ t) {y : ℝ} (hx : 0 < sign i/x) (hy : 0 < sign i/y)
    (he : coord i t x = coord i t y) : x = y := by
  have eq := (χ_strict i ht).injOn (show sign i/x ∈ Ioi 0 from hx) hy he
  rw [div_eq_mul_inv,div_eq_mul_inv] at eq
  exact inv_injective (mul_left_cancel₀ (sign_ne i) eq)

end AbelChebyshev.Infinite
end

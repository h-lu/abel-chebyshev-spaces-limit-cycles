module

public import Abel.Pulse.Template
public import Abel.Limit.Analytic

/-!
# Shrinking the pulse and the end-jet correction

The independent variable of the profile is u. Its right-end time is
t = 1−u and its short-block time w = t/ρ². The factor at the other
endpoint ensures vanishing through order n after regularization.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Pulse
open Global Smooth Inward

def degree (m n : ℕ) (i : Bool) : ℕ := if i then 2*m-3 else 2*n

def layer (n : ℕ) (i : Bool) (ρ η w : ℝ) :=
  template n i η w * (1-ρ^2*w/2)^(n+1)

def piece (m n : ℕ) (i : Bool) (ρ η : ℝ) : Coeff :=
  (⟨fun u => ρ^degree m n i * layer n i ρ η ((1-u)/ρ^2),by
    have hc := template_cont n i η
    unfold layer; fun_prop⟩,
    fun z => (ρ:ℂ)^degree m n i *
      (templateC n i η ((1-z)/(ρ:ℂ)^2) * (1-(ρ:ℂ)^2*((1-z)/(ρ:ℂ)^2)/2)^(n+1)))

def localized (K : Set ℂ) (ρ : ℝ) :=
  0 < ρ ∧ ρ < 1 ∧ ∀ i : Bool, ∀ z ∈ K, (argC i ((1-z)/(ρ:ℂ)^2)).re < 0

variable {ρ η w : ℝ} {K : Set ℂ}

theorem piece_val (m n : ℕ) (i : Bool) (ρ η x : ℝ) :
    (piece m n i ρ η).1 x = ρ^degree m n i * layer n i ρ η ((1-x)/ρ^2) := rfl

theorem piece_real (m n : ℕ) (i : Bool) (ρ η x : ℝ) :
    (piece m n i ρ η).2 (x:ℂ) = ↑((piece m n i ρ η).1 x) := by
  have h := template_real n i η ((1-x)/ρ^2)
  push_cast at h
  simp [piece,layer,h]

theorem layer_smooth (n : ℕ) (i : Bool) :
    ContDiff ℝ n (fun z : (ℝ × ℝ) × ℝ => layer n i z.1.1 z.1.2 z.2) := by
  exact ((template_smooth n i).comp (f:=fun z : (ℝ × ℝ) × ℝ => (z.1.2,z.2))
    (by fun_prop)).mul (by fun_prop)

theorem layer_off (n : ℕ) (i : Bool) (ρ : ℝ) (h : w ≤ -1 ∨ 1 ≤ w) :
    layer n i ρ 0 w = 0 := by rw [layer,template_off _ _ h,zero_mul]

theorem piece_smooth (m n : ℕ) (i : Bool) (ρ : ℝ) :
    ContDiff ℝ n (fun z : ℝ × ℝ => (piece m n i ρ z.1).1 z.2) :=
  contDiff_const.mul ((layer_smooth n i).comp (f:=fun z : ℝ × ℝ => ((ρ,z.1),(1-z.2)/ρ^2))
    (by fun_prop))

theorem piece_reg (m n : ℕ) (i : Bool) (ρ : ℝ) {x : ℝ}
    (h : arg i ((1-x)/ρ^2) ≠ 0 ∨ η ≠ 0) :
    ContDiffAt ℝ ω (fun z : ℝ × ℝ => (piece m n i ρ z.1).1 z.2) (η,x) := by
  have hd := (template_reg n i h).comp (f:=fun z : ℝ × ℝ => (z.1,(1-z.2)/ρ^2)) (η,x)
    (by fun_prop)
  exact contDiffAt_const.mul (hd.mul (by fun_prop))

theorem piece_off (m n : ℕ) (i : Bool) (hp : 0 < ρ) {x : ℝ} (h : ρ^2 ≤ 1-x) :
    (piece m n i ρ 0).1 x = 0 := by
  rw [piece_val,layer_off n i ρ (.inr ((one_le_div (by positivity)).mpr h)),mul_zero]

theorem localized_near (hK : Region K) : ∀ᶠ ρ in 𝓝[>] (0:ℝ), localized K ρ := by
  let A := fun (i : Bool) (ρ : ℝ) (z : ℂ) =>
    ((ρ:ℂ)^2)^2 - ((rate i:ℂ)*(1-z)-(shift i:ℂ)*(ρ:ℂ)^2)^2
  have he (i : Bool) : ∀ᶠ ρ in 𝓝 (0:ℝ), ∀ z ∈ K, (A i ρ z).re < 0 := by
    apply hK.compact.eventually_forall_of_forall_eventually
    intro z hz
    have hp := hK.inside hz
    change 2 * |z.im| < 1-z.re at hp
    have hn : (A i 0 z).re < 0 := by
      have h₁ : z.im^2 < (1-z.re)^2 := by
        have hh : |z.im| < |1-z.re| := by linarith [abs_nonneg z.im,le_abs_self (1-z.re)]
        exact sq_lt_sq.mpr hh
      have h₂ : 0 < rate i := by cases i <;> norm_num [rate]
      simp only [A,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,zero_sub]
      simp only [Complex.neg_re,sq,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
      nlinarith [mul_lt_mul_of_pos_left h₁ (sq_pos_of_pos h₂)]
    have hc : ContinuousAt (fun w : ℝ × ℂ => (A i w.1 w.2).re) (0,z) := by unfold A; fun_prop
    exact hc.eventually (gt_mem_nhds hn)
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    (eventually_all.mpr he).filter_mono nhdsWithin_le_nhds] with ρ hρ h₁ h
  change 0 < ρ at hρ
  refine ⟨hρ,h₁,fun i z hz => ?_⟩
  have hu : (↑((ρ^2)^2):ℂ) * argC i ((1-z)/(ρ:ℂ)^2) = A i ρ z := by
    have h₀ : (ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    unfold argC A
    push_cast
    field_simp
  have ht := h i z hz
  rw [← hu,Complex.re_ofReal_mul] at ht
  exact neg_of_mul_neg_right ht (by positivity)

end AbelChebyshev.Pulse
end

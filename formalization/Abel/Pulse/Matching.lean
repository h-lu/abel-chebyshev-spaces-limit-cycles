module

public import Abel.Pulse.Bounds
public import Abel.Seed.Leading

/-!
# Exact matching of one additional time jet

The correction profile contributes precisely one to the normalized
degree n coefficient on the right and zero to all lower coefficients.
Its reflected profile on the left vanishes to order at least n+1.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Pulse
open Global Intercept Smooth

def mismatch (n : ℕ) (b : Coeff) := taylor n (lower b) - taylor n (upper b)

def adjust (m n : ℕ) (ρ η e : ℝ) (b : Coeff) :=
  b + e • piece m n true ρ η + mismatch n b • piece m n false ρ η

variable {m n j : ℕ} {ρ η : ℝ} {b : Coeff} {K : Set ℂ}

theorem mismatch_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Coeff} {p : E} (h : Plot K G p) (n : ℕ) :
    ContDiffAt ℝ ω (mismatch n ∘ G) p :=
  ((iteratedDeriv_parameter h.lower_reg n).div_const _).sub
    ((iteratedDeriv_parameter h.upper_reg n).div_const _)

theorem lower_reg (h : localized K ρ) (m n : ℕ) (i : Bool) (η : ℝ) :
    ContDiffAt ℝ ω (fun z : ℝ × ℝ => lower (piece m n i ρ z.1) z.2) (η,0) := by
  have h₀ := h.1
  have h₁ : 1 ≤ (1-(0-1))/ρ^2 := by
    rw [one_le_div (by positivity)]; nlinarith [h.2.1]
  exact ((piece_reg m n i ρ (x:=0-1) (η:=η) (.inl (outside i (.inr h₁)).ne)).comp
    (f:=fun z : ℝ × ℝ => (z.1,z.2-1)) (η,0) (by fun_prop)).neg

theorem upper_reg (m n : ℕ) (i : Bool) (ρ η : ℝ) :
    ContDiffAt ℝ ω (fun z : ℝ × ℝ => upper (piece m n i ρ z.1) z.2) (η,0) := by
  have he : arg i ((1-(1-0))/ρ^2) ≠ 0 := by simpa using arg_zero i
  exact (piece_reg m n i ρ (x:=1-0) (η:=η) (.inl he)).comp
    (f:=fun z : ℝ × ℝ => (z.1,1-z.2)) (η,0) (by fun_prop)

theorem lower_analytic (h : localized K ρ) (m n : ℕ) (i : Bool) (η : ℝ) :
    AnalyticAt ℝ (lower (piece m n i ρ η)) 0 :=
  regular_slice (F:=fun a => lower (piece m n i ρ a)) (lower_reg h m n i η)

theorem upper_analytic (m n : ℕ) (i : Bool) (ρ η : ℝ) :
    AnalyticAt ℝ (upper (piece m n i ρ η)) 0 :=
  regular_slice (F:=fun a => upper (piece m n i ρ a)) (upper_reg m n i ρ η)

theorem lower_zero (h : localized K ρ) (m : ℕ) (i : Bool) (η : ℝ) (hj : j ≤ n) :
    taylor j (lower (piece m n i ρ η)) = 0 := by
  let g := fun t => -(ρ^degree m n i * template n i η ((1-(t-1))/ρ^2) * (1/2)^(n+1))
  have hc : ContinuousAt g 0 := by
    have := template_cont n i η
    unfold g; fun_prop
  have he : lower (piece m n i ρ η) =ᶠ[𝓝[>] 0] fun t => t^(n+1) * g t := by
    apply Eventually.of_forall
    intro t
    have hp := h.1
    rw [lower,piece_val,layer,mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne'),
      show 1 - (1-(t-1))/2 = t*(1/2) by ring1,mul_pow]
    unfold g; ring1
  rw [right_taylor (lower_analytic h m n i η).contDiffAt hc he j (by omega),
    zero_pow (by omega),zero_mul]

theorem upper_row (m : ℕ) (i : Bool) (ρ η : ℝ) (hj : j ≤ n) :
    taylor j (upper (piece m n i ρ η)) =
      (0:ℝ)^(power n i-j) * (ρ^degree m n i * (mask n i η 0 * (ρ^2)⁻¹^(power n i))) := by
  let g := fun t => ρ^degree m n i *
    (mask n i η (t/ρ^2) * (ρ^2)⁻¹^(power n i) * (1-ρ^2*(t/ρ^2)/2)^(n+1))
  have hc : ContinuousAt g 0 := by
    have hm : Continuous (fun t => mask n i η (t/ρ^2)) :=
      (mask_smooth n i).continuous.comp (f:=fun t => (η,t/ρ^2)) (by fun_prop)
    unfold g; fun_prop
  have he : upper (piece m n i ρ η) =ᶠ[𝓝[>] 0] fun t => t^(power n i)*g t := by
    apply Eventually.of_forall
    intro t
    rw [upper,piece_val,layer,template,sub_sub_cancel]
    unfold g
    simp only [div_eq_mul_inv,mul_pow]
    ring1
  rw [right_taylor (upper_analytic m n i ρ η).contDiffAt hc he j (by
    unfold power; split <;> omega)]
  simp [g]

theorem upper_zero (m : ℕ) (ρ η : ℝ) (hj : j ≤ n) :
    taylor j (upper (piece m n true ρ η)) = 0 := by
  rw [upper_row m _ _ _ hj,zero_pow (by simp [power]; omega),zero_mul]

theorem upper_unit (m : ℕ) (hp : 0 < ρ) (η : ℝ) (hj : j ≤ n) :
    taylor j (upper (piece m n false ρ η)) = if j = n then 1 else 0 := by
  rw [upper_row m _ _ _ hj]
  by_cases he : j = n
  · subst j
    simp only [degree,power,Bool.false_eq_true,ite_false,Nat.sub_self,pow_zero,one_mul,mask_start,
      ite_true,inv_pow,← pow_mul]
    exact mul_inv_cancel₀ (pow_ne_zero _ hp.ne')
  rw [zero_pow (by simp [power]; omega),zero_mul,ite_eq_right he]

theorem same_adjust (h : localized K ρ) (hb : Same n (lower b) (upper b)) (m : ℕ) (η e : ℝ) :
    Same (n+1) (lower (adjust m n ρ η e b)) (upper (adjust m n ρ η e b)) := by
  let P := piece m n true ρ η
  let C := piece m n false ρ η
  let d := mismatch n b
  have hl : lower (adjust m n ρ η e b) =
      (lower b + (fun t => e * lower P t)) + (fun t => d * lower C t) := by
    ext t; simp [lower,adjust,P,C,d]; ring1
  have hr : upper (adjust m n ρ η e b) =
      (upper b + (fun t => e * upper P t)) + (fun t => d * upper C t) := rfl
  have hp : AnalyticAt ℝ (fun t => e * lower P t) 0 := (analyticAt_const (v:=e)).mul (lower_analytic h m n true η)
  have hc : AnalyticAt ℝ (fun t => d * lower C t) 0 := (analyticAt_const (v:=d)).mul (lower_analytic h m n false η)
  have hp' : AnalyticAt ℝ (fun t => e * upper P t) 0 := (analyticAt_const (v:=e)).mul (upper_analytic m n true ρ η)
  have hc' : AnalyticAt ℝ (fun t => d * upper C t) 0 := (analyticAt_const (v:=d)).mul (upper_analytic m n false ρ η)
  rw [hl,hr]
  refine ⟨(hb.l.add hp).add hc,(hb.r.add hp').add hc',fun j hj => ?_⟩
  have hj' : j ≤ n := Nat.le_of_lt_succ hj
  have h₁ := lower_zero h m true η hj'
  have h₂ := lower_zero h m false η hj'
  have h₃ := upper_zero m ρ η hj'
  have h₄ := upper_unit m h.1 η hj'
  apply (div_left_inj₀ (show (j.factorial:ℝ) ≠ 0 by positivity)).mp
  rw [iteratedDeriv_add (hb.l.add hp).contDiffAt hc.contDiffAt,
    iteratedDeriv_add (hb.r.add hp').contDiffAt hc'.contDiffAt,
    iteratedDeriv_add hb.l.contDiffAt hp.contDiffAt,
    iteratedDeriv_add hb.r.contDiffAt hp'.contDiffAt]
  simp only [iteratedDeriv_const_mul_field,add_div,mul_div_assoc,P,C]
  unfold taylor at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  rcases hj'.eq_or_lt with rfl|hj
  · simp [d,mismatch,taylor]
  rw [ite_eq_right hj.ne,hb.eq _ hj]

end AbelChebyshev.Pulse
end

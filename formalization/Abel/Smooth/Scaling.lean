module

public import Abel.Smooth.Division

/-!
# A rescaled change of the incoming coordinate

For a local transition W with W(0,z)=z and an endpoint map E, write
E(p,a W(b,z/a))−E(p,z) as a b times a smooth function of p,a,b,z/a.
Its n-th jet at z=0 therefore scales by a b / a^n. The remaining
factor is smooth even when both parameters vanish.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Smooth

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (F : P → ℝ → ℝ) (W : ℝ → ℝ → ℝ)

def incoming (p : P) (a b z : ℝ) := F p (a * W b (z/a))

def response (p : P) (a b z : ℝ) :=
  secant (F p) (a*z) (a*(W b z-z)) * step (fun u => W u z) b

def effect (n : ℕ) (p : P) (a b : ℝ) := iteratedDeriv n (response F W p a b) 0

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem effect_zero (n : ℕ) (p : P) :
    effect F W n p 0 0 =
      deriv (F p) 0 * iteratedDeriv n (fun z => deriv (fun u => W u z) 0) 0 := by
  unfold effect
  have he : response F W p 0 0 = fun z => deriv (F p) 0 * deriv (fun u => W u z) 0 := by
    funext z; simp [response]
  rw [he,iteratedDeriv_const_mul_field]

variable {F W} {p : P}

theorem response_smooth (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,0))
    (hw : ContDiffAt ℝ ∞ (Function.uncurry W) (0,0)) :
    ContDiffAt ℝ ∞
      (fun v : (P × ℝ × ℝ) × ℝ => response F W v.1.1 v.1.2.1 v.1.2.2 v.2)
      ((p,0,0),0) := by
  have hs := joint_secant hf
  have hu : ContDiffAt ℝ ∞ (Function.uncurry (fun z u => W u z)) (0,0) :=
    hw.comp (f:=fun v : ℝ × ℝ => (v.2,v.1)) (0,0) (by fun_prop)
  have hd := joint_step (F:=fun z u => W u z) hu
  let x : (P × ℝ × ℝ) × ℝ := ((p,0,0),0)
  let g := fun v : (P × ℝ × ℝ) × ℝ =>
    ((v.1.1, v.1.2.1*v.2),v.1.2.1 * (W v.1.2.2 v.2 - v.2))
  have hw' : ContDiffAt ℝ ∞ (fun v : (P × ℝ × ℝ) × ℝ => W v.1.2.2 v.2) x :=
    hw.comp (f:=fun v : (P × ℝ × ℝ) × ℝ => (v.1.2.2,v.2)) x (by fun_prop)
  have he : g x = ((p,0),0) := by simp [g,x]
  rw [← he] at hs
  exact (hs.comp (f:=g) x (by unfold g; fun_prop)).mul
    (hd.comp (f:=fun v : (P × ℝ × ℝ) × ℝ => (v.2,v.1.2.2)) x (by fun_prop))

theorem effect_smooth (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,0))
    (hw : ContDiffAt ℝ ∞ (Function.uncurry W) (0,0)) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun v : P × ℝ × ℝ => effect F W n v.1 v.2.1 v.2.2) (p,0,0) :=
  partial_d (F:=fun v : P × ℝ × ℝ => response F W v.1 v.2.1 v.2.2)
    (response_smooth hf hw) n

theorem response_eq (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,0))
    (hw : ContDiffAt ℝ ∞ (Function.uncurry W) (0,0))
    (hi : ∀ᶠ z in 𝓝 0, W 0 z = z) :
    ∀ᶠ v : (P × ℝ × ℝ) × ℝ in 𝓝 ((p,0,0),0),
      F v.1.1 (v.1.2.1 * W v.1.2.2 v.2) - F v.1.1 (v.1.2.1 * v.2) =
        v.1.2.1 * v.1.2.2 * response F W v.1.1 v.1.2.1 v.1.2.2 v.2 := by
  have hu : ContDiffAt ℝ ∞ (Function.uncurry (fun z u => W u z)) (0,0) :=
    hw.comp (f:=fun v : ℝ × ℝ => (v.2,v.1)) (0,0) (by fun_prop)
  let x : (P × ℝ × ℝ) × ℝ := ((p,0,0),0)
  let g := fun v : (P × ℝ × ℝ) × ℝ =>
    ((v.1.1,v.1.2.1*v.2),v.1.2.1*(W v.1.2.2 v.2 - v.2))
  have hw' : ContinuousAt (fun v : (P × ℝ × ℝ) × ℝ => W v.1.2.2 v.2) x :=
    (hw.comp (f:=fun v : (P × ℝ × ℝ) × ℝ => (v.1.2.2,v.2)) x (by fun_prop)).continuousAt
  have hg : ContinuousAt g x := by unfold g; fun_prop
  have he : g x = ((p,0),0) := by simp [g,x]
  have h := joint_secant_eq hf
  rw [← he] at h
  have ht : Tendsto (fun v : (P × ℝ × ℝ) × ℝ => (v.2,v.1.2.2)) (𝓝 x) (𝓝 (0,0)) :=
    (show Continuous (fun v : (P × ℝ × ℝ) × ℝ => (v.2,v.1.2.2)) by fun_prop).tendsto x
  filter_upwards [hg.eventually h, ht.eventually (joint_factor (F:=fun z u => W u z) hu),
    (continuous_snd.tendsto x).eventually hi] with v h₁ h₂ h₃
  dsimp only [g] at h₁ h₂ h₃
  rw [show v.1.2.1 * v.2 + v.1.2.1 * (W v.1.2.2 v.2 - v.2) =
      v.1.2.1 * W v.1.2.2 v.2 by ring] at h₁
  rw [h₃] at h₂
  rw [h₁,response, h₂]
  ring

theorem incoming_jet (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,0))
    (hw : ContDiffAt ℝ ∞ (Function.uncurry W) (0,0))
    (hi : ∀ᶠ z in 𝓝 0, W 0 z = z) (n : ℕ) :
    ∀ᶠ v : P × ℝ × ℝ in 𝓝 (p,0,0), v.2.1 ≠ 0 →
      iteratedDeriv n (incoming F W v.1 v.2.1 v.2.2) 0 =
        iteratedDeriv n (F v.1) 0 + v.2.1 * v.2.2 / v.2.1^n * effect F W n v.1 v.2.1 v.2.2 := by
  have he := response_eq hf hw hi
  have hr := (response_smooth hf hw).of_le (m:=n) (by simp)
  have hu : ∀ᶠ v : P × ℝ × ℝ in 𝓝 (p,0,0), ContDiffAt ℝ n (F v.1) 0 := by
    have ht : Tendsto (fun v : P × ℝ × ℝ => (v.1,(0:ℝ))) (𝓝 (p,0,0)) (𝓝 (p,0)) :=
      continuousAt_fst.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually ((hf.of_le (m:=n) (by simp)).eventually (by simp))] with v h
    exact h.comp (f:=fun z => (v.1,z)) 0 (by fun_prop)
  rw [nhds_prod_eq] at he
  have ht : Tendsto (fun v : P × ℝ × ℝ => (v,(0:ℝ))) (𝓝 (p,0,0)) (𝓝 ((p,0,0),0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hu,he.curry,ht.eventually (hr.eventually (by simp))]
    with ⟨q,a,b⟩ hq he hr ha
  change a ≠ 0 at ha
  have hr' : ContDiffAt ℝ n (response F W q a b) 0 :=
    hr.comp (f:=fun z => ((q,a,b),z)) 0 (by fun_prop)
  have hq' : ContDiffAt ℝ n (fun z => F q (a*z)) 0 := by
    have hc : ContDiffAt ℝ n (F q) (a*0) := by simpa using hq
    exact hc.comp (f:=fun z => a*z) 0 (by fun_prop)
  have eq : (fun z => incoming F W q a b (a*z)) =ᶠ[𝓝 0]
      (fun z => F q (a*z)) + (fun z => a*b * response F W q a b z) := by
    filter_upwards [he] with z hz
    rw [incoming,mul_div_cancel_left₀ _ ha, Pi.add_apply]
    exact sub_eq_iff_eq_add'.mp hz
  have hu' := eq.iteratedDeriv_eq n
  rw [scale_deriv,iteratedDeriv_add hq' (contDiffAt_const.mul hr'),scale_deriv,
    iteratedDeriv_const_mul_field,mul_zero] at hu'
  dsimp only [effect]
  field_simp
  linarith

end AbelChebyshev.Smooth
end

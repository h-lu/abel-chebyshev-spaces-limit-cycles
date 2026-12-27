module

public import Abel.Finite.Jets
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Smooth division at a regular section

A parameter may lie in a normed space. The formula for the quotient
is also valid at the base point, which lets us move interpolation
conditions into or away from a repeated node.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ → ℝ} {p : E} {x : ℝ}

theorem joint_d (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x)) :
    ContDiffAt ℝ ∞ (fun z : E × ℝ => deriv (F z.1) z.2) (p,x) := by
  have hc : ContDiffAt ℝ ∞
      (Function.uncurry (fun z : E × ℝ => F z.1)) ((p,x),x) := by
    exact hf.comp (f := fun z : (E × ℝ) × ℝ => (z.1.1,z.2)) ((p,x),x) (by fun_prop)
  have hd := hc.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)
  exact hd.clm_apply (contDiffAt_const (c := (1:ℝ)))

theorem joint (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x)) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun z : E × ℝ => iteratedDeriv n (F z.1) z.2) (p,x) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]; exact hf
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact joint_d (F:=fun q => iteratedDeriv n (F q)) ih

theorem partial_d (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x)) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun q => iteratedDeriv n (F q) x) p :=
  (joint hf n).comp (f := fun q => (q,x)) _ (by fun_prop)

theorem smooth_integral {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (Function.uncurry F) (p,t)) :
    ContDiffAt ℝ ∞ (fun v => ∫ t in a..b, F v t) p := by
  rw [contDiffAt_infty]
  intro n
  have hu : ∀ᶠ v in 𝓝 p, ∀ t ∈ uIcc a b, ContDiffAt ℝ n (Function.uncurry F) (v,t) := by
    apply isCompact_uIcc.eventually_forall_of_forall_eventually
    intro t ht
    exact (contDiffAt_infty.mp (hf t ht) n).eventually (by simp)
  obtain ⟨u,hsub,hop,hm⟩ := mem_nhds_iff.mp hu
  have hc : ContDiffOn ℝ (↑(n : ℕ∞) : ℕ∞ω) (Function.uncurry F) (u ×ˢ uIcc a b) :=
    fun v hv => (hsub hv.1 _ hv.2).contDiffWithinAt
  exact (hc.parametric_intervalIntegral hop).contDiffAt (hop.mem_nhds hm)

def step (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..1, deriv f (t*x)

@[simp] theorem step_zero (f : ℝ → ℝ) : step f 0 = deriv f 0 := by
  simp [step]

theorem joint_step (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,0)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun v => step (F v))) (p,0) := by
  apply smooth_integral (F:=fun v : E × ℝ => fun t => deriv (F v.1) (t*v.2))
  intro t _
  have hd : ContDiffAt ℝ ∞ (fun z : E × ℝ => deriv (F z.1) z.2) (p,t*0) := by
    simpa using joint_d hf
  exact hd.comp (f := fun w : (E × ℝ) × ℝ => (w.1.1, w.2*w.1.2))
    ((p,0),t) (by fun_prop)

theorem joint_factor (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,0)) :
    ∀ᶠ v : E × ℝ in 𝓝 (p,0), F v.1 v.2 - F v.1 0 = v.2 * step (F v.1) v.2 := by
  have he : ∀ᶠ v : E × ℝ in 𝓝 (p,0), ∀ t ∈ uIcc (0:ℝ) 1,
      ContDiffAt ℝ 1 (Function.uncurry F) (v.1,t*v.2) := by
    apply isCompact_uIcc.eventually_forall_of_forall_eventually
    intro t _
    have ht : Tendsto (fun w : (E × ℝ) × ℝ => (w.1.1,w.2*w.1.2)) (𝓝 ((p,0),t)) (𝓝 (p,0)) := by
      simpa using (show Continuous (fun w : (E × ℝ) × ℝ => (w.1.1,w.2*w.1.2)) by fun_prop).tendsto ((p,0),t)
    exact ht.eventually ((hf.of_le (m:=1) (by simp)).eventually (by simp))
  filter_upwards [he] with v hv
  have hs (t) (ht : t ∈ uIcc (0:ℝ) 1) : ContDiffAt ℝ 1 (F v.1) (t*v.2) :=
    (hv t ht).comp (f:=fun s => (v.1,s)) _ (by fun_prop)
  have hc : ContinuousOn (fun t => v.2 * deriv (F v.1) (t*v.2)) (uIcc 0 1) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have hd : ContinuousAt (deriv (F v.1)) (t*v.2) :=
      ((hs t ht).continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y:=(1:ℝ)))
    exact continuousAt_const.mul (hd.comp (f:=fun s : ℝ => s*v.2) (by fun_prop))
  rw [step,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => F v.1 (t*v.2)) _
      hc.intervalIntegrable,one_mul,zero_mul]
  intro t ht
  simpa only [Function.comp_def,one_mul,mul_one,mul_comm] using!
    (((hs t ht).differentiableAt (by simp)).hasDerivAt.comp t ((hasDerivAt_id' t).mul_const v.2))

theorem smooth_step {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    ContDiffAt ℝ ∞ (step f) 0 := by
  have hs : ContDiffAt ℝ ∞ (Function.uncurry (fun _ : ℝ => f)) (0,0) :=
    hf.comp (f:=Prod.snd) ((0:ℝ),(0:ℝ)) contDiffAt_snd
  exact (joint_step hs).comp (f:=fun x => (0,x)) _ (by fun_prop)

theorem factor {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    ∀ᶠ x : ℝ in 𝓝 0, f x - f 0 = x * step f x := by
  have hs : ContDiffAt ℝ ∞ (Function.uncurry (fun _ : ℝ => f)) (0,0) :=
    hf.comp (f:=Prod.snd) ((0:ℝ),(0:ℝ)) contDiffAt_snd
  exact (continuous_const.prodMk continuous_id).continuousAt.eventually (joint_factor hs)

theorem mul_x_deriv {f : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ (↑(n+1):ℕ∞ω) f 0) :
    iteratedDeriv (n+1) (fun x => x * f x) 0 = (n+1:ℝ) * iteratedDeriv n f 0 := by
  rw [iteratedDeriv_fun_mul (f:=fun x => x) (g:=f) contDiffAt_id hf,
    Finset.sum_eq_single_of_mem 1 (by simp)]
  · simp [iteratedDeriv_fun_id_zero]
  intro i _ hi
  simp [iteratedDeriv_fun_id_zero,hi]

theorem step_deriv {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (n : ℕ) :
    iteratedDeriv (n+1) f 0 = (n+1:ℝ) * iteratedDeriv n (step f) 0 := by
  have he : f =ᶠ[𝓝 0] fun x => f 0 + x * step f x :=
    (factor hf).mono fun _ h => (sub_eq_iff_eq_add'.mp h)
  rw [he.iteratedDeriv_eq,iteratedDeriv_const_add (Nat.succ_pos n),
    mul_x_deriv ((smooth_step hf).of_le (by simp))]

def drop : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n+1, f => step (drop n f)

theorem joint_drop (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,0)) (n : ℕ) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun v => drop n (F v))) (p,0) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact joint_step (F:=fun v => drop n (F v)) ih

theorem drop_smooth {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (n : ℕ) :
    ContDiffAt ℝ ∞ (drop n f) 0 := by
  induction n with
  | zero => exact hf
  | succ _ ih => exact smooth_step ih

theorem drop_deriv {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (m n : ℕ) :
    iteratedDeriv (n+m) f 0 * (n.factorial : ℝ) =
      ((n+m).factorial : ℝ) * iteratedDeriv n (drop m f) 0 := by
  induction m generalizing n with
  | zero => simp [drop,mul_comm]
  | succ m ih =>
    have hh := ih (n+1)
    rw [step_deriv (drop_smooth hf m) n, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one] at hh
    rw [show n + (m+1) = n+1+m by omega,drop]
    apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
    linarith

theorem drop_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (m : ℕ) :
    drop m f 0 = iteratedDeriv m f 0 / m.factorial := by
  have h := drop_deriv hf m 0
  simp only [zero_add,Nat.factorial_zero,Nat.cast_one,mul_one,iteratedDeriv_zero] at h
  rw [eq_div_iff (by positivity),mul_comm,h]

theorem joint_drop_factor (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,0))
    {m : ℕ} (hv : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (F q) 0 ∧
      ∀ j < m, iteratedDeriv j (F q) 0 = 0) :
    ∀ᶠ v : E × ℝ in 𝓝 (p,0), F v.1 v.2 = v.2^m * drop m (F v.1) v.2 := by
  induction m with
  | zero => simp [drop]
  | succ m ih =>
    have he := joint_factor (F:=fun q => drop m (F q)) (joint_drop hf m)
    have hu := ih (hv.mono fun _ h => ⟨h.1,fun j hj => h.2 _ (by omega)⟩)
    have hv' : ∀ᶠ v : E × ℝ in 𝓝 (p,0), ContDiffAt ℝ ∞ (F v.1) 0 ∧
        ∀ j < m+1, iteratedDeriv j (F v.1) 0 = 0 := (continuous_fst.tendsto (p,(0:ℝ))).eventually hv
    filter_upwards [he,hu,hv'] with v he hu hv
    rw [drop_zero hv.1,hv.2 m (Nat.lt_succ_self _),zero_div,sub_zero] at he
    rw [hu,he,pow_succ,mul_assoc,drop]

def secant (f : ℝ → ℝ) (x h : ℝ) := step (fun u => f (x+u)) h

@[simp] theorem secant_zero (f : ℝ → ℝ) (x : ℝ) : secant f x 0 = deriv f x := by
  rw [secant,step_zero,deriv_comp_const_add,add_zero]

theorem joint_secant (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x)) :
    ContDiffAt ℝ ∞ (fun v : (E × ℝ) × ℝ => secant (F v.1.1) v.1.2 v.2) ((p,x),0) := by
  apply joint_step (F:=fun w : E × ℝ => fun u => F w.1 (w.2+u))
  have h : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x+0) := by simpa
  exact h.comp (f:=fun v : (E × ℝ) × ℝ => (v.1.1,v.1.2+v.2)) ((p,x),(0:ℝ)) (by fun_prop)

theorem joint_secant_eq (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x)) :
    ∀ᶠ v : (E × ℝ) × ℝ in 𝓝 ((p,x),0),
      F v.1.1 (v.1.2+v.2) - F v.1.1 v.1.2 = v.2 * secant (F v.1.1) v.1.2 v.2 := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x+0) := by simpa
  simpa only [add_zero] using! joint_factor (p:=(p,x))
    (F:=fun w : E × ℝ => fun u => F w.1 (w.2+u))
    (h.comp (f:=fun v : (E × ℝ) × ℝ => (v.1.1,v.1.2+v.2)) ((p,x),(0:ℝ)) (by fun_prop))

theorem scale_deriv (f : ℝ → ℝ) (c : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => f (c*t)) x = c^n * iteratedDeriv n f (c*x) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have he : (deriv fun t => f (c*t)) = fun t => c * deriv f (c*t) :=
      funext fun t => deriv_comp_mul_left c f t
    rw [iteratedDeriv_succ',he,iteratedDeriv_const_mul_field,ih,iteratedDeriv_succ',pow_succ']
    ring

end AbelChebyshev.Smooth
end

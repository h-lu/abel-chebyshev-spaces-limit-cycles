module

public import Abel.Finite.Interpolate

/-!
# Passing from the first variation to genuine solution paths

We use F = G/(ε c) on nonzero scales and an analytic formula for F at
zero. At ε = 0 it is exactly the interpolated model at every admissible
initial value. There is no division by the initial value.
-/

@[expose] public noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Polynomial
namespace AbelChebyshev.Finite
open Arc

abbrev Variation (n : ℕ) := ℝ × Param n

namespace Scale
variable {T : ℝ} (C : Scale T) {n : ℕ}

def oddPart (T : ℝ) : Arc T := ⟨fun t => u T t ^ 3 + u T t, by unfold u; fun_prop⟩

def generator (c : ℝ) (z : Param n) : Arc T := oddPart T + c • C.liftPoly (density z)

def cubic (c : ℝ) (y : Variation n) : Arc T := y.1 • C.generator c y.2

def affine (c : ℝ) (y : Variation n) : Arc T :=
  C.linear + scalar T (y.1 * c * y.2.1)

def data (c : ℝ) (y : Variation n) (r : ℝ) : Arc.Data T := (r,C.cubic c y,C.affine c y)

def normalized (c : ℝ) (y : Variation n) (r : ℝ) : ℝ :=
  T * y.2.1 + c⁻¹ * total C.ht (C.generator c y.2 * flow C.ht (C.data c y r))

theorem generator_apply (c : ℝ) (z : Param n) (t : Icc (0:ℝ) T) :
    C.generator c z t = u T t ^ 3 + u T t + c * (density z).eval (C.s t) := by
  simp only [generator, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,lift_apply]
  rfl

theorem reflect_mem {t : ℝ} (ht : t ∈ Icc 0 T) : T-t ∈ Icc 0 T :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

theorem reflect_u (T t : ℝ) : u T (T-t) = -u T t := by unfold u; ring

theorem total_linear : total C.ht C.linear = 0 := by
  apply total_odd
  intro t ht
  rw [extend_at _ _ (reflect_mem ht), extend_at _ _ ht, linear_apply, linear_apply]
  change C.δ * u T (T-t) = -(C.δ * u T t)
  rw [reflect_u,mul_neg]

theorem total_odd_base {r : ℝ} (hr : r ∈ C.good) :
    total C.ht (oddPart T * C.base r) = 0 := by
  apply total_odd
  intro t ht
  rw [extend_at _ _ (reflect_mem ht), extend_at _ _ ht, ContinuousMap.mul_apply,
    ContinuousMap.mul_apply, base_at hr,base_at hr]
  change (u T (T-t)^3 + u T (T-t)) * (r / (1 + r*C.s (T-t))) =
    -((u T t^3 + u T t) * (r / (1 + r*C.s t)))
  rw [reflect_u,s_reflect]
  ring

theorem reduced_normalized {c : ℝ} (hc : c ≠ 0) (y : Variation n) (r : ℝ) :
    reduced C.ht (C.cubic c y) (C.affine c y) r = y.1*c * C.normalized c y r := by
  unfold reduced normalized data
  rw [map_add,show total C.ht (C.affine c y) = T * (y.1 * c * y.2.1) by
    rw [affine,map_add,total_linear,zero_add,total_scalar]]
  conv_lhs =>
    arg 2
    rw [show C.cubic c y = y.1 • C.generator c y.2 from rfl,smul_mul_assoc,map_smul,smul_eq_mul]
  unfold cubic
  field_simp

@[simp] theorem data_zero (c : ℝ) (z : Param n) (r : ℝ) :
    C.data c (0,z) r = (r,0,C.linear) := by
  simp [data,cubic,affine]

theorem normalized_zero {c : ℝ} (hc : c ≠ 0) (z : Param n) {r : ℝ} (hr : r ∈ C.good) :
    C.normalized c (0,z) r = C.model z r := by
  rw [normalized,data_zero,model,first]
  change T * z.1 + c⁻¹ * total C.ht (C.generator c z * C.base r) = _
  rw [generator,add_mul,map_add,total_odd_base C hr,zero_add,smul_mul_assoc,
    map_smul,smul_eq_mul,inv_mul_cancel_left₀ hc]

theorem lift_density_regular : ContDiff ℝ ω (fun z : Param n => C.liftPoly (density z)) := by
  have he : (fun z : Param n => C.liftPoly (density z)) =
      fun z : Param n => C.profile^n + ∑ i : Fin n, z.2 i • C.profile^i.val := by
    funext z
    simp [density,lower,liftPoly]
  rw [he]
  fun_prop

@[fun_prop] theorem generator_regular (c : ℝ) :
    ContDiff ℝ ω (C.generator c : Param n → Arc T) :=
  contDiff_const.add ((contDiff_const (c := c)).smul C.lift_density_regular)

@[fun_prop] theorem cubic_regular (c : ℝ) :
    ContDiff ℝ ω (C.cubic c : Variation n → Arc T) := by
  unfold cubic
  fun_prop

@[fun_prop] theorem affine_regular (c : ℝ) :
    ContDiff ℝ ω (C.affine c : Variation n → Arc T) := by
  unfold affine
  fun_prop

@[fun_prop] theorem data_regular (c : ℝ) :
    ContDiff ℝ ω (Function.uncurry (C.data c : Variation n → ℝ → Arc.Data T)) := by
  unfold Function.uncurry data
  fun_prop

variable {C} {c r : ℝ}

theorem normalized_regular {y : Variation n} (hp : ExistsOn C.ht (C.data c y r)) :
    ContDiffAt ℝ ω (Function.uncurry (C.normalized c)) (y,r) := by
  have hflow : ContDiffAt ℝ ω (fun v : Variation n × ℝ =>
      flow C.ht (C.data c v.1 v.2)) (y,r) :=
    hp.analytic.contDiffAt.comp (f := Function.uncurry (C.data c)) (y,r)
      (C.data_regular c).contDiffAt
  unfold Function.uncurry normalized
  fun_prop

theorem local_base (c : ℝ) (z : Param n) (hr : r ∈ C.good) :
    ExistsOn C.ht (C.data c (0,z) r) := by
  rw [data_zero]
  exact (base_solution hr).1

theorem persists (c : ℝ) (z : Param n) (hr : r ∈ C.good) :
    ∀ᶠ v : Variation n × ℝ in 𝓝 ((0,z),r), ExistsOn C.ht (C.data c v.1 v.2) :=
  ((C.data_regular (n := n) c).continuous.tendsto ((0,z),r)).eventually
    (local_base c z hr).local_solution.2

end Scale

namespace Grid
variable {T : ℝ} {C : Scale T} {n : ℕ} {ι : Type} [Fintype ι] (G : Grid C n ι)

def system (c : ℝ) (v : Variation n) : G.Target :=
  jet G.x G.w (C.normalized c v)

theorem system_regular (c : ℝ) (z : Param n) :
    ContDiffAt ℝ ω (G.system c) (0,z) :=
  jet_regular G.x G.w (fun i => Scale.normalized_regular (Scale.local_base c z (G.good i)))

theorem system_base {c : ℝ} (hc : c ≠ 0) (z : Param n) :
    G.system c (0,z) = jet G.x G.w (C.model z) :=
  jet_congr _ _ fun i => (C.good_isOpen.eventually_mem (G.good i)).mono fun _ hr =>
    C.normalized_zero hc z hr

theorem system_partial {c : ℝ} (hc : c ≠ 0) (z : Param n) :
    Function.Bijective (fderiv ℝ (fun v => G.system c (0,v)) z) := by
  let L := G.linearJets.toContinuousLinearMap
  have he : (fun v => G.system c (0,v)) =
      fun v => jet G.x G.w (C.model (0 : Param n)) + L v := by
    funext v
    rw [G.system_base hc,G.model_affine]
    rfl
  rw [he, (L.hasFDerivAt.const_add _).fderiv]
  exact G.linearJets_bijective

/-- The analytic adjustment on the actual nonlinear family. -/
theorem adjust {c : ℝ} (hc : c ≠ 0) {z : Param n} (hz : jet G.x G.w (C.model z) = 0) :
    ∃ p : ℝ → Param n, AnalyticAt ℝ p 0 ∧ p 0 = z ∧
      ∀ᶠ ε in 𝓝 0, jet G.x G.w (C.normalized c (ε,p ε)) = 0 := by
  obtain ⟨p,ha,hp,he⟩ := implicitAnalytic (G.system_regular c z) (G.system_partial hc z)
  rw [G.system_base hc,hz] at he
  exact ⟨p,ha,hp,he⟩

end Grid
end AbelChebyshev.Finite
end

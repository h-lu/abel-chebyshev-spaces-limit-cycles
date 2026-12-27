module

public import Abel.Seed.Columns

/-!
# Extraction of Taylor coefficients from a one-sided factor
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Smooth
open Intercept

theorem divided_right {f : ℝ → ℝ} {j : ℕ} (hf : ContDiffAt ℝ ∞ f 0)
    (hv : ∀ i < j, iteratedDeriv i f 0 = 0) :
    ∀ᶠ x in 𝓝[>] 0, f x = x^j * drop j f x := by
  have he := joint_drop_factor (p:=(0:ℝ)) (F:=fun _ : ℝ => f)
    (hf.comp (f:=Prod.snd) ((0:ℝ),0) contDiffAt_snd)
    (Eventually.of_forall fun _ => ⟨hf,hv⟩)
  exact ((continuous_const.prodMk continuous_id).continuousAt.eventually he).filter_mono
    nhdsWithin_le_nhds

theorem right_taylor {f g : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContinuousAt g 0) (he : f =ᶠ[𝓝[>] 0] (fun x => x^n*g x))
    (j : ℕ) (hj : j ≤ n) : taylor j f = (0:ℝ)^(n-j) * g 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hv (i : ℕ) (hi : i < j) : iteratedDeriv i f 0 = 0 := by
      apply (taylor_eq_zero i f).mp
      rw [ih i hi (by omega),zero_pow (by omega),zero_mul]
    have hh : drop j f =ᶠ[𝓝[>] 0] fun x => x^(n-j)*g x := by
      filter_upwards [divided_right hf hv,he,self_mem_nhdsWithin] with x hx he' hp
      change 0 < x at hp
      apply mul_left_cancel₀ (pow_ne_zero j hp.ne')
      rw [← hx,he',← mul_assoc,← pow_add,Nat.add_sub_of_le hj]
    have hk := ((continuousAt_id.pow (n-j)).mul hg).continuousWithinAt (s:=Ioi 0)
    have hd := (drop_smooth hf j).continuousAt.continuousWithinAt (s:=Ioi 0)
    rw [taylor,← drop_zero hf]
    exact tendsto_nhds_unique (hd.tendsto.congr' hh) hk.tendsto

end AbelChebyshev.Smooth

namespace AbelChebyshev.Seed
open Intercept Smooth

theorem column_low (i : Fin 6) {j : ℕ} (hj : j < i.val) : taylor (2*j) (column i) = 0 := by
  rw [right_taylor (column_analytic i).contDiffAt (factor_reg i).continuousAt (column_scaled i)
    _ (by omega),zero_pow (by omega),zero_mul]

theorem column_pos (i : Fin 6) : 0 < taylor (2*i.val) (column i) := by
  rw [right_taylor (column_analytic i).contDiffAt (factor_reg i).continuousAt (column_scaled i)
    _ le_rfl,Nat.sub_self,pow_zero,one_mul]
  exact factor_pos i

def observation (i : ℕ) (w : Point) := taylor (2*i) (difference w)
def rows (w : Point) : Ctrl := fun i => observation i.val w

theorem observation_reg (j : ℕ) : ContDiffAt ℝ ω (observation j) 0 :=
  (iteratedDeriv_parameter chart.reg (2*j)).div_const _

theorem rows_reg : ContDiffAt ℝ ω rows 0 :=
  contDiffAt_pi.mpr fun i => observation_reg i.val

theorem rows_eq : ∀ᶠ w in 𝓝 (0:Point), ∀ i, row i (line w) = observation i w :=
  chart.near.mono fun _ h i => h.jet (2*i)

theorem variation (i : Fin 6) (j : ℕ) :
    fderiv ℝ (observation j) 0 (0,unit i) = taylor (2*j) (column i) := by
  have hp : HasDerivAt (path i) (0,unit i) 0 :=
    HasDerivAt.prodMk (hasDerivAt_const _ _) (by
      simpa using! (hasDerivAt_id' (0:ℝ)).smul_const (unit i))
  have ho : HasFDerivAt (observation j) (fderiv ℝ (observation j) 0) (path i 0) := by
    rw [path_zero]
    exact ((observation_reg j).differentiableAt (by simp)).hasFDerivAt
  have hk := (ho.comp_hasDerivAt 0 hp).deriv
  have ht := (iteratedDeriv_parameter (column_reg i) (2*j)).differentiableAt (by simp)
  rw [← hk]
  exact ((ht.hasDerivAt.div_const _).deriv).trans
    (congrArg (· / ((2*j).factorial:ℝ)) (jet_variation (column_reg i) (2*j)))

theorem rows_variation (i : Fin 6) (j : Fin 5) :
    fderiv ℝ rows 0 (0,unit i) j = taylor (2*j.val) (column i) := by
  have he : fderiv ℝ (observation j.val) 0 = (ContinuousLinearMap.proj j).comp (fderiv ℝ rows 0) :=
    (((ContinuousLinearMap.proj j : Ctrl →L[ℝ] ℝ).hasFDerivAt).comp (0:Point)
      (rows_reg.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [← variation,he]
  rfl

end AbelChebyshev.Seed
end

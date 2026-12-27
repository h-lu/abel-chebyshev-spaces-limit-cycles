module

public import Abel.Short.Tail

/-!
# Two smooth divisions in the tail transport

The short interval changes R by μ times a smooth quotient. The change
in the argument of the finish map carries the additional factor s².
Together these recover exactly the order 2m of the old difference.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Short
open Arc Inward Intercept Global Pulse Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → Coeff} {K : Set ℂ} {m n : ℕ} {x e a : ℝ}

def insertPower (m : ℕ) (v : Input E) := (v,powerAt m v.1)

theorem insertPower_reg (m : ℕ) : ContDiff ℝ ∞ (insertPower (E:=E) m) := by
  unfold insertPower powerAt; fun_prop

omit [NormedSpace ℝ E] in
theorem insertPower_at (hm : 5 ≤ m) (e a x : ℝ) :
    insertPower m (source (E:=E) e a x) = (source e a x,0) := by
  simp [insertPower,source,powerAt,zero_pow (by omega : 2*m-2 ≠ 0)]

theorem insertPower_limit (hm : 5 ≤ m) (e a x : ℝ) :
    Tendsto (insertPower m) (𝓝 (source (E:=E) e a x)) (𝓝 (source e a x,0)) := by
  rw [← insertPower_at hm]
  exact (insertPower_reg m).continuous.tendsto _

namespace Tail

variable (T : Tail G) (V : Outlet m n G e a x)

def shifts (v : Input E) : (E × ℝ) × ℝ :=
  ((v.1.2.1,v.1.1^2*T.R V v 0),v.1.1^2*(T.R V v (powerAt m v.1)-T.R V v 0))

def amp (v : Input E) :=
  -secant (T.F v.1.2.1) (T.shifts V v).1.2 (T.shifts V v).2 *
    step (T.R V v) (powerAt m v.1)

@[simp] theorem shifts_at (b y : ℝ) : T.shifts V (source b a y) = ((0,0),0) := by
  simp [shifts,source]

theorem shifts_reg (hm : 5 ≤ m) : ContDiffAt ℝ ∞ (T.shifts V) (source e a x) := by
  have hh : ContDiffAt ℝ ∞ (fun v => T.R V v 0) (source e a x) :=
    (T.R_reg V).comp (f:=fun v => (v,0)) _ (by fun_prop)
  have hh' : ContDiffAt ℝ ∞ (fun v => T.R V v (powerAt m v.1)) (source e a x) := by
    apply ContDiffAt.comp (g:=Function.uncurry (T.R V)) (f:=insertPower m)
    · rw [insertPower_at hm]; exact T.R_reg V
    exact (insertPower_reg m).contDiffAt
  exact (contDiffAt_fst.snd.fst.prodMk ((contDiffAt_fst.fst.pow _).mul hh)).prodMk
    ((contDiffAt_fst.fst.pow _).mul (hh'.sub hh))

theorem amp_reg (hm : 5 ≤ m) : ContDiffAt ℝ ∞ (T.amp V) (source e a x) := by
  have hs := T.shifts_reg V hm
  have hc := joint_secant T.reg
  rw [← T.shifts_at V e x] at hc
  have ht := joint_step (T.R_reg V)
  rw [← insertPower_at hm] at ht
  exact (hc.comp _ hs).neg.mul (ht.comp _ (insertPower_reg _).contDiffAt)

theorem amp_at (hm : 5 ≤ m) (b y : ℝ) :
    T.amp V (source b a y) = T.strength * deriv (fun μ => V.V (source b a y) μ ^ 2 / 2) 0 := by
  have hp : powerAt m (source (E:=E) b a y).1 = 0 :=
    congrArg Prod.snd (insertPower_at (E:=E) hm b a y)
  have hr : T.R V (source b a y) = fun μ => -(a^2) + V.V (source b a y) μ ^ 2 / 2 :=
    funext fun _ => T.R_zero V b y _
  rw [amp,T.shifts_at,hp,secant_zero,step_zero,hr,deriv_const_add]
  rfl

theorem amp_inner (W : Outlet m n G e 1 x) (hm : 5 ≤ m) (hn : m ≤ n) :
    ∀ᶠ v : ℝ × ℝ in 𝓝 (e,x), 0 < v.2 →
      T.amp W (source v.1 1 v.2) = (T.strength*v.1)*Raise.moment n (v.2^2) := by
  filter_upwards [W.inner hn] with v hv hp
  rw [T.amp_at W hm,hv hp,mul_assoc]

theorem amp_outer (W : Outlet m n G e 0 1) (hm : 5 ≤ m) (hn : m ≤ n) :
    T.amp W (source e 0 1) = 0 := by
  rw [T.amp_at W hm,W.outer hm hn,mul_zero]

theorem amp_eq (hm : 5 ≤ m) :
    ∀ᶠ v : Input E in 𝓝 (source e a x),
      T.F v.1.2.1 (v.1.1^2*T.R V v 0) - T.F v.1.2.1 (v.1.1^2*T.R V v (powerAt m v.1)) =
        v.1.1^(2*m) * T.amp V v := by
  have ht := (T.shifts_reg V hm).continuousAt.tendsto
  rw [shifts_at] at ht
  filter_upwards [ht.eventually (joint_secant_eq T.reg),
    (insertPower_limit hm e a x).eventually (joint_factor (T.R_reg V))] with v hs hr
  have he : (T.shifts V v).1.2 + (T.shifts V v).2 = v.1.1^2*T.R V v (powerAt m v.1) := by
    unfold shifts; dsimp only; ring
  rw [he] at hs
  have hd : (T.shifts V v).2 = v.1.1^(2*m)*step (T.R V v) (powerAt m v.1) := by
    change v.1.1^2 * (T.R V v (powerAt m v.1) - T.R V v 0) = _
    simp only [insertPower] at hr
    rw [hr,← mul_assoc,powerAt,← pow_add,Nat.add_sub_of_le (by omega)]
  rw [hd,show (T.shifts V v).1.1 = v.1.2.1 from rfl] at hs
  rw [amp,hd]
  exact (neg_sub _ _).symm.trans ((congrArg Neg.neg hs).trans (by ring))

end Tail
end AbelChebyshev.Short
end

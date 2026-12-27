module

public import Abel.Intercept.Ends
public import Abel.Smooth.Division

/-!
# A uniform expansion in free even Taylor coefficients

Start with the highest free coefficient, then activate the lower ones
successively. Before activating coefficient i, both germs are divisible by
h^(2i). After dividing, take the smooth difference quotient in that
coefficient. This gives the leading coefficient 1 for every column,
including when the column parameter vanishes.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global
open Inward Intercept Smooth

abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Args (Y : Type) (m : ℕ) := Y × Vec m

variable {m n : ℕ} {Y : Type}

def tail (i : ℕ) (v : Vec m) : Vec m := fun j => if i ≤ j.val then v j else 0
def cut (i : ℕ) (q : Args Y m) : Args Y m := (q.1, tail i q.2)
def vary (i : Fin m) (q : Args Y m) (a : ℝ) : Args Y m :=
  (q.1,fun j => if i = j then a else tail (i.val+1) q.2 j)

@[simp] theorem cut_zero [Zero Y] (i : ℕ) : cut i (0:Args Y m) = 0 := by
  ext <;> simp [cut,tail]

@[simp] theorem cut_first (q : Args Y m) : cut 0 q = q := by
  ext <;> simp [cut,tail]

@[simp] theorem cut_last (q : Args Y m) : cut m q = (q.1,0) := by
  refine Prod.ext rfl (funext fun j => ?_)
  exact ite_eq_right (not_le.mpr j.isLt)

@[simp] theorem vary_zero (i : Fin m) (q : Args Y m) : vary i q 0 = cut (i.val+1) q := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases e : i = j
  · subst j; simp [vary,cut,tail]
  · simp [vary,cut,e]

@[simp] theorem vary_self (i : Fin m) (q : Args Y m) : vary i q (q.2 i) = cut i.val q := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases e : i = j
  · subst j; simp [vary,cut,tail]
  have h : i.val + 1 ≤ j.val ↔ i.val ≤ j.val := by omega
  simp only [vary,cut,tail,e,ite_false,h]

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

@[fun_prop] theorem cut_reg (i : ℕ) : ContDiff ℝ ∞ (cut (m:=m) (Y:=Y) i) := by
  apply contDiff_fst.prodMk
  apply contDiff_pi.mpr
  intro j
  by_cases h : i ≤ j.val <;> simp only [tail,h,ite_true,ite_false] <;> fun_prop

@[fun_prop] theorem vary_reg (i : Fin m) :
    ContDiff ℝ ∞ (Function.uncurry (vary (Y:=Y) i)) := by
  refine (contDiff_fst.fst).prodMk (contDiff_pi.mpr fun j => ?_)
  by_cases e : i = j <;> by_cases h : i.val + 1 ≤ j.val <;>
    simp only [tail,h,e,ite_true,ite_false] <;> fun_prop

structure Expansion (b : Args Y m → Line) where
  top : Y → ℝ → ℝ
  col : Fin m → Args Y m → ℝ → ℝ
  top_reg : ContDiffAt ℝ ∞ (Function.uncurry top) (0,0)
  col_reg : ∀ i, ContDiffAt ℝ ∞ (Function.uncurry (col i)) (0,0)
  lead : top 0 0 = row m (b 0)
  diag : ∀ i, col i 0 0 = 1
  eq : ∀ᶠ z : Args Y m × ℝ in 𝓝 (0,0), 0 < z.2 →
    Inward.D (b z.1) z.2 = z.2^(2*m) * top z.1.1 z.2 +
      ∑ i : Fin m, z.1.2 i * z.2^(2*i.val) * col i z.1 z.2

variable {b : Args Y m → Line} {U : Args Y m → ℝ → ℝ}

structure FreeEnd (b : Args Y m → Line) (U : Args Y m → ℝ → ℝ) (n : ℕ) : Prop where
  trace : Trace (fun q => Inward.D (b q)) U 0
  le : m ≤ n
  prep : ∀ᶠ q in 𝓝 0, Prepared n (b q)
  rows : ∀ᶠ q in 𝓝 0, ∀ i : Fin m, row i.val (b q) = q.2 i

namespace FreeEnd
variable (h : FreeEnd b U n)
include h

theorem divide {i j : ℕ} (hi : i ≤ j) (hj : j ≤ m) :
    ∀ᶠ z : Args Y m × ℝ in 𝓝 (0,0),
      U (cut j z.1) z.2 = z.2^(2*i) * drop (2*i) (U (cut j z.1)) z.2 := by
  have ht : Tendsto (cut (Y:=Y) (m:=m) j) (𝓝 0) (𝓝 0) := by
    simpa using (cut_reg (Y:=Y) (m:=m) j).continuous.tendsto 0
  have hf : ContDiffAt ℝ ∞ (Function.uncurry (fun q => U (cut j q))) (0,0) := by
    have hh : ContDiffAt ℝ ∞ (Function.uncurry U) (cut j 0,0) := by
      rw [cut_zero]; exact h.trace.reg.of_le (by simp)
    exact hh.comp (f:=fun z : Args Y m × ℝ => (cut j z.1,z.2)) (0,0) (by fun_prop)
  apply joint_drop_factor hf
  filter_upwards [ht.eventually h.trace.near,ht.eventually h.prep,ht.eventually h.rows]
    with q he hp hr
  refine ⟨he.1.contDiffAt,hp.vanish_of_extends ((hi.trans hj).trans h.le) ?_ he⟩
  intro k hk
  rw [hr ⟨k,by omega⟩]
  exact ite_eq_right (by dsimp; omega)

omit h in
def slot (U : Args Y m → ℝ → ℝ) (i : Fin m) (z : Args Y m × ℝ) (a : ℝ) :=
  drop (2*i.val) (U (vary i z.1 a)) z.2

omit h in
def column (U : Args Y m → ℝ → ℝ) (i : Fin m) (q : Args Y m) (x : ℝ) :=
  step (slot U i (q,x)) (q.2 i)

theorem slot_reg (i : Fin m) :
    ContDiffAt ℝ ∞ (Function.uncurry (slot U i)) ((0,0),0) := by
  have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun q => drop (2*i.val) (U q)))
      (vary i 0 0,0) := by
    rw [vary_zero,cut_zero]; exact joint_drop (h.trace.reg.of_le (by simp)) _
  exact hh.comp (f:=fun z : (Args Y m × ℝ) × ℝ => (vary i z.1.1 z.2,z.1.2))
    ((0,0),0) ((((vary_reg i).comp (f:=fun z : (Args Y m × ℝ) × ℝ =>
      (z.1.1,z.2)) (by fun_prop)).contDiffAt).prodMk (by fun_prop))

theorem column_reg (i : Fin m) :
    ContDiffAt ℝ ∞ (Function.uncurry (column U i)) (0,0) :=
  (joint_step (h.slot_reg i)).comp (f:=fun z : Args Y m × ℝ => (z,z.1.2 i)) (0,0) (by fun_prop)

theorem column_zero (i : Fin m) : column U i 0 0 = 1 := by
  have ht : Tendsto (vary (Y:=Y) i 0) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (vary (Y:=Y) i 0) := (vary_reg i).continuous.comp
      (f:=fun a => ((0:Args Y m),a)) (by fun_prop)
    simpa using hc.tendsto 0
  have he : slot U i (0,0) =ᶠ[𝓝 0] id := by
    filter_upwards [ht.eventually h.trace.near,ht.eventually h.rows] with a ha hr
    change drop (2*i.val) (U (vary i 0 a)) 0 = a
    rw [drop_zero ha.1.contDiffAt]
    change taylor (2*i.val) _ = _
    rw [← ha.jet,← row,hr i]
    simp [vary]
  change step (slot U i (0,0)) 0 = _
  rw [step_zero,he.deriv_eq,deriv_id]

theorem increment (i : Fin m) :
    ∀ᶠ z : Args Y m × ℝ in 𝓝 (0,0),
      U (cut i.val z.1) z.2 - U (cut (i.val+1) z.1) z.2 =
        z.1.2 i * z.2^(2*i.val) * column U i z.1 z.2 := by
  have ht : Tendsto (fun z : Args Y m × ℝ => (z,z.1.2 i)) (𝓝 (0,0)) (𝓝 ((0,0),0)) :=
    (show Continuous (fun z : Args Y m × ℝ => (z,z.1.2 i)) by fun_prop).tendsto _
  filter_upwards [ht.eventually (joint_factor (h.slot_reg i)),h.divide le_rfl i.isLt.le,
    h.divide (Nat.le_succ _) i.isLt] with z he h₁ h₂
  simp only [slot,vary_self,vary_zero] at he
  rw [h₁,h₂,← mul_sub,he,column]
  ring

omit h in
def expand (h : FreeEnd b U n) : Expansion b where
  top y := drop (2*m) (U (y,0))
  col := column U
  top_reg := (joint_drop (h.trace.reg.of_le (by simp)) (2*m)).comp
    (f:=fun z : Y × ℝ => ((z.1,(0:Vec m)),z.2)) (0,0) (by fun_prop)
  col_reg := h.column_reg
  lead := by
    change drop (2*m) (U 0) 0 = _
    rw [drop_zero h.trace.at.1.contDiffAt]
    exact (h.trace.at.jet _).symm
  diag := h.column_zero
  eq := by
    have he := eventually_all.mpr h.increment
    filter_upwards [h.trace.eq,h.divide le_rfl le_rfl,he] with z ht hd hu hx
    let f := fun k => U (cut k z.1) z.2
    have hs := (Fin.sum_univ_eq_sum_range (fun i => f i - f (i+1)) m).trans
      (Finset.sum_range_sub' f m)
    simp only [f] at hs
    simp_rw [hu] at hs
    rw [cut_last] at hd
    rw [cut_first,cut_last,hd] at hs
    rw [ht hx,hs,add_sub_cancel]
end FreeEnd
end AbelChebyshev.Global
end

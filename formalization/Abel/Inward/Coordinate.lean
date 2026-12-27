module

public import Abel.Inward.Normalized
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The signed finite and reciprocal coordinates
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Inward
open Arc

def Inside (r : Coord) := r.val ∈ Ioo (-1:ℝ) 1
def amp (r : Coord) := r.val / Real.sqrt (1-r.val^2)

theorem inside_iff {r : Coord} : Inside r ↔ r.val ^ 2 < 1 := by
  rw [Inside,mem_Ioo]
  constructor
  · rintro ⟨h,h'⟩
    nlinarith
  · intro h; constructor <;> nlinarith

theorem compact_bound (x : ℝ) : (x/Real.sqrt (1+x^2))^2 < 1 := by
  rw [div_pow, Real.sq_sqrt (by positivity),div_lt_one (by positivity)]
  linarith

def coord (x : ℝ) : Coord :=
  ⟨x/Real.sqrt (1+x^2),by
    have h := compact_bound x
    constructor <;> nlinarith⟩

theorem inside_coord (x : ℝ) : Inside (coord x) := inside_iff.mpr (compact_bound _)
@[simp] theorem coord_zero : coord 0 = zero := by ext; simp [coord,zero]
@[simp] theorem amp_zero : amp zero = 0 := by simp [amp,zero]
theorem inside_zero : Inside zero := by rw [← coord_zero]; apply inside_coord

@[fun_prop] theorem coord_cont : Continuous coord := by
  unfold coord
  fun_prop (disch:=intro; positivity)

theorem amp_cont {r : Coord} (h : Inside r) : ContinuousAt amp r := by
  have hp := sub_pos.mpr (inside_iff.mp h)
  unfold amp
  fun_prop (disch:=positivity)

@[simp] theorem amp_coord (x : ℝ) : amp (coord x) = x := by
  have h : 0 < 1+x^2 := by positivity
  have he : 1-(coord x).val^2 = 1/(1+x^2) := by
    simp only [coord,div_pow,Real.sq_sqrt h.le]
    field_simp
    ring
  rw [amp,he,Real.sqrt_div zero_le_one,Real.sqrt_one]
  dsimp [coord]
  field_simp

theorem coord_amp {r : Coord} (hr : Inside r) : coord (amp r) = r := by
  have h := sub_pos.mpr (inside_iff.mp hr)
  have he : 1+amp r^2 = 1/(1-r.val^2) := by
    rw [amp,div_pow,Real.sq_sqrt h.le]
    field_simp
    ring
  apply Subtype.ext
  change amp r / _ = _
  rw [he,Real.sqrt_div zero_le_one,Real.sqrt_one,amp]
  field_simp

theorem coord_inj : Function.Injective coord := Function.LeftInverse.injective amp_coord

def rim (h : ℝ) : Coord := ⟨1/Real.sqrt (1+h^2),by
  have hp : 1 ≤ Real.sqrt (1+h^2) := Real.one_le_sqrt.mpr (by nlinarith)
  have hh := (one_div_le_one_div_of_le one_pos hp)
  exact ⟨by linarith [show 0 < 1/Real.sqrt (1+h^2) by positivity],by simpa using hh⟩⟩

@[simp] theorem rim_zero : rim 0 = high := by ext; simp [rim,high]
@[fun_prop] theorem rim_cont : Continuous rim := by
  unfold rim
  fun_prop (disch:=intro; positivity)

theorem rim_eq {h : ℝ} (hh : 0 < h) : rim h = coord (1/h) := by
  apply Subtype.ext
  dsimp [rim,coord]
  rw [show 1+(1/h)^2 = (1+h^2)/h^2 by field_simp; ring,
    Real.sqrt_div (by positivity),Real.sqrt_sq hh.le]
  field_simp

theorem rim_weight (h : ℝ) (t : Time) :
    w (rim h,t) = Real.sqrt (h^2 + s t) / Real.sqrt (1+h^2) := by
  have ht : 0 ≤ s t := by unfold s; nlinarith [t.property.1,t.property.2]
  rw [← Real.sqrt_div (by positivity)]
  dsimp [w,rim]
  congr 1
  rw [div_pow,Real.sq_sqrt (by positivity)]
  unfold s
  field_simp
  ring

end AbelChebyshev.Inward
end

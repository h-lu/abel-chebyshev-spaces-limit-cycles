module

public import Abel.Infinite.Kernel
public import Abel.Smooth.Integral
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# One fixed smooth test function for every high escape order

The sign calculation for the kernel implies a nonzero derivative after
integration against any nonzero nonnegative bump on this interval.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite

def testBump : ContDiffBump (3/2:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
def test : C(ℝ,ℝ) := ⟨testBump,testBump.continuous⟩

theorem test_smooth : ContDiff ℝ ∞ test := testBump.contDiff
theorem test_nonneg (t : ℝ) : 0 ≤ test t := testBump.nonneg
theorem test_le (t : ℝ) : test t ≤ 1 := testBump.le_one
theorem test_one : test (3/2) = 1 :=
  testBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [testBump]))
theorem test_zero {t : ℝ} (h : t ≤ 1 ∨ 2 ≤ t) : test t = 0 := by
  apply testBump.zero_of_le_dist
  rw [Real.dist_eq]
  change 1/4 ≤ _
  rcases h with h|h
  · exact (show 1/4 ≤ -(t-3/2) by linarith).trans (neg_le_abs _)
  · exact (show 1/4 ≤ t-3/2 by linarith).trans (le_abs_self _)

theorem good_test {c : ℝ} (hc : |c| < a/2) : Good (c • test) := by
  refine ⟨a/2,half_pos a_pos,fun t ht => ?_⟩
  rw [ContinuousMap.smul_apply,smul_eq_mul]
  rcases le_total t 1 with h|h
  · rw [test_zero (.inl h)]
    nlinarith [a_pos]
  · have hh := mul_le_mul_of_nonneg_right (abs_lt.mp hc).1.le (test_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_left (test_le t) a_pos.le,
      mul_le_mul_of_nonneg_left h a_pos.le]

variable (i : Bool)
def response (z : ℝ) := ∫ t in (1:ℝ)..2, test t * row i t z

theorem response_jet (n : ℕ) :
    iteratedDeriv n (response i) 0 =
      ∫ t in (1:ℝ)..2, test t * iteratedDeriv n (row i t) 0 := by
  have hc (t) (ht : t ∈ uIcc (1:ℝ) 2) :
      ContDiffAt ℝ ∞ (Function.uncurry (fun t z => test t * row i t z)) (t,0) := by
    rw [uIcc_of_le one_le_two] at ht
    exact (test_smooth.contDiffAt.comp (f:=Prod.fst) (t,(0:ℝ)) contDiffAt_fst).mul
      ((row_regular i (zero_lt_one.trans_le ht.1)).of_le (by simp))
  unfold response
  rw [Smooth.integral_jet (F:=fun t z => test t * row i t z) hc]
  simp only [iteratedDeriv_const_mul_field]

theorem response_ne (n : ℕ) : iteratedDeriv (n+1) (response i) 0 ≠ 0 := by
  let c := (-1:ℝ)^n * (q i-1)
  have h : 0 < c * iteratedDeriv (n+1) (response i) 0 := by
    rw [response_jet,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_pos (by norm_num)
    · intro t ht
      have ht' := zero_lt_one.trans_le ht.1
      have hr : ContinuousAt (fun t => iteratedDeriv (n+1) (row i t) 0) t :=
        (iteratedDeriv_parameter (row_regular i ht') (n+1)).continuousAt
      exact (continuousAt_const.mul (test.continuous.continuousAt.mul hr)).continuousWithinAt
    · intro t ht
      rw [mul_left_comm]
      exact mul_nonneg (test_nonneg _) (row_alternates i (zero_lt_one.trans ht.1) n).le
    · refine ⟨3/2,by constructor <;> norm_num,?_⟩
      rw [test_one,one_mul]
      exact row_alternates i (by norm_num) n
  exact right_ne_zero_of_mul h.ne'

end AbelChebyshev.Infinite
end

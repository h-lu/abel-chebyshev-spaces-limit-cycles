module

public import Abel.Seed.Leading

/-!
# Inverting the five lower rows
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Arc Inward Intercept Smooth

def embed : Ctrl →L[ℝ] Point := (0 : Ctrl →L[ℝ] ℝ).prod push
def matrix : Ctrl →L[ℝ] Ctrl := (fderiv ℝ rows 0).comp embed

theorem matrix_apply (v : Ctrl) (j : Fin 5) :
    matrix v j = ∑ i : Fin 5, v i * taylor (2*j.val) (column i.castSucc) := by
  have he : embed v = ∑ i : Fin 5, v i • ((0,unit i.castSucc):Point) := by
    change (ContinuousLinearMap.inr ℝ ℝ Weight) (push v) = _
    rw [push_eq,map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [matrix,ContinuousLinearMap.comp_apply,he,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,rows_variation]

theorem matrix_inj : Function.Injective matrix := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have he (j : Fin 5) : v j = 0 := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hh := congrFun hv j
      rw [matrix_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),Pi.zero_apply] at hh
      · exact (mul_eq_zero.mp hh).resolve_right (column_pos j.castSucc).ne'
      intro i _ hn
      rcases hn.lt_or_gt with h|h
      · rw [ih i h,zero_mul]
      · rw [column_low i.castSucc (show j.val < i.val from h),mul_zero]
  exact funext he

theorem matrix_bij : Function.Bijective matrix :=
  ⟨matrix_inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=matrix.toLinearMap) rfl).mp matrix_inj⟩

theorem free_column : fderiv ℝ rows 0 (0,last) = 0 := by
  ext j
  rw [last,rows_variation,column_low _ (show j.val < 5 from j.isLt)]
  rfl

theorem odd_zero (l : ℝ) (h : ℝ) : Inward.D (line (l,0)) h = 0 := by
  simp [Inward.D,Inward.difference,left_eq,right_eq]

theorem odd_rows : ∀ᶠ l : ℝ in 𝓝 0, rows (l,0) = 0 := by
  have ht : Tendsto (fun l : ℝ => (l,(0:Weight))) (𝓝 0) (𝓝 0) :=
    (show Continuous (fun l : ℝ => (l,(0:Weight))) by fun_prop).tendsto _
  filter_upwards [ht.eventually rows_eq] with l hl
  have h : Extends (Inward.D (line (l,0))) 0 :=
    ⟨analyticAt_const,Eventually.of_forall (odd_zero l)⟩
  ext i
  change observation i.val (l,0) = 0
  rw [← hl,row,h.jet,taylor,iteratedDeriv_const_zero,zero_div]

abbrev Param := (ℝ × ℝ) × Ctrl
def initial (z : Param) (v : Ctrl) : Point := (z.1.1,z.1.2 • last + push v)
def residual (w : Param × Ctrl) := rows (initial w.1 w.2) - w.1.2

@[simp] theorem initial_zero (v : Ctrl) : initial 0 v = embed v := by
  simp [initial,embed]

theorem residual_zero : residual (0,0) = 0 := by
  rw [residual,initial_zero,map_zero]
  exact sub_eq_zero.mpr odd_rows.self_of_nhds

theorem residual_reg : ContDiffAt ℝ ω residual (0,0) := by
  have h : ContDiffAt ℝ ω rows (initial 0 0) := by rw [initial_zero,map_zero]; exact rows_reg
  exact (h.comp (f:=fun w : Param × Ctrl => initial w.1 w.2) (0,0)
    (by unfold initial; fun_prop)).sub (by fun_prop)

theorem residual_rank : Function.Bijective (fderiv ℝ (fun y => residual (0,y)) 0) := by
  have he : (fun y => residual (0,y)) = rows ∘ embed := by ext; simp [residual]
  have h : DifferentiableAt ℝ rows (embed 0) := by rw [map_zero]; exact rows_reg.differentiableAt (by simp)
  rw [he,(h.hasFDerivAt.comp 0 embed.hasFDerivAt).fderiv,map_zero]
  exact matrix_bij

structure SectionData where
  c : Param → Ctrl
  reg : AnalyticAt ℝ c 0
  zero : c 0 = 0
  holds : ∀ᶠ z : Param in 𝓝 0, rows (initial z (c z)) = z.2
  off : ∀ᶠ l : ℝ in 𝓝 0, c ((l,0),0) = 0

def solution : SectionData := by
  let S := solve_unique residual_reg residual_rank
  refine ⟨S.choose,S.choose_spec.1,S.choose_spec.2.1,?_,?_⟩
  · filter_upwards [S.choose_spec.2.2.1] with z hz
    exact sub_eq_zero.mp (hz.trans residual_zero)
  · have ht : Tendsto (fun l : ℝ => (((l,(0:ℝ)),(0:Ctrl)),(0:Ctrl)))
        (𝓝 0) (𝓝 (0,0)) :=
      (show Continuous (fun l : ℝ => (((l,(0:ℝ)),(0:Ctrl)),(0:Ctrl))) by fun_prop).tendsto _
    filter_upwards [ht.eventually S.choose_spec.2.2.2,odd_rows] with l hl hr
    exact hl (by rw [residual_zero]; simp [residual,initial,hr])

end AbelChebyshev.Seed
end

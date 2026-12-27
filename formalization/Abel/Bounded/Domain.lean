module

public import Abel.Bounded.Glue

/-!
# The two open ends and the orientation of the coordinates
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Bounded.Pair
open Smooth AbelChebyshev.Infinite

variable (P : Pair) {T z w : ℝ}

theorem initial_zero : P.initial 0 = 0 := by simp [initial,P.left.good.final_zero]
theorem initial_mono : StrictMono P.initial :=
  fun _ _ h => P.left.good.final_mono (div_lt_div_of_pos_right h P.pos)

theorem initial_reg (x : ℝ) : AnalyticAt ℝ P.initial x :=
  (P.left.good.final_analytic _).comp (f:=fun u => u/P.S)
    (analyticAt_id.div analyticAt_const P.pos.ne')

theorem initial_positive (x : ℝ) : 0 < deriv P.initial x := by
  have h := ((P.left.good.final_analytic (x/P.S)).differentiableAt.hasDerivAt.comp x
    ((hasDerivAt_id' x).div_const P.S)).deriv
  exact (mul_pos (P.left.good.final_pos _) (div_pos one_pos P.pos)).trans_eq h.symm

def edge (i : Bool) := escape i P.d P.f 0
def node (i : Bool) (z : ℝ) := P.initial (central i z)

theorem node_limit (i : Bool) : Tendsto (P.node i) (𝓝[>] 0) (𝓝 (P.edge i)) := by
  have ha := aim P.left P.pos
  have ht := (ha.ends i).continuousAt.tendsto.div_const P.S
  have h₀ : ends P.S P.d P.f i 0 / P.S = P.edge i := by
    rw [ends,mul_zero,mul_div_cancel_left₀ _ P.pos.ne']; rfl
  rw [h₀] at ht
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [ha.agree i] with z he
  rw [← he,target,mul_div_cancel_left₀ _ P.pos.ne']; rfl

theorem incoming_tends (i : Bool) :
    Tendsto (fun z => (z^(exponent i)⁻¹)⁻¹) (𝓝[>] (0:ℝ)) atTop := by
  have hp := inv_pos.mpr (exponent_pos i)
  have h : Tendsto (fun z : ℝ => z^(exponent i)⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono
      fun z hz => Real.rpow_pos_of_pos hz _⟩
    simpa only [id_eq,Real.zero_rpow hp.ne'] using (tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Ioi (0:ℝ)) (continuous_id.tendsto (0:ℝ))).rpow_const (.inr hp.le)
  exact h.inv_tendsto_nhdsGT_zero

theorem between (x : ℝ) : P.initial x ∈ Ioo (P.edge false) (P.edge true) := by
  have hl : Tendsto (central false) (𝓝[>] 0) atBot := by
    unfold central; simp only [div_eq_mul_inv]
    exact (incoming_tends false).const_mul_atTop_of_neg (by simp [sign])
  have hr : Tendsto (central true) (𝓝[>] 0) atTop := by
    unfold central; simp only [div_eq_mul_inv]
    exact (incoming_tends true).const_mul_atTop (by simp [sign])
  refine ⟨lt_of_le_of_lt ?_ (P.initial_mono (sub_one_lt x)),
    lt_of_lt_of_le (P.initial_mono (lt_add_one x)) ?_⟩
  · exact le_of_tendsto (P.node_limit false)
      ((hl.eventually (eventually_le_atBot (x-1))).mono fun _ h => P.initial_mono.monotone h)
  · exact ge_of_tendsto (P.node_limit true)
      ((hr.eventually (eventually_ge_atTop (x+1))).mono fun _ h => P.initial_mono.monotone h)

theorem edges : P.edge false < 0 ∧ 0 < P.edge true := by
  simpa only [initial_zero,mem_Ioo] using P.between 0

theorem domain_eq (ht : 0 < T) :
    domain T (P.cubic T) (P.affine T) = Ioo (P.edge false) (P.edge true) := by
  rw [P.domain_range ht]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact P.between x
  intro r hr
  obtain ⟨x,hx⟩ := ((P.node_limit false).eventually (gt_mem_nhds hr.1)).exists
  obtain ⟨y,hy⟩ := ((P.node_limit true).eventually (lt_mem_nhds hr.2)).exists
  exact intermediate_value_univ (central false x) (central true y)
    (continuous_iff_continuousAt.mpr fun u => (P.initial_reg u).continuousAt)
    ⟨le_of_lt hx,le_of_lt hy⟩

theorem node_sign (i : Bool) (hz : 0 < z) : 0 < sign i * P.node i z := by
  have hh := Real.rpow_pos_of_pos hz (exponent i)⁻¹
  cases i
  · have hn : central false z < 0 := div_neg_of_neg_of_pos (by simp [sign]) hh
    simpa [sign,initial_zero,node] using P.initial_mono hn
  · have hp : 0 < central true z := div_pos (by simp [sign]) hh
    simpa [sign,initial_zero,node] using P.initial_mono hp

theorem node_decreases (i : Bool) (hz : 0 < z) (hzw : z < w) :
    sign i * P.node i w < sign i * P.node i z := by
  have h := one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hz (exponent i)⁻¹)
    (Real.rpow_lt_rpow hz.le hzw (inv_pos.mpr (exponent_pos i)))
  cases i
  · simp only [sign,Bool.false_eq_true,ite_false,neg_one_mul,neg_lt_neg_iff,node]
    apply P.initial_mono
    simpa [central,sign,div_eq_mul_inv] using h
  · simp only [sign,ite_true,one_mul,node]
    exact P.initial_mono h

theorem node_reg (i : Bool) (hz : 0 < z) : AnalyticAt ℝ (P.node i) z :=
  (P.initial_reg _).comp (central_analytic i hz)

theorem node_deriv (i : Bool) (hz : 0 < z) :
    ∃ c, 0 < c ∧ deriv (P.node i) z = -sign i * c := by
  let q := (exponent i)⁻¹
  have hq : 0 < q := inv_pos.mpr (exponent_pos i)
  have he := ((P.initial_reg (central i z)).differentiableAt.hasDerivAt.comp z
    ((hasDerivAt_const z (sign i)).div
      (Real.hasDerivAt_rpow_const (x:=z) (p:=q) (.inl hz.ne'))
      (Real.rpow_pos_of_pos hz _).ne')).deriv
  refine ⟨deriv P.initial (central i z) * (q * z^(q-1)) / (z^q)^2,
    div_pos (mul_pos (P.initial_positive _) (mul_pos hq (Real.rpow_pos_of_pos hz _)))
      (pow_pos (Real.rpow_pos_of_pos hz _) _),he.trans ?_⟩
  ring

end AbelChebyshev.Bounded.Pair
end

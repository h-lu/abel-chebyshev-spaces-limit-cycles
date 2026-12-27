module

public import Abel.Global.Stage
public import Abel.Seed.Geometry

/-!
# The initial analytic stage

The Euler recursion is polynomial in real time. Extending those same
polynomials to complex time supplies an entire starting family.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Global Intercept Inward

section
open Polynomial

def adjPoly (k : ℕ) (q : Polynomial ℝ) : Polynomial ℝ :=
  ((C (2*(k:ℝ)+1)*X - C (19-2*(k:ℝ))*(1-X))*q - C (2:ℝ)*X*(1-X)*derivative q) * C (a k)⁻¹

def densityPoly (k : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | j+1 => adjPoly k (densityPoly (k+1) j)

theorem densityPoly_eval (k j : ℕ) (x : ℝ) : (densityPoly k j).eval x = poly k j x := by
  induction j generalizing k x with
  | zero => simp [densityPoly,poly]
  | succ j ih =>
    rw [poly,adj,← funext (ih (k+1)),Polynomial.deriv]
    simp [densityPoly,adjPoly,div_eq_mul_inv]

def extPoly (j : ℕ) :=
  (((1:Polynomial ℝ)-X^2)^8 * (densityPoly 0 j).comp ((1:Polynomial ℝ)-X^2)).map (algebraMap ℝ ℂ)

theorem extPoly_real (j : ℕ) (x : ℝ) : (extPoly j).eval (x:ℂ) = ↑(p j x) := by
  rw [extPoly,eval_map,show (x:ℂ) = algebraMap ℝ ℂ x from rfl,eval₂_at_apply]
  simp only [eval_mul,eval_pow,eval_sub,eval_one,eval_X,eval_comp,densityPoly_eval]
  rfl

end

def full (w : Point) : Coeff :=
  (profile w,fun z => ↑w.1 * (z/5+z^3) + ∑ i : Fin 6, ↑(w.2 i) * (extPoly i.val).eval z)

@[simp] theorem full_real (w : Point) (x : ℝ) : (full w).2 x = ↑((full w).1 x) := by
  simp [full,extPoly_real,profile,odd,evenTerm]

theorem full_plot (K : Set ℂ) (w : Point) : Plot K full w := by
  refine ⟨univ,⟨isOpen_univ,subset_univ _,fun _ => trivial⟩,Eventually.of_forall fun v =>
    ⟨line_reg.contDiffAt,fun x => profile_reg.contDiffAt,?_,?_,full_real v⟩⟩
  · intro z _
    have hd (j : ℕ) := (extPoly j).differentiable z
    simp only [full]
    fun_prop
  intro z _
  have hc (j : ℕ) := (extPoly j).differentiable.continuous
  simp only [full]
  fun_prop

theorem full_lower (w : Point) : lower (full w) = lhs w := by
  ext t
  simp only [lower,full,profile,ContinuousMap.coe_mk,lhs]
  rw [show t-1 = -(1-t) by ring,reflection]
  unfold odd
  ring

theorem full_same (w : Point) : Same 8 (lower (full w)) (upper (full w)) := by
  rw [full_lower]
  exact same w

theorem Initial.window {β : Line} (h : Initial β) (ht : Tiny β) : Window ∅ β 0 := by
  refine ⟨ht,fun r hr => h.strict _ (hr.trans_lt zero_lt_one),by simp [Exact],?_⟩
  intro t hh _ hz
  rw [h.prep.small.D_eq hh,h.no_other] at hz
  exact (one_div_ne_zero hh.ne' hz).elim

def parameters (z : Param) (q : Args (Vec 0) 5) : Param := (z.1,q.2)

theorem first_stage (K : Set ℂ) : ∃ P : Stage K ∅ 5, Shape P.base.1 := by
  obtain ⟨z,hz,hi,hg,ha,ht,hf⟩ := select_seed
  have he : parameters z 0 = z := by simp [parameters,← hz]
  have hr : ContDiffAt ℝ ω (parameters z) 0 := by unfold parameters; fun_prop
  have hu : ContDiffAt ℝ ω (setting ∘ parameters z) 0 :=
    (show AnalyticAt ℝ setting (parameters z 0) by rw [he]; exact ha).contDiffAt.comp _ hr
  let A := full ∘ setting ∘ parameters z
  have h₀ : A 0 = full (setting z) := by simp only [A,Function.comp_apply,he]
  have h₁ : arc (A 0) = line (setting z) := by rw [h₀]; rfl
  have hc : Chart K ∅ 8 (fun _ => (0:Vec 0)) A := by
    refine ⟨by decide,observe_nil,
      ⟨(full_plot K _).comp hu,by rw [h₁]; exact ht,Eventually.of_forall fun _ => full_same _⟩,
      ?_,by rw [h₁]; exact hi.window ht,by rw [h₁]; exact hi.pos.ne'⟩
    have h₂ := hr.continuousAt.tendsto
    rw [he] at h₂
    filter_upwards [h₂.eventually hf] with q hq
    exact Prod.ext (Subsingleton.elim _ _) (funext hq)
  refine ⟨⟨Vec 0,_,8,A,hc⟩,?_⟩
  change Shape (A 0).1
  rw [h₀]
  exact hg

end AbelChebyshev.Seed
end

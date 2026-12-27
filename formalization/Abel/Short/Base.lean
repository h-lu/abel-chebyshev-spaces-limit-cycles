module

public import Abel.Raise.Moment

/-!
# The short interval and the unperturbed flow

With unit short time, reciprocal amplitude x and ratio a, the
unperturbed cubic coefficient is the constant −a². The ordinary
endpoint is regular for every x>0, including the case a=0.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Short
open Arc Intercept Inward

variable {A B : Arc 1} {X : ℝ → ℝ} {r x a : ℝ}

theorem ext_eq (β : Arc 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : extArc β t = β ⟨t,ht⟩ :=
  extend_at one_pos β ht

theorem of_segment (h : Segment (extArc A) (extArc B) (Icc 0 1) X) (h₀ : X 0 = r) :
    IVP one_pos A B r (ofOn h.cont) := by
  have hv := of_solves one_pos (extArc A).continuous.continuousOn
    (extArc B).continuous.continuousOn (z:=X) (r:=r) ⟨h₀,h.cont,h⟩
  have he (C : Arc 1) : ofOn (extArc C).continuous.continuousOn = C := by
    ext t; exact ext_eq _ t.property
  rwa [he,he] at hv

theorem endpoint_of_segment (h : Segment (extArc A) (extArc B) (Icc 0 1) X) (h₀ : X 0 = r) :
    ExistsOn one_pos (r,A,B) ∧ endpoint A B r = X 1 :=
  ⟨⟨_,of_segment h h₀⟩,by rw [endpoint,(of_segment h h₀).flow_eq]; rfl⟩

def plain (a : ℝ) : Arc 1 := scalar 1 (-(a^2))
def reference (a x t : ℝ) := 1/Real.sqrt (x^2+2*a^2*t)
def outgoing (A B : Arc 1) (x : ℝ) := 1/endpoint A (-B) (1/x)

theorem reference_init (a : ℝ) (hx : 0 < x) : reference a x 0 = 1/x := by
  rw [reference,mul_zero,add_zero,Real.sqrt_sq hx.le]

theorem reference_sol (a : ℝ) (hx : 0 < x) :
    Segment (extArc (plain a)) (extArc 0) (Icc 0 1) (reference a x) := by
  intro t ht
  have ht' := ht.1
  have hp : 0 < x^2+2*a^2*t := by positivity
  have h := (((hasDerivAt_id' t).const_mul (2*a^2)).const_add (x^2)).sqrt hp.ne'
  rw [ext_eq _ ht,ext_eq _ ht,plain,scalar_apply,ContinuousMap.zero_apply]
  convert! ((hasDerivAt_const t (1:ℝ)).div h (Real.sqrt_pos.mpr hp).ne').hasDerivWithinAt using 1
  unfold reference
  field_simp
  ring

theorem plain_exists (a : ℝ) (hx : 0 < x) : ExistsOn one_pos (1/x,plain a,0) :=
  ⟨_,of_segment (reference_sol a hx) (reference_init a hx)⟩

theorem plain_val (a : ℝ) (hx : 0 < x) (t : Time) :
    flow one_pos (1/x,plain a,0) t = reference a x t.val := by
  rw [(of_segment (reference_sol a hx) (reference_init a hx)).flow_eq]
  rfl

theorem endpoint_positive (hx : 0 < x) (h : ExistsOn one_pos (1/x,A,B)) :
    0 < endpoint A B (1/x) :=
  (ivp_zero _ _ _).strictMono h.flow_ivp (one_div_pos.mpr hx) _

theorem outgoing_reg (a : ℝ) (hx : 0 < x) :
    ContDiffAt ℝ ω (fun p : Data 1 => outgoing p.2.1 p.2.2 p.1) (x,plain a,0) := by
  have he : ExistsOn one_pos (1/x,plain a,-(0:Arc 1)) := by
    rw [neg_zero]; exact plain_exists _ hx
  have hc := (endpoint_regular he).comp
    (f:=fun p : Data 1 => (1/p.1,p.2.1,-p.2.2)) (x,plain a,0) (by fun_prop (disch:=exact hx.ne'))
  exact contDiffAt_const.div hc (endpoint_positive hx he).ne'

end AbelChebyshev.Short
end

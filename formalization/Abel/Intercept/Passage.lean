module

public import Abel.Intercept.Section

/-!
# Passage to a fixed positive time and ordinary continuation
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Intercept
open Arc Inward

def coeff (a : ℝ) := scalar 1 a * arg - 1
@[simp] theorem coeff_apply (a : ℝ) (t : Time) : coeff a t = a*t.val-1 := by simp [coeff]
@[simp] theorem coeff_one : coeff 1 = cubic := by ext t; simp [cubic]

def extArc (x : Arc 1) : C(ℝ,ℝ) := ⟨extend one_pos x,continuous_extend _ _⟩

def move (d : ℝ) (s : Time) : Time := projIcc 0 1 zero_le_one (d+(1-d)*s.val)
def slab (d : ℝ) : Arc 1 →L[ℝ] Arc 1 :=
  (1-d) • ContinuousMap.compCLM ℝ ℝ ⟨move d,by unfold move; fun_prop⟩

theorem slab_eq (d : ℝ) (x : Arc 1) : slab d x = block d 1 (extArc x) := rfl

def run (a : ℝ) (β : Arc 1) := endpoint (coeff a) (-β)

def Fits (g : ℝ → ℝ) (β : Arc 1) := ∀ s : Time, g s.val = β s

def Journey (a : ℝ) (β : Arc 1) (t h x : ℝ) :=
  ∃ X, Segment (extArc (coeff a)) (extArc (-β)) (Icc t 1) X ∧
    X t = 1/h ∧ X 1 = x ∧ ∀ s ∈ Icc t 1, 0 < X s

variable {α h : ℝ} {β : Arc 1}

theorem journey (hh : 0 < h) (hx : ExistsOn one_pos (1/h,coeff α,-β)) :
    Journey α β 0 h (run α β (1/h)) := by
  let X := flow one_pos (1/h,coeff α,-β)
  have he := hx.flow_ivp
  refine ⟨extend one_pos X,fun s hs => ?_,(extend_start _ _).trans he.1,extend_stop _ _,fun s hs => ?_⟩
  · simp only [extArc,ContinuousMap.coe_mk]
    rw [extend_at _ (coeff α) hs,extend_at _ (-β) hs]
    exact he.derivative hs
  · rw [extend_at _ _ hs]
    exact (ivp_zero _ _ _).strictMono he (one_div_pos.mpr hh) _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E → ℝ} {g : E → ℝ → ℝ} {p : E}
  {C : Frame a g p}

namespace Section
variable (S : Section C)

def input (q : E) (z : ℝ) := 1/S.Y q z

def data (q : E) (β : Arc 1) (z : ℝ) : Data 1 :=
  (S.input q z,slab S.d (coeff (a q)),slab S.d (-β))

def out (q : E) (β : Arc 1) := endpoint (slab S.d (coeff (a q))) (slab S.d (-β))

def finish (q : E) (β : Arc 1) (z : ℝ) := S.out q β (S.input q z)

def Ready (β : Arc 1) := ExistsOn one_pos (S.data p β 0)

theorem cross :
    ∀ᶠ v : Pack E in 𝓝 (base p), 0 ≤ v.2.1 → 0 < v.2.2 →
      ∀ β : Arc 1, Fits (g v.1) β →
      ∀ X, Segment (extArc (coeff (a v.1))) (extArc (-β)) (Icc v.2.1 1) X →
      X v.2.1 = 1/v.2.2 → (∀ s ∈ Icc v.2.1 1, 0 < X s) →
      v.2.1 < S.d ∧ X S.d = S.input v.1 (C.Z v.1 v.2) := by
  filter_upwards [S.transport] with v hv ht hh β hb X hX he hp
  obtain ⟨hd,hy⟩ := hv ht hh
  have hsub : Icc v.2.1 S.d ⊆ Icc v.2.1 1 := Icc_subset_Icc_right S.time.2.le
  have hs (s) (h : s ∈ Icc v.2.1 S.d) : s ∈ Icc (0:ℝ) 1 := ⟨ht.trans h.1,(hsub h).2⟩
  have hrec : Reciprocal (a v.1) (g v.1) v.2.1 S.d (fun t => 1/X t) := by
    apply reciprocal_of_segment (hX.restrict hsub) (fun t h => hp t (hsub h))
    · intro t h; simp only [extArc,ContinuousMap.coe_mk,extend_at _ _ (hs t h),coeff_apply]
    · intro t h
      simp only [extArc,ContinuousMap.coe_mk,extend_at _ _ (hs t h),ContinuousMap.neg_apply]
      exact congrArg Neg.neg (hb ⟨t,hs t h⟩).symm
  have h₁ := hy _ hrec (by rw [he,one_div_one_div])
  exact ⟨hd,by rw [input,← h₁,one_div_one_div]⟩

theorem passage :
    ∀ᶠ v : Pack E in 𝓝 (base p), 0 ≤ v.2.1 → 0 < v.2.2 →
      ∀ β : Arc 1, Fits (g v.1) β → ∀ x, Journey (a v.1) β v.2.1 v.2.2 x →
        x = S.finish v.1 β (C.Z v.1 v.2) := by
  filter_upwards [S.cross] with v hv ht hh β hb x hx
  obtain ⟨X,hX,he,hx,hp⟩ := hx
  obtain ⟨hd,h₁⟩ := hv ht hh β hb X hX he hp
  have hj : Connects (extArc (coeff (a v.1))) (extArc (-β)) S.d 1
      (S.input v.1 (C.Z v.1 v.2)) x :=
    ⟨X,hX.restrict (Icc_subset_Icc_left hd.le),h₁,hx⟩
  exact ((Connects.iff_block S.time.2).mp hj).2.symm

theorem input_reg : AnalyticAt ℝ (Function.uncurry S.input) (p,0) :=
  analyticAt_const.div S.reg S.positive.ne'

theorem finish_reg (ha : AnalyticAt ℝ a p) (hb : S.Ready β) :
    ContDiffAt ℝ ω (fun v : E × Arc 1 × ℝ => S.finish v.1 v.2.1 v.2.2) (p,β,0) := by
  refine (endpoint_regular hb).comp
    (f:=fun v : E × Arc 1 × ℝ => S.data v.1 v.2.1 v.2.2) (p,β,0) ?_
  have hc := S.input_reg.contDiffAt (n:=ω)
  have he := ha.contDiffAt (n:=ω)
  unfold data coeff
  refine ContDiffAt.prodMk ?_ ?_
  · exact hc.comp (f:=fun v : E × Arc 1 × ℝ => (v.1,v.2.2)) (p,β,0) (by fun_prop)
  · fun_prop

theorem orientation_out (hb : S.Ready β) : deriv (S.finish p β) 0 < 0 := by
  have h₁ : DifferentiableAt ℝ (S.out p β) (S.input p 0) :=
    differentiableAt_of_deriv_ne_zero (endpoint_pos hb).ne'
  have h₂ := (hasDerivAt_const (0:ℝ) (1:ℝ)).div
    ((regular_slice S.reg.contDiffAt).differentiableAt.hasDerivAt) S.positive.ne'
  change deriv (S.out p β ∘ ((fun _ => (1:ℝ)) / S.Y p)) 0 < 0
  erw [deriv_comp 0 h₁ h₂.differentiableAt,h₂.deriv,zero_mul,zero_sub,one_mul]
  exact mul_neg_of_pos_of_neg (endpoint_pos hb)
    (div_neg_of_neg_of_pos (neg_neg_of_pos S.orientation) (sq_pos_of_pos S.positive))

end Section
end AbelChebyshev.Intercept
end

module

public import Abel.Infinite.Coordinates

/-!
# Regular coordinates for the jets that move away from zero

First divide in the ambient space of coefficient arcs. Only then plug
in a local C¹ section. This order avoids asking for extra parameter
regularity of the section. Factorials normalize the new derivative to
the identity at the limiting interpolation site.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc Smooth

theorem conditional_factor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ → ℝ} {p : E} (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,0)) (m : ℕ) :
    ∀ᶠ v : E × ℝ in 𝓝 (p,0), ContDiffAt ℝ ∞ (F v.1) 0 →
      (∀ j < m, iteratedDeriv j (F v.1) 0 = 0) →
      F v.1 v.2 = v.2^m * drop m (F v.1) v.2 := by
  induction m with
  | zero => simp [drop]
  | succ m ih =>
    filter_upwards [joint_factor (F:=fun q => drop m (F q)) (joint_drop hf m),ih]
      with v he hu hc hz
    rw [drop_zero hc,hz m (Nat.lt_succ_self _),zero_div,sub_zero] at he
    rw [hu hc (fun j hj => hz j (by omega)),he,pow_succ,mul_assoc,drop]

def diffEnd (d : ℝ) (i : Bool) (T : Branches) (u : Arc 1) :=
  outer d i u - T i

def factor (m n : ℕ) : ℝ := ((n+m).factorial : ℝ) / n.factorial

theorem factor_pos (m n : ℕ) : 0 < factor m n := by unfold factor; positivity

def shifted (d : ℝ) (i : Bool) (T : Branches) (m l : ℕ) (u : Arc 1) (z : ℝ) :
    Jets l := fun j => factor m j.val * iteratedDeriv j.val (drop m (diffEnd d i T u)) z

variable {d z : ℝ} {g : Profile} {i : Bool} {T : Branches} {m l : ℕ}

theorem diffEnd_reg (h : Entry d g) (ht : AnalyticAt ℝ (T i) 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (diffEnd d i T)) (slice g,0) :=
  ((outer_regular h i).sub
    (ht.contDiffAt.comp (f:=Prod.snd) (slice g,(0:ℝ)) contDiffAt_snd)).of_le (by simp)

theorem diffEnd_slice (h : Entry d g) (ht : AnalyticAt ℝ (T i) 0) :
    ContDiffAt ℝ ∞ (diffEnd d i T (slice g)) 0 :=
  (diffEnd_reg h ht).comp (f:=fun z => (slice g,z)) 0 (by fun_prop)

theorem diffEnd_deriv (h : Entry d g) (ht : AnalyticAt ℝ (T i) 0) (n : ℕ) :
    iteratedDeriv n (diffEnd d i T (slice g)) 0 =
      reading d (i,n) (slice g) - requested T (i,n) :=
  iteratedDeriv_sub (regular_slice (outer_regular h i)).contDiffAt ht.contDiffAt

theorem shifted_zero (h : Entry d g) (ht : AnalyticAt ℝ (T i) 0) (m : ℕ) (j : Fin (l+1)) :
    shifted d i T m l (slice g) 0 j =
      reading d (i,j.val+m) (slice g) - requested T (i,j.val+m) := by
  rw [← diffEnd_deriv h ht,shifted,factor,div_mul_eq_mul_div,div_eq_iff (by positivity)]
  exact (drop_deriv (diffEnd_slice h ht) _ _).symm

theorem shifted_reg (h : Entry d g) (ht : AnalyticAt ℝ (T i) 0) (m l : ℕ) :
    ContDiffAt ℝ 1 (Function.uncurry (shifted d i T m l)) (slice g,0) := by
  apply contDiffAt_pi.mpr
  intro j
  exact (contDiffAt_const.mul (joint (F:=fun u => drop m (diffEnd d i T u))
    (joint_drop (diffEnd_reg h ht) m) j.val)).of_le (by simp)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {O : Arc 1 → Y} {S : Finset Row} {G : Targets Y S × Jets l → Profile}

/-- A solution in all the new jet values, jointly with the interpolation site. -/
theorem Chart.solve (h : Chart O S d T i m l G) (ht : AnalyticAt ℝ (T i) 0) :
    ∃ R : ℝ × Jets l → Jets l, ContDiffAt ℝ 1 R 0 ∧ R 0 = 0 ∧
      ∀ᶠ v in 𝓝 0, shifted d i T m l (slice (G (0,R v))) v.1 = v.2 := by
  let H := fun z v => shifted d i T m l (slice (G (0,v))) z
  have hc : ContDiffAt ℝ 1 (Function.uncurry H) (0,0) := by
    apply (shifted_reg h.family.at.2 ht m l).comp
      (f:=fun v : ℝ × Jets l => (slice (G (0,v.2)),v.1)) (0,0)
    exact (h.family.at.1.regular.comp (f:=fun v : ℝ × Jets l => (0,v.2)) (0,0)
      (by fun_prop)).prodMk contDiffAt_fst
  have he : H 0 =ᶠ[𝓝 0] id := by
    have hh : Tendsto (fun v : Jets l => ((0:Targets Y S),v)) (𝓝 0) (𝓝 0) :=
      (show ContinuousAt (fun v : Jets l => ((0:Targets Y S),v)) 0 by fun_prop).tendsto
    filter_upwards [hh.eventually h.high,hh.eventually h.family] with v hv hg
    ext j
    unfold H
    rw [shifted_zero hg.2 ht,hv j,add_sub_cancel_left]
    rfl
  have hi : Function.Bijective (fderiv ℝ (H 0) 0) := by
    rw [((hasFDerivAt_id (𝕜:=ℝ) _).congr_of_eventuallyEq he).fderiv]
    exact Function.bijective_id
  obtain ⟨R,hr,h₀,hs⟩ := Smooth.solve hc hi
  have hz : H 0 0 = 0 := he.self_of_nhds
  refine ⟨R,hr,h₀,?_⟩
  simpa only [hz,zero_add] using! hs

end AbelChebyshev.Infinite
end

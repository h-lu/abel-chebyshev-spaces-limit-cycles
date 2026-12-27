module

public import Abel.Global.Stage

/-!
# Real and complex tolerances for the induction

The larger real interval keeps both endpoints interior to the smooth
limit theorem. No complex bound is required near the accumulating
right endpoint.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global
open Inward Intercept Smooth

def NearTime (k : ℕ) (ε : ℝ) (f g : ℝ → ℝ) :=
  ∀ j ≤ k, ∀ x ∈ Icc (-2:ℝ) 2, dist (iteratedDeriv j f x) (iteratedDeriv j g x) < ε

def NearComplex (K : Set ℂ) (ε : ℝ) (f g : ℂ → ℂ) :=
  ∀ z ∈ K, dist (f z) (g z) < ε

structure Close (K : Set ℂ) (k : ℕ) (ε : ℝ) (a b : Coeff) : Prop where
  real : NearTime k ε a.1 b.1
  complex : NearComplex K ε a.2 b.2

variable {K L : Set ℂ} {k l : ℕ} {ε δ : ℝ} {a b c : Coeff} {f g h : ℝ → ℝ}

theorem NearTime.triangle (hf : NearTime k ε f g) (hg : NearTime k δ g h) :
    NearTime k (ε+δ) f h :=
  fun j hj x hx => (dist_triangle _ _ _).trans_lt (add_lt_add (hf j hj x hx) (hg j hj x hx))

theorem NearTime.restrict (hf : NearTime k ε f g) (hl : l ≤ k) (hd : ε ≤ δ) :
    NearTime l δ f g := fun j hj x hx => (hf j (hj.trans hl) x hx).trans_le hd

theorem NearTime.arc_dist {f g : Profile} (hf : NearTime k ε f g) :
    dist (Inward.restrict f) (Inward.restrict g) < ε := by
  have he : 0 < ε := dist_nonneg.trans_lt (hf 0 (Nat.zero_le _) 0 (by norm_num))
  rw [ContinuousMap.dist_lt_iff he]
  intro x
  simpa only [iteratedDeriv_zero,restrict_val] using hf 0 (Nat.zero_le _) x.val
    ⟨by linarith [x.property.1],by linarith [x.property.2]⟩

theorem Close.triangle (h : Close K k ε a b) (g : Close K k δ b c) :
    Close K k (ε+δ) a c :=
  ⟨h.real.triangle g.real,fun z hz => (dist_triangle _ _ _).trans_lt
    (add_lt_add (h.complex z hz) (g.complex z hz))⟩

theorem Close.restrict (h : Close K k ε a b) (hL : L ⊆ K) (hl : l ≤ k) (hd : ε ≤ δ) :
    Close L l δ a b :=
  ⟨h.real.restrict hl hd,fun _ hz => (h.complex _ (hL hz)).trans_le hd⟩

theorem Close.refl (K : Set ℂ) (k : ℕ) (h : 0 < ε) (a : Coeff) : Close K k ε a a :=
  ⟨fun _ _ _ _ => by simpa,fun _ _ => by simpa⟩

theorem Close.symm (h : Close K k ε a b) : Close K k ε b a :=
  ⟨fun j hj x hx => (dist_comm _ _).trans_lt (h.real j hj x hx),
    fun z hz => (dist_comm _ _).trans_lt (h.complex z hz)⟩

theorem Close.halves (h : Close K k (ε/2) a b) (g : Close K k (ε/2) b c) :
    Close K k ε a c := by simpa only [add_halves] using h.triangle g

theorem Close.arc_dist (h : Close K k ε a b) : dist (arc a) (arc b) < ε := h.real.arc_dist

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {G : E → Coeff}

theorem Plot.jet_cont (hg : Plot K G p) (j : ℕ) (x : ℝ) :
    ContinuousAt (fun z : E × ℝ => iteratedDeriv j (G z.1).1 z.2) (p,x) :=
  (joint_iteratedDeriv (F:=fun q => (G q).1) (hg.time x) j).continuousAt

theorem Plot.close (hg : Plot K G p) (hK : IsCompact K) (k : ℕ) (he : 0 < ε) :
    ∀ᶠ q in 𝓝 p, Close K k ε (G q) (G p) := by
  have hr : ∀ᶠ q in 𝓝 p, NearTime k ε (G q).1 (G p).1 := by
    have hu : ∀ᶠ q in 𝓝 p, ∀ j ∈ Finset.range (k+1), ∀ x ∈ Icc (-2:ℝ) 2,
        dist (iteratedDeriv j (G q).1 x) (iteratedDeriv j (G p).1 x) < ε := by
      apply (Finset.range (k+1)).finite_toSet.eventually_all.mpr
      intro j _
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro x _
      have hc := hg.jet_cont j x
      exact (hc.dist (hc.comp_of_eq (f:=fun z : E × ℝ => (p,z.2)) (by fun_prop) rfl)).eventually
        (gt_mem_nhds (by simpa using he))
    exact hu.mono fun _ hv j hj => hv j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hc : ∀ᶠ q in 𝓝 p, NearComplex K ε (G q).2 (G p).2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have hu := hg.cont hz
    exact (hu.dist (hu.comp_of_eq (f:=fun v : E × ℂ => (p,v.2)) (by fun_prop) rfl)).eventually
      (gt_mem_nhds (by simpa using he))
  exact (hr.and hc).mono fun _ h => ⟨h.1,h.2⟩

end AbelChebyshev.Global
end

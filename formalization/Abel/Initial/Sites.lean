module

public import Abel.Initial.Directions

/-!
# The three regular sites in the short-interval test

The ordinary site has input zero and the two others have the finite
section inputs from either end. The initial map to the quadratic
interval is a local analytic coordinate at each site.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Initial
open Arc Smooth AbelChebyshev.Infinite

def Trip (g : Profile) (l r x : ℝ) := ExistsOn one_pos (x,block l r (A g),block l r B)

variable {g : Profile} {l r e x : ℝ}

theorem Trip.connects (h : Trip g l r x) (hr : l < r) :
    Connects (A g) B l r x (out g l r x) := (Connects.iff_block hr).mpr ⟨h,rfl⟩

theorem Trip.split (h : Trip g l r x) (hl : l < e) (hr : e < r) :
    Trip g l e x ∧ Trip g e r (out g l e x) := by
  obtain ⟨y,hy,hz⟩ := (h.connects (hl.trans hr)).split hl.le hr.le
  obtain ⟨hv,rfl⟩ := (Connects.iff_block hl).mp hy
  exact ⟨hv,((Connects.iff_block hr).mp hz).1⟩

theorem Trip.stable (h : Trip g l r x) : ∀ᶠ y in 𝓝 x, Trip g l r y :=
  (ExistsOn.fixed h).2

theorem Trip.analytic (h : Trip g l r x) : AnalyticAt ℝ (out g l r) x :=
  ((ContinuousMap.evalCLM ℝ (M:=ℝ) (stop (T:=1) one_pos)).analyticAt _).comp (ExistsOn.fixed h).1

theorem Trip.positive (h : Trip g l r x) : 0 < deriv (out g l r) x := endpoint_pos h

abbrev Site := Option Bool

namespace Patch
variable (D : Patch)

def startAt : Site → ℝ
  | none => 0
  | some _ => D.d

def input : Site → ℝ → ℝ
  | none => id
  | some i => sectionX i D.d

def incoming (i : Site) (z : ℝ) := out D.g (D.startAt i) D.l (D.input i z)
def point (i : Site) := D.incoming i 0
def middle (x : ℝ) := out D.g D.l D.r x
def finish (x : ℝ) := out D.g D.r 1 x
def value (g : Profile) (i : Site) (z : ℝ) := out g (D.startAt i) 1 (D.input i z)

variable (i : Site)
theorem before : D.startAt i < D.l := by cases i; exact D.hl; exact D.dl
theorem start_mem : D.startAt i ∈ Icc (0:ℝ) 1 := by
  cases i; exact ⟨le_rfl,zero_le_one⟩; exact ⟨D.hd.le,D.lt.le⟩

theorem input_reg : AnalyticAt ℝ (D.input i) 0 := by
  cases i; exact analyticAt_id; exact section_analytic _ D.hd

theorem input_ne : deriv (D.input i) 0 ≠ 0 := by
  cases i
  · simp [input]
  · exact section_deriv_ne _ D.hd

theorem feasible {θ : ℝ} (h : θ ≤ 1) : Trip (θ • D.g) (D.startAt i) 1 (D.input i 0) := by
  rcases h.eq_or_lt with rfl|h
  · rw [one_smul]
    cases i
    · exact ⟨_,ivp_zero _ _ _⟩
    · exact D.valid _
  exact (D.entry h).good.existsOn (D.start_mem i).1 ((D.before i).trans (D.lr.trans D.hr)) _

theorem feasible_one : Trip D.g (D.startAt i) 1 (D.input i 0) := by
  simpa using D.feasible i le_rfl

theorem to_left : Trip D.g (D.startAt i) D.l (D.input i 0) :=
  ((D.feasible_one i).split (D.before i) (D.lr.trans D.hr)).1

theorem middle_exists : Trip D.g D.l D.r (D.point i) :=
  (((D.feasible_one i).split (D.before i) (D.lr.trans D.hr)).2.split D.lr D.hr).1

theorem to_right : Trip D.g D.r 1 (D.middle (D.point i)) :=
  (((D.feasible_one i).split (D.before i) (D.lr.trans D.hr)).2.split D.lr D.hr).2

theorem points_in : D.point i ∈ Quadratic.domainQ (scalar 1 (-D.c)) := by
  have h := D.middle_exists i
  unfold Trip at h
  rwa [D.flat_A,D.middle_B] at h

theorem incoming_reg : AnalyticAt ℝ (D.incoming i) 0 :=
  (D.to_left i).analytic.comp (D.input_reg i)

theorem incoming_ne : deriv (D.incoming i) 0 ≠ 0 := by
  have h := ((D.to_left i).analytic.differentiableAt.hasDerivAt.comp 0
    (D.input_reg i).differentiableAt.hasDerivAt).deriv
  exact h.trans_ne (mul_ne_zero (D.to_left i).positive.ne' (D.input_ne i))

@[simp] theorem point_zero : D.point none = 0 := by
  unfold point incoming out endpoint
  simp [input,(ivp_zero one_pos _ _).flow_eq]

theorem point_pos : 0 < D.point (some true) :=
  (ivp_zero _ _ _).strictMono (ExistsOn.flow_ivp (D.to_left (some true)))
    (show 0 < D.input (some true) 0 by
      simp only [input,sectionX,radius_zero]
      exact div_pos (by simp [sign]) (mul_pos (α_pos _) D.hd)) (stop _)

theorem point_neg : D.point (some false) < 0 := by
  have hn : D.input (some false) 0 < 0 := by
    simp only [input,sectionX,radius_zero]
    exact div_neg_of_neg_of_pos (by simp [sign]) (mul_pos (α_pos _) D.hd)
  exact (ExistsOn.flow_ivp (D.to_left (some false))).strictMono (ivp_zero _ _ _) hn (stop _)

theorem points_inj : Function.Injective D.point := by
  have h := D.point_neg
  have h' := D.point_pos
  rintro (_|(_|_)) (_|(_|_)) he <;> simp_all <;> linarith

theorem middle_zero : D.middle 0 = 0 := by
  unfold middle out endpoint
  rw [(ivp_zero _ _ _).flow_eq]; rfl

theorem middle_ne {x : ℝ} (h : Trip D.g D.l D.r x) (hx : x ≠ 0) : D.middle x ≠ 0 :=
  (ExistsOn.flow_ivp h).nonzero hx _

end Patch
end AbelChebyshev.Initial
end

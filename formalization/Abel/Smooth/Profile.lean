module

public import Abel.Segment
public import Abel.Smooth.Implicit
public import Abel.Smooth.Division

/-!
# Smooth profiles, finite tolerances and parameter families

Time derivatives are measured in the sup norm on the unit interval.
Endpoint maps depend on the profile itself in the Banach space of arcs.
All limits of profiles used in the construction are controlled in
every derivative order, one order at a time.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Smooth
open Arc

abbrev Profile := C(ℝ,ℝ)

def slice : Profile →ₗ[ℝ] Arc 1 := block 0 1

@[simp] theorem slice_apply (g : Profile) (t : Icc (0:ℝ) 1) : slice g t = g t := by
  simp [slice]

def timeJet (j : ℕ) (g : Profile) : Arc 1 :=
  open Classical in
  if h : Continuous (iteratedDeriv j g) then slice ⟨_,h⟩ else 0

variable {f g h : Profile} {j k : ℕ} {ε η : ℝ}

theorem timeJet_apply (hg : ContDiff ℝ ∞ g) (j : ℕ) (t : Icc (0:ℝ) 1) :
    timeJet j g t = iteratedDeriv j g t := by
  have hc := hg.continuous_iteratedDeriv (m:=j) (by simp)
  rw [timeJet,dite_eq_left hc,slice_apply]
  rfl

@[simp] theorem timeJet_zero (g : Profile) : timeJet 0 g = slice g := by
  have hc : Continuous (iteratedDeriv 0 g) := by simpa using g.continuous
  rw [timeJet,dite_eq_left hc]
  ext; simp

theorem timeJet_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    timeJet j (f+g) = timeJet j f + timeJet j g := by
  ext t
  rw [timeJet_apply (show ContDiff ℝ ∞ (f+g : Profile) from hf.add hg),
    ContinuousMap.add_apply,timeJet_apply hf,timeJet_apply hg]
  exact iteratedDeriv_add (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))

theorem timeJet_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    timeJet j (f-g) = timeJet j f - timeJet j g := by
  ext t
  rw [timeJet_apply (show ContDiff ℝ ∞ (f-g : Profile) from hf.sub hg),
    ContinuousMap.sub_apply,timeJet_apply hf,timeJet_apply hg]
  exact iteratedDeriv_sub (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))

theorem timeJet_smul (hg : ContDiff ℝ ∞ g) (c : ℝ) (j : ℕ) :
    timeJet j (c • g) = c • timeJet j g := by
  ext t
  rw [timeJet_apply (show ContDiff ℝ ∞ (c • g : Profile) from contDiff_const.mul hg),
    ContinuousMap.smul_apply,timeJet_apply hg]
  exact iteratedDeriv_const_mul_field _ _

@[simp] theorem timeJet_nil (j : ℕ) : timeJet j 0 = 0 := by
  ext t
  rw [timeJet_apply (show ContDiff ℝ ∞ (0:Profile) from contDiff_const)]
  simp

def Near (k : ℕ) (ε : ℝ) (f g : Profile) : Prop :=
  ∀ j ≤ k, dist (timeJet j f) (timeJet j g) < ε

theorem Near.refl (f : Profile) (k : ℕ) (h : 0 < ε) : Near k ε f f :=
  fun _ _ => by simpa

theorem Near.symm (h : Near k ε f g) : Near k ε g f :=
  fun j hj => (dist_comm _ _).trans_lt (h j hj)

theorem Near.weaken (h : Near k ε f g) {l : ℕ} (hl : l ≤ k) (hh : ε ≤ η) :
    Near l η f g := fun j hj => (h j (hj.trans hl)).trans_le hh

theorem Near.trans (h₁ : Near k ε f g) (h₂ : Near k η g h) :
    Near k (ε+η) f h :=
  fun j hj => (dist_triangle _ _ _).trans_lt (add_lt_add (h₁ j hj) (h₂ j hj))

theorem Near.triangle (h₁ : Near k (ε/2) f g) (h₂ : Near k (ε/2) g h) : Near k ε f h :=
  (h₁.trans h₂).weaken le_rfl (by linarith)

theorem Near.at (hh : Near k ε f g) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hj : j ≤ k) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iteratedDeriv j f t - iteratedDeriv j g t| < ε := by
  have h₁ := (timeJet j f - timeJet j g).norm_coe_le_norm ⟨t,ht⟩
  rw [ContinuousMap.sub_apply,timeJet_apply hf,timeJet_apply hg,Real.norm_eq_abs,
    ← dist_eq_norm] at h₁
  exact h₁.trans_lt (hh j hj)

structure Compact (g : Profile) : Prop where
  smooth : ContDiff ℝ ∞ g
  small : ∀ t, t ≤ 0 ∨ 1 ≤ t → g t = 0

theorem Compact.zero : Compact 0 := ⟨contDiff_const,fun _ _ => rfl⟩
theorem Compact.add (hf : Compact f) (hg : Compact g) : Compact (f+g) :=
  ⟨hf.smooth.add hg.smooth,fun t h => by rw [ContinuousMap.add_apply,hf.small t h,
    hg.small t h,add_zero]⟩
theorem Compact.smul (hg : Compact g) (c : ℝ) : Compact (c • g) :=
  ⟨contDiff_const.mul hg.smooth,fun t h => by rw [ContinuousMap.smul_apply,hg.small t h,smul_zero]⟩

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Varies (G : E → Profile) (p : E) : Prop where
  compact : Compact (G p)
  regular : ContDiffAt ℝ 1 (fun q => slice (G q)) p
  cont : ∀ j, ContinuousAt (fun q => timeJet j (G q)) p

variable {G H : E → Profile} {p : E}

theorem Varies.close (h : Varies G p) (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, Near k ε (G q) (G p) := by
  have he : ∀ᶠ q in 𝓝 p, ∀ j ∈ Finset.range (k+1),
      dist (timeJet j (G q)) (timeJet j (G p)) < ε := by
    apply (eventually_all_finset _).mpr
    intro j _
    exact (Metric.tendsto_nhds.mp (h.cont j)) ε hε
  exact he.mono fun q h j hj => h j (Finset.mem_range.mpr (by omega))

theorem Varies.comp {x : P} {φ : P → E} (h : Varies G (φ x)) (hc : ContDiffAt ℝ 1 φ x) :
    Varies (fun v => G (φ v)) x :=
  ⟨h.compact,h.regular.comp x hc,fun j => (h.cont j).comp hc.continuousAt⟩

theorem Varies.const (hg : Compact g) (p : E) : Varies (fun _ => g) p :=
  ⟨hg,contDiffAt_const,fun _ => continuousAt_const⟩

theorem Varies.add (hG : ∀ᶠ q in 𝓝 p, Varies G q) (hH : ∀ᶠ q in 𝓝 p, Varies H q) :
    Varies (fun q => G q + H q) p := by
  have hg := hG.self_of_nhds
  have hh := hH.self_of_nhds
  refine ⟨hg.compact.add hh.compact,?_,fun j => ?_⟩
  · simp only [map_add]
    exact hg.regular.add hh.regular
  · apply ((hg.cont j).add (hh.cont j)).congr
    filter_upwards [hG,hH] with q h₁ h₂
    exact (timeJet_add h₁.compact.smooth h₂.compact.smooth j).symm

theorem Varies.scalar (hg : Compact g) {a : E → ℝ} (ha : ContDiffAt ℝ 1 a p) :
    Varies (fun q => a q • g) p := by
  refine ⟨hg.smul _,?_,fun j => ?_⟩
  · simp only [map_smul]
    exact ha.smul contDiffAt_const
  · simp only [timeJet_smul hg.smooth]
    exact ha.continuousAt.smul continuousAt_const

theorem varies_add (hG : ∀ᶠ q in 𝓝 p, Varies G q) (hH : ∀ᶠ q in 𝓝 p, Varies H q) :
    ∀ᶠ q in 𝓝 p, Varies (fun v => G v + H v) q := by
  filter_upwards [hG.eventually_nhds,hH.eventually_nhds] with q h₁ h₂
  exact Varies.add h₁ h₂

/-- The coefficient on a later unit-speed reparameterization of [d,1]
is a continuous linear function of the whole arc. -/
def late (d : ℝ) : Arc 1 →L[ℝ] Arc 1 :=
  (1-d) • ContinuousMap.compCLM ℝ ℝ
    (⟨fun t => Set.projIcc (0:ℝ) 1 zero_le_one (d+(1-d)*t),by
      exact continuous_projIcc.comp (by fun_prop)⟩ : C(Icc (0:ℝ) 1, Icc (0:ℝ) 1))

theorem late_slice {d : ℝ} (hd : d ∈ Icc 0 1) (g : Profile) :
    late d (slice g) = block d 1 g := by
  ext t
  have hm : d+(1-d)*t ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact add_nonneg hd.1 (mul_nonneg (sub_nonneg.mpr hd.2) t.property.1)
    · nlinarith [mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr hd.2)]
  change (1-d) * slice g (projIcc (0:ℝ) 1 zero_le_one (d+(1-d)*t)) = _
  rw [projIcc_of_mem _ hm,slice_apply,block_apply]

end AbelChebyshev.Smooth
end

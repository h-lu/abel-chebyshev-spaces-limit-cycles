module

public import Abel.Infinite.Family

/-!
# Finite regular observations on one coefficient arc

Ordinary observations depend on the whole arc. Escape observations
start at a positive time d. The support restriction is used only when
relating them to actual finite initial amplitudes.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc Smooth

def observed (d : ℝ) (u : Arc 1) : ℝ → ℝ :=
  endpoint (block d 1 (A 0) - late d u) (block d 1 B)

def outer (d : ℝ) (i : Bool) (u : Arc 1) (z : ℝ) := observed d u (sectionX i d z)

variable {d : ℝ} {g : Profile} {i : Bool}

theorem observed_eq (hd : d ∈ Icc 0 1) (g : Profile) :
    observed d (slice g) = out g d 1 := by
  have he : block d 1 (A 0) - block d 1 g = block d 1 (A g) := by
    ext t; simp; ring
  rw [observed,late_slice hd,he]
  rfl

theorem outer_eq (hd : d ∈ Icc 0 1) (i : Bool) (g : Profile) :
    outer d i (slice g) = escape i d g := by
  ext
  rw [outer,observed_eq hd]; rfl

theorem observed_regular (hg : Good g) (hl : 0 ≤ d) (hr : d < 1) (x : ℝ) :
    ContDiffAt ℝ ω (Function.uncurry (observed d)) (slice g,x) := by
  have he : block d 1 (A g) = block d 1 (A 0) - late d (slice g) := by
    rw [late_slice ⟨hl,hr.le⟩]
    ext t; simp; ring
  have hc := endpoint_regular (hg.existsOn hl hr x)
  rw [he] at hc
  exact hc.comp (f:=fun v : Arc 1 × ℝ => (v.2,block d 1 (A 0) - late d v.1,block d 1 B))
    (slice g,x) (by fun_prop)

theorem outer_regular (h : Entry d g) (i : Bool) :
    ContDiffAt ℝ ω (Function.uncurry (outer d i)) (slice g,0) :=
  (observed_regular h.good h.pos.le h.lt (sectionX i d 0)).comp
    (f:=fun v : Arc 1 × ℝ => (v.1,sectionX i d v.2)) (slice g,0)
    (contDiffAt_fst.prodMk ((section_analytic i h.pos).contDiffAt.comp
      (f:=Prod.snd) (slice g,(0:ℝ)) contDiffAt_snd))

abbrev Row := Bool × ℕ
abbrev Values (S : Finset Row) := (j : ↥S) → ℝ
def cost (j : Row) := weight j.1 j.2
def reading (d : ℝ) (j : Row) (u : Arc 1) := iteratedDeriv j.2 (outer d j.1 u) 0
def readings (d : ℝ) (S : Finset Row) (u : Arc 1) : Values S := fun j => reading d j.1 u

theorem reading_regular (h : Entry d g) (j : Row) :
    ContDiffAt ℝ ω (reading d j) (slice g) :=
  iteratedDeriv_parameter (outer_regular h _) _

theorem readings_regular (h : Entry d g) (S : Finset Row) :
    ContDiffAt ℝ ω (readings d S) (slice g) :=
  contDiffAt_pi.mpr fun _ => reading_regular h _

theorem reading_eq (h : Entry d g) (j : Row) :
    reading d j (slice g) = iteratedDeriv j.2 (escape j.1 d g) 0 := by
  rw [reading,outer_eq ⟨h.pos.le,h.lt.le⟩]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {O : Arc 1 → Y} {S : Finset Row}

def Regular (O : Arc 1 → Y) := ∀ g : Profile, Good g → ContDiffAt ℝ 1 O (slice g)

abbrev Targets (Y : Type) (S : Finset Row) := Y × Values S

def bundle (O : Arc 1 → Y) (S : Finset Row) (d : ℝ) (u : Arc 1) : Targets Y S :=
  (O u,readings d S u)

theorem Regular.bundle (ho : Regular O) (h : Entry d g) (S : Finset Row) :
    ContDiffAt ℝ 1 (Infinite.bundle O S d) (slice g) :=
  (ho g h.good).prodMk ((readings_regular h S).of_le (by simp))

/-- An exact local section in the current observation coordinates. -/
def Free (O : Arc 1 → Y) (S : Finset Row) (d : ℝ) (g : Profile) : Prop :=
  ∃ G : Targets Y S → Profile, G 0 = g ∧ Family d G 0 ∧
    ∀ᶠ p in 𝓝 0, bundle O S d (slice (G p)) = bundle O S d (slice g) + p

theorem Free.data (h : Free O S d g) : Entry d g ∧ Compact g := by
  obtain ⟨G,rfl,hG,_⟩ := h
  exact ⟨hG.at.2,hG.at.1.compact⟩


theorem Free.drop (h : Free O S d g) {R : Finset Row} (hr : R ⊆ S) : Free O R d g := by
  obtain ⟨G,h₀,hG,h⟩ := h
  let f := fun v : Targets Y R => (v.1,fun j : ↥S =>
    if h : j.1 ∈ R then v.2 ⟨j.1,h⟩ else 0)
  have hf : ContDiffAt ℝ 1 f 0 := by
    apply contDiffAt_fst.prodMk
    apply contDiffAt_pi.mpr
    intro j
    by_cases hj : j.1 ∈ R
    · simp only [dite_eq_left hj]; fun_prop
    · simp only [dite_eq_right hj]; fun_prop
  have he : f 0 = 0 := by ext <;> simp [f]
  refine ⟨_,by rw [he,h₀],hG.comp hf he,?_⟩
  have ht : Tendsto f (𝓝 0) (𝓝 0) := he ▸ hf.continuousAt.tendsto
  filter_upwards [ht.eventually h] with q hq
  apply Prod.ext
  · have hh := congrArg Prod.fst hq
    exact hh
  · funext j
    have hu := congrFun (congrArg Prod.snd hq) ⟨j.1,hr j.2⟩
    simpa only [Prod.snd_add,Pi.add_apply,f,dite_eq_left j.2] using! hu

end AbelChebyshev.Infinite
end

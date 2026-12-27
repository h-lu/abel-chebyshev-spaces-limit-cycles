module

public import Abel.Infinite.Levels

/-!
# Coordinates used when moving a high-order contact off the end

The coordinates for the retained rows and those for the temporary
higher rows are independent. After moving the contact, a triangular
inverse recovers simultaneous freedom for the old and new conditions.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc Smooth

abbrev Jets (l : ℕ) := Fin (l+1) → ℝ

def above (i : Bool) (m l : ℕ) : Finset Row :=
  Finset.univ.image fun j : Fin (l+1) => (i,j.val+m)

variable {Y J : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {O : Arc 1 → Y} {S : Finset Row} {d : ℝ} {g : Profile} {m l : ℕ}
  {T : Branches} {i : Bool}

def chooseRows (Y : Type) (S : Finset Row) (i : Bool) (m l : ℕ)
    (v : Targets Y S × Jets l) : Targets Y (S ∪ above i m l) :=
  (v.1.1, fun j => if h : j.1 ∈ S then v.1.2 ⟨j.1,h⟩
    else if h : j.1.2 - m < l+1 then v.2 ⟨j.1.2 - m,h⟩ else 0)

theorem chooseRows_reg :
    ContDiffAt ℝ 1 (chooseRows Y S i m l) 0 := by
  apply (contDiffAt_fst.fst).prodMk
  apply contDiffAt_pi.mpr
  intro j
  by_cases h : j.1 ∈ S
  · simp only [dite_eq_left h]; fun_prop
  simp only [dite_eq_right h]
  split <;> fun_prop

structure Chart (O : Arc 1 → Y) (S : Finset Row) (d : ℝ) (T : Branches) (i : Bool)
    (m l : ℕ) (G : Targets Y S × Jets l → Profile) : Prop where
  family : Family d G 0
  low : Matches S d (G 0) T
  old : ∀ᶠ v in 𝓝 0, bundle O S d (slice (G v)) = bundle O S d (slice (G 0)) + v.1
  high : ∀ᶠ v in 𝓝 0, ∀ j : Fin (l+1),
    reading d (i,j.val+m) (slice (G v)) = requested T (i,j.val+m) + v.2 j

theorem Free.chart (hf : Free O (S ∪ above i m l) d g)
    (hm : Matches (S ∪ above i m l) d g T) (hs : ∀ n, (i,n) ∈ S ↔ n < m) :
    ∃ G, G 0 = g ∧ Chart O S d T i m l G := by
  obtain ⟨H,rfl,hH,he⟩ := hf
  let f := chooseRows Y S i m l
  have h₀ : f 0 = 0 := by ext <;> simp [f,chooseRows]
  have hc : ContDiffAt ℝ 1 f 0 := chooseRows_reg
  have ht : Tendsto f (𝓝 0) (𝓝 0) := h₀ ▸ hc.continuousAt.tendsto
  refine ⟨fun v => H (f v),congrArg H h₀,hH.comp hc h₀,?_,?_,?_⟩
  · rw [h₀]
    exact fun j hj => hm j (Finset.mem_union_left _ hj)
  · rw [h₀]
    filter_upwards [ht.eventually he] with v hv
    have hf := congrArg Prod.fst hv
    refine Prod.ext hf ?_
    funext j
    have hu := congrFun (congrArg Prod.snd hv) ⟨j.1,Finset.mem_union_left _ j.2⟩
    simpa only [Prod.snd_add,Pi.add_apply,f,chooseRows,dite_eq_left j.2] using! hu
  · filter_upwards [ht.eventually he] with v hv
    intro j
    have hj : (i,j.val+m) ∈ S ∪ above i m l :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    have hu := congrFun (congrArg Prod.snd hv) ⟨_,hj⟩
    have hne : (i,j.val+m) ∉ S := mt (hs _).mp (by omega)
    rw [← hm _ hj]
    simpa only [Prod.snd_add,Pi.add_apply,f,chooseRows,dite_eq_right hne,
      Nat.add_sub_cancel,dite_eq_left j.isLt] using! hu

def pairObs (O : Arc 1 → Y) (U : Arc 1 → J) (u : Arc 1) := (O u,U u)

theorem Regular.pair {U : Arc 1 → J} (ho : Regular O) (hu : Regular U) :
    Regular (pairObs O U) := fun g h => (ho g h).prodMk (hu g h)

variable [CompleteSpace Y] [CompleteSpace J]

theorem free_pair {U : Arc 1 → J} {H : Targets Y S × J → Profile} {c : Targets Y S} {w : J}
    (ho : Regular O) (hu : Regular U) (hh : Family d H 0)
    (h₁ : ∀ᶠ v in 𝓝 0, bundle O S d (slice (H v)) = c + v.1)
    (h₂ : ∀ᶠ y in 𝓝 0, U (slice (H (0,y))) = w + y) :
    Free (pairObs O U) S d (H 0) := by
  let F := fun v => (bundle O S d (slice (H v)), U (slice (H v)))
  have hc : ContDiffAt ℝ 1 F 0 :=
    ((ho.bundle hh.at.2 S).prodMk (hu _ hh.at.2.good)).comp 0 hh.at.1.regular
  have hi : Function.Bijective (fderiv ℝ F 0) := by
    apply triangular (x:=0) (y:=0) hc h₁
    have he : HasFDerivAt (fun q => (F (0,q)).2) (ContinuousLinearMap.id ℝ J) 0 :=
      ((hasFDerivAt_id (𝕜:=ℝ) (0:J)).const_add w).congr_of_eventuallyEq h₂
    rw [he.fderiv]
    exact Function.bijective_id
  obtain ⟨R,hr,he,hR⟩ := local_section hc hi
  let f := fun v : Targets (Y × J) S => ((v.1.1,v.2),v.1.2)
  have hf : ContDiffAt ℝ 1 f 0 := by unfold f; fun_prop
  have hz : f 0 = 0 := rfl
  refine ⟨_,congrArg H he,hh.comp (hr.comp (f:=f) 0 hf) he,?_⟩
  filter_upwards [hf.continuousAt.eventually hR] with v hv
  have hu := congrArg Prod.snd hv
  exact Prod.ext (Prod.ext (congrArg (fun x => x.1.1) hv) hu)
    (congrArg (fun x => x.1.2) hv)

end AbelChebyshev.Infinite
end

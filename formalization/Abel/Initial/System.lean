module

public import Abel.Initial.Response
public import Abel.Smooth.Mixed
public import Abel.Smooth.Rank

/-!
# The finite test system

An arbitrary initial number of orders at the origin and five at each
end suffice. The two sets of five include every row of weight at most
three. Higher rows will be created independently as needed.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Initial
open Arc Smooth AbelChebyshev.Infinite

def orders (n : ℕ) : Site → ℕ
  | none => n
  | some _ => 5

def size (n : ℕ) := ∑ i, orders n i

theorem size_pos (n : ℕ) : 0 < size n := by
  apply Finset.sum_pos'
  · exact fun _ _ => Nat.zero_le _
  · exact ⟨some true,Finset.mem_univ _,show (0:ℕ) < 5 by decide⟩

abbrev Index (n : ℕ) := Finite.Slots (orders n)
abbrev Output (n : ℕ) := Index n → ℝ

namespace Patch
variable (D : Patch)

def values (n : ℕ) (g : Profile) : Output n := fun j =>
  iteratedDeriv (j.2.val + skip j.1) (D.value g j.1) 0

def system (n : ℕ) (θ : ℝ) (v : Params (size n)) : Output n :=
  D.values n (θ • D.g + D.dir _ v)

variable {θ : ℝ} {n : ℕ}

theorem value_reg (i : Site) (h : θ ≤ 1) (N : ℕ) :
    ContDiffAt ℝ ω (fun p : (ℝ × Params N) × ℝ =>
      D.value (p.1.1 • D.g + D.dir N p.1.2) i p.2) ((θ,0),0) := by
  let L := ((block (D.startAt i) 1).comp (D.dir N)).toContinuousLinearMap
  let U := fun w : ℝ × Params N => block (D.startAt i) 1 (A 0) -
    (w.1 • block (D.startAt i) 1 D.g + L w.2)
  have he (w : ℝ × Params N) :
      block (D.startAt i) 1 (A (w.1 • D.g + D.dir N w.2)) = U w := by
    ext t
    simp [U,L]
    ring
  have ha : ExistsOn one_pos (D.input i 0,U (θ,0),block (D.startAt i) 1 B) := by
    rw [← he]
    simpa [Trip] using D.feasible i h
  simp only [value,out,he]
  apply (endpoint_regular ha).comp (f:=fun w : (ℝ × Params N) × ℝ =>
    (D.input i w.2,U w.1,block (D.startAt i) 1 B)) ((θ,0),0)
  exact ((D.input_reg i).contDiffAt.comp (f:=Prod.snd) (((θ,0):ℝ × Params N),(0:ℝ))
    contDiffAt_snd).prodMk (by unfold U; fun_prop)

theorem system_reg (n : ℕ) (h : θ ≤ 1) :
    ContDiffAt ℝ ω (Function.uncurry (D.system n)) (θ,0) := by
  apply contDiffAt_pi.mpr
  intro j
  exact iteratedDeriv_parameter
    (F:=fun p : ℝ × Params (size n) => D.value (p.1 • D.g + D.dir _ p.2) j.1)
    (D.value_reg _ h _) _

theorem along_reg (i : Site) (v : Params n) :
    ContDiffAt ℝ ω (Function.uncurry (fun t : ℝ => D.value (D.g + t • D.dir n v) i)) (0,0) := by
  have hn : ContDiffAt ℝ ω (fun p : (ℝ × Params n) × ℝ =>
      D.value (p.1.1 • D.g + D.dir n p.1.2) i p.2) ((1,(0:ℝ) • v),0) := by
    rw [zero_smul]; exact D.value_reg _ le_rfl _
  have hh := hn.comp (f:=fun w : ℝ × ℝ => (((1:ℝ),w.1 • v),w.2)) (0,0)
    (by fun_prop)
  simpa only [Function.comp_def,one_smul,map_smul] using! hh

theorem system_deriv_zero (v : Params (size n))
    (hv : fderiv ℝ (D.system n 1) 0 v = 0) (j : Index n) :
    iteratedDeriv (j.2.val + skip j.1) (D.change j.1 v) 0 = 0 := by
  have h : ContDiffAt ℝ ω (D.system n 1) 0 :=
    (D.system_reg n le_rfl).comp (f:=fun w => ((1:ℝ),w)) 0 (by fun_prop)
  have hd : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hf := (h.differentiableAt (by simp)).hasFDerivAt
  have he : HasDerivAt (fun t : ℝ => D.system n 1 (t • v)) 0 0 := by
    rw [← hv]
    apply HasFDerivAt.comp_hasDerivAt (l:=D.system n 1) _ _ hd
    rwa [zero_smul]
  have hu := ((hasFDerivAt_apply (𝕜:=ℝ) j _).comp_hasDerivAt 0 he).deriv
  unfold change
  rw [← jet_variation (D.along_reg j.1 v)]
  simpa only [Function.comp_def,system,one_smul,map_smul,values,map_zero] using! hu

theorem system_inj (n : ℕ) : Function.Injective (fderiv ℝ (D.system n 1) 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have h : Finite.ManyOrders (Quadratic.domainQ (scalar 1 (-D.c))) (D.seen v) (size n) := by
    refine ⟨Site,inferInstance,D.point,orders n,D.points_inj,D.points_in,rfl,fun i => ?_⟩
    apply D.seen_order
    exact fun j hj => D.system_deriv_zero v hv ⟨i,⟨j,hj⟩⟩
  have hp : (poly (size n) v).natDegree < size n :=
    (Finite.lower_degree (0,v)).trans_lt (Nat.sub_lt (size_pos _) (by decide))
  exact poly_zero (Quadratic.force_zero D.cp D.weight_nonneg D.weight_pos hp h)

theorem system_bij (n : ℕ) : Function.Bijective (fderiv ℝ (D.system n 1) 0) := by
  have he : Module.finrank ℝ (Params (size n)) = Module.finrank ℝ (Output n) := by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_sigma]
    simp [size]
  exact ⟨D.system_inj n,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(fderiv ℝ (D.system n 1) 0).toLinearMap) he).mp (D.system_inj n)⟩

theorem system_near (n : ℕ) :
    ∃ᶠ t in 𝓝 (0:ℝ), Function.Bijective (fderiv ℝ (D.system n t) 0) :=
  rank_near (H:=D.system n) (fun _ ht => D.system_reg n ht.2) (D.system_bij n)

end Patch
end AbelChebyshev.Initial
end

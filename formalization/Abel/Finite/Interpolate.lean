module

public import Abel.Finite.Orthogonal
public import Abel.Finite.Jets
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Monic interpolation with an invertible jet map

The coefficient vector contains the constant in the affine profile and
the n coefficients below the leading term of the monic polynomial.
-/

@[expose] public noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Polynomial
namespace AbelChebyshev.Finite

abbrev Param (n : ℕ) := ℝ × (Fin n → ℝ)

variable {n : ℕ}

def lower (n : ℕ) : Param n →ₗ[ℝ] ℝ[X] where
  toFun z := ∑ i, z.2 i • (X ^ (i:Fin n).val : ℝ[X])
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,smul_smul]

def density (z : Param n) := X ^ n + lower n z

theorem lower_coeff (z : Param n) (i : Fin n) :
    (lower n z).coeff i.val = z.2 i := by
  change (∑ j : Fin n, z.2 j • (X ^ j.val : ℝ[X])).coeff i.val = _
  rw [finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    have he : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
    simp [coeff_X_pow,he]
  · simp

theorem lower_degree (z : Param n) : (lower n z).natDegree ≤ n-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_smul_le _ _).trans
  rw [natDegree_X_pow]
  omega

theorem density_degree (z : Param n) : (density z).natDegree ≤ n :=
  natDegree_add_le_of_degree_le (by simp) ((lower_degree z).trans (Nat.sub_le _ _))

theorem density_ne_zero (z : Param n) : density z ≠ 0 := by
  have hv : (lower n z).coeff n = 0 := by
    by_cases hn : n = 0
    · subst n
      simp [lower]
    · exact coeff_eq_zero_of_natDegree_lt ((lower_degree _).trans_lt (by omega))
  intro h
  have eq := congrArg (fun q : ℝ[X] => q.coeff n) h
  simp [density,hv] at eq

variable {T : ℝ} {C : Scale T}

def Scale.model (C : Scale T) (z : Param n) :=
  C.first z.1 (C.liftPoly (density z))

structure Grid (C : Scale T) (n : ℕ) (ι : Type) [Fintype ι] where
  x : ι → ℝ
  w : ι → ℕ
  inj : Function.Injective x
  good : ∀ i, x i ∈ C.good
  size : ∑ i, w i = n+1

namespace Grid
open Arc
variable {ι : Type} [Fintype ι] (G : Grid C n ι)

abbrev Target := Slots G.w → ℝ

def homogeneous (C : Scale T) (z : Param n) :=
  C.first z.1 (C.liftPoly (lower n z))

theorem hom_add (u v : Param n) :
    homogeneous C (u+v) = homogeneous C u + homogeneous C v := by
  funext r
  simp only [homogeneous, Scale.first, Prod.fst_add, Pi.add_apply,map_add,add_mul,mul_add]
  ring

theorem hom_smul (a : ℝ) (u : Param n) :
    homogeneous C (a • u) = a • homogeneous C u := by
  funext r
  simp only [homogeneous, Scale.first, Prod.smul_fst, Pi.smul_apply, map_smul,
    smul_eq_mul,smul_mul_assoc]
  ring

def linearJets : Param n →ₗ[ℝ] G.Target where
  toFun z := jet G.x G.w (homogeneous C z)
  map_add' u v := by
    rw [hom_add]
    exact jet_add G.x G.w
      (fun i => C.first_regular _ _ _ (G.good i)) (fun i => C.first_regular _ _ _ (G.good i))
  map_smul' a u := by
    rw [hom_smul]
    exact jet_smul _ _ _ _

theorem linearJets_injective : Function.Injective G.linearJets := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  have hj : jet G.x G.w (homogeneous C z) = 0 := hz
  have hh : ManyOrders C.good (homogeneous C z) (n+1) :=
    ⟨ι,inferInstance,G.x,G.w,G.inj,G.good,G.size,
      (jet_zero_order G.x G.w (fun i => C.first_regular _ _ _ (G.good i))).mp hj⟩
  have hp : lower n z = 0 := by
    by_cases hn : n = 0
    · subst n
      simp [lower]
    exact Scale.force_zero ((lower_degree _).trans_lt (by omega)) hh
  obtain ⟨q,_,he,_⟩ := hh.divide C.good_isOpen
  simp only [homogeneous, Scale.first,hp,map_zero,zero_mul,add_zero] at he
  refine Prod.ext ((mul_eq_zero.mp he).resolve_left C.ht.ne') ?_
  funext i
  rw [← lower_coeff z i,hp]
  simp

theorem linearJets_bijective : Function.Bijective G.linearJets := by
  have he : Module.finrank ℝ (Param n) = Module.finrank ℝ G.Target := by
    rw [Module.finrank_prod,Module.finrank_self,Module.finrank_pi,Module.finrank_pi,
      Fintype.card_fin,Fintype.card_sigma]
    simp only [Fintype.card_fin,G.size,add_comm]
  exact ⟨G.linearJets_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp G.linearJets_injective⟩

theorem model_add (u v : Param n) :
    C.model (u+v) = C.model u + homogeneous C v := by
  funext r
  simp only [Scale.model,density,homogeneous,Scale.first,Prod.fst_add,Pi.add_apply,
    map_add,add_mul,mul_add]
  ring

theorem jet_model_add (u v : Param n) :
    jet G.x G.w (C.model (u+v)) = jet G.x G.w (C.model u) + G.linearJets v := by
  rw [model_add]
  exact jet_add G.x G.w
    (fun i => C.first_regular _ _ _ (G.good i)) (fun i => C.first_regular _ _ _ (G.good i))

theorem model_affine (z : Param n) :
    jet G.x G.w (C.model z) =
      jet G.x G.w (C.model (0 : Param n)) + G.linearJets z := by
  simpa only [zero_add] using G.jet_model_add 0 z

/-- Exact jet prescription, endpoint inequalities and no extraneous roots,
for the first variation. -/
theorem interpolate :
    ∃ z : Param n, jet G.x G.w (C.model z) = 0 ∧
      (∀ i, analyticOrderAt (C.model z) (G.x i) = G.w i) ∧
      (∀ r ∈ C.good, C.model z r = 0 → r ∈ range G.x) ∧
      (density z).eval 0 ≠ 0 ∧ (density z).eval C.peak ≠ 0 := by
  obtain ⟨z,hz⟩ := G.linearJets_bijective.2 (-jet G.x G.w (C.model (0 : Param n)))
  have hj : jet G.x G.w (C.model z) = 0 := by rw [G.model_affine,hz,add_neg_cancel]
  have ha : AnalyticOnNhd ℝ (C.model z) C.good := C.first_regular _ _
  have hw := (jet_zero_order G.x G.w (fun i => ha _ (G.good i))).mp hj
  have h : ManyOrders C.good (C.model z) (n+1) :=
    ⟨ι,inferInstance,G.x,G.w,G.inj,G.good,G.size,hw⟩
  have hb : ¬ ManyOrders C.good (C.model z) ((∑ i, G.w i)+1) := by
    rw [G.size]
    exact Scale.order_bound (density_degree z) (density_ne_zero z)
  have he := exhaust_orders ha G.inj G.good hw hb
  have ht {e : ℝ} := Scale.endpoint_test (e := e) (density_degree z) (density_ne_zero z) h
  exact ⟨z,hj,he.1,he.2,ht (Or.inl rfl),ht (Or.inr rfl)⟩

end Grid
end AbelChebyshev.Finite
end

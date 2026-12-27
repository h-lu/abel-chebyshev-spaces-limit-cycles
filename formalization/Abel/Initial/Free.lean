module

public import Abel.Initial.System

/-!
# A free small common initial profile

The local inverse at a regular deformation parameter gives an exact
section of the jets at the origin and both ends with common support.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Initial
open Arc Smooth AbelChebyshev.Infinite

def origin (n : ℕ) (u : Arc 1) : Params n :=
  fun j => iteratedDeriv (j.val+3) (observed 0 u) 0

theorem origin_reg (n : ℕ) : Regular (origin n) := by
  intro g hg
  exact contDiffAt_pi.mpr fun j => (iteratedDeriv_parameter
    (observed_regular hg le_rfl one_pos 0) (j.val+3)).of_le (by simp)

def fill (n : ℕ) (v : Targets (Params n) (cut 3)) : Output n
  | ⟨none,j⟩ => v.1 j
  | ⟨some i,j⟩ => if h : (i,j.val) ∈ cut 3 then v.2 ⟨(i,j.val),h⟩ else 0

theorem fill_reg (n : ℕ) : ContDiffAt ℝ 1 (fill n) 0 := by
  apply contDiffAt_pi.mpr
  rintro ⟨_|i,j⟩
  · simp only [fill]; fun_prop
  · simp only [fill]; split <;> fun_prop

@[simp] theorem fill_zero (n : ℕ) : fill n 0 = 0 := by
  funext j; rcases j with ⟨_|i,j⟩ <;> simp [fill]
  rfl

namespace Patch
variable (D : Patch) {n : ℕ} {θ ε : ℝ}

theorem project {v : Targets (Params n) (cut 3)} {f g : Profile}
    (h : D.values n f = D.values n g + fill n v) :
    bundle (origin n) (cut 3) D.d (slice f) =
      bundle (origin n) (cut 3) D.d (slice g) + v := by
  apply Prod.ext
  · funext j
    have he := congrFun h ⟨none,j⟩
    simp only [Prod.fst_add,bundle,Pi.add_apply,origin,
      observed_eq (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)]
    exact he
  · apply funext
    rintro ⟨⟨i,j⟩,hj⟩
    have hl : j < 5 :=
      Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hj).1).2
    have he := congrFun h ⟨some i,⟨j,hl⟩⟩
    simp only [Pi.add_apply,values,skip,reduceCtorEq,ite_false,fill,dite_eq_left hj] at he
    simp only [Prod.snd_add,bundle,Pi.add_apply,readings,reading,outer_eq ⟨D.hd.le,D.lt.le⟩]
    exact he

theorem test_family (h : Near 3 (a/2) (θ • D.g) 0) (n : ℕ) :
    Family D.d (fun v => θ • D.g + D.dir n v) 0 := by
  have hv : ∀ v, Varies (fun q => θ • D.g + D.dir n q) v :=
    fun _ => Varies.add (Eventually.of_forall (Varies.const (D.compact.smul _)))
      (Eventually.of_forall D.dir_varies)
  have hn := (hv 0).close 3 (half_pos (half_pos a_pos))
  rw [map_zero,add_zero] at hn
  filter_upwards [hn] with v h'
  refine ⟨hv v,D.hd,D.lt,?_,fun t ht => ?_⟩
  · exact near_good (hv v).compact (h'.trans h) (by linarith [a_pos])
  · simp [D.early _ ht.2,D.dir_support v (.inl (ht.2.trans D.dl.le))]

theorem build (h : Near 3 (a/2) (θ • D.g) 0) (ht : θ < 1)
    (hi : Function.Bijective (fderiv ℝ (D.system n θ) 0)) :
    Free (origin n) (cut 3) D.d (θ • D.g) := by
  have hc : ContDiffAt ℝ 1 (D.system n θ) 0 :=
    ((D.system_reg n ht.le).comp (f:=fun w => (θ,w)) 0 (by fun_prop)).of_le (by simp)
  obtain ⟨R,hr,h₀,he⟩ := local_section hc hi
  have hc' := (show ContDiffAt ℝ 1 R (fill n 0) by simpa).comp (f:=fill n) 0 (fill_reg n)
  have hf : Family D.d (fun v => θ • D.g + D.dir _ (R (fill n v))) 0 :=
    (D.test_family h _).comp hc' (by simp [h₀])
  refine ⟨_,by simp [h₀],hf,?_⟩
  have hh : Tendsto (fill n) (𝓝 0) (𝓝 0) := by simpa using (fill_reg n).continuousAt.tendsto
  filter_upwards [hh.eventually he] with v hv
  exact D.project (by simpa only [system,map_zero,add_zero] using hv)

end Patch

theorem initial (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d g, Free (origin n) (cut 3) d g ∧ Near 3 ε g 0 := by
  obtain ⟨D⟩ := patch_exists
  have hv := Varies.scalar D.compact (show ContDiffAt ℝ 1 (fun x : ℝ => x) 0 by fun_prop)
  have hn := hv.close 3 (lt_min he (half_pos a_pos))
  rw [zero_smul] at hn
  obtain ⟨θ,hi,hθ,hn⟩ := ((D.system_near n).and_eventually
    ((gt_mem_nhds zero_lt_one : Iio (1:ℝ) ∈ 𝓝 0) |>.and hn)).exists
  exact ⟨D.d,_,D.build (hn.weaken le_rfl (min_le_right _ _)) hθ hi,
    hn.weaken le_rfl (min_le_left _ _)⟩

end AbelChebyshev.Initial
end

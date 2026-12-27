module

public import Abel.Inward.Physical
public import Abel.Infinite.Section

/-!
# Lifting analytic time germs to small continuous paths

The radius of convergence can only increase on lifting each
multilinear coefficient pointwise with the uniform norm.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Intercept
open Arc

variable {K : Type} [TopologicalSpace K] [CompactSpace K]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

omit [CompactSpace K] [NormedSpace ℝ E] in
private theorem point_update [DecidableEq (Fin n)] (v : Fin n → C(K,E))
    (i : Fin n) (x : C(K,E)) (t : K) :
    (fun j => Function.update v i x j t) = Function.update (fun j => v j t) i (x t) := by
  ext j
  by_cases hj : j = i
  · subst j; simp
  · simp [Function.update_of_ne hj]

def pointwise (f : E [×n]→L[ℝ] ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => C(K,E)) C(K,ℝ) where
  toFun v := ⟨fun t => f (fun j => v j t),
    f.cont.comp (continuous_pi fun j => (v j).continuous)⟩
  map_update_add' := by
    intro _ v i x y
    ext t
    simp only [ContinuousMap.coe_mk,ContinuousMap.add_apply,point_update]
    exact f.map_update_add _ _ _ _
  map_update_smul' := by
    intro _ v i c x
    ext t
    simp only [ContinuousMap.coe_mk,ContinuousMap.smul_apply,point_update]
    exact f.map_update_smul _ _ _ _

theorem pointwise_norm (f : E [×n]→L[ℝ] ℝ) (v : Fin n → C(K,E)) :
    ‖pointwise f v‖ ≤ ‖f‖ * ∏ j, ‖v j‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact (f.le_opNorm (fun j => v j t)).trans
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun j _ => (v j).norm_coe_le_norm t)) (norm_nonneg _))

def liftSeries (p : FormalMultilinearSeries ℝ E ℝ) :
    FormalMultilinearSeries ℝ C(K,E) C(K,ℝ) :=
  fun n => (pointwise (K:=K) (n:=n) (p n)).mkContinuous ‖p n‖ (pointwise_norm (K:=K) (n:=n) (p n))

theorem radius_le (K : Type) [TopologicalSpace K] [CompactSpace K]
    (p : FormalMultilinearSeries ℝ E ℝ) :
    p.radius ≤ (liftSeries (K:=K) p).radius :=
  FormalMultilinearSeries.radius_le_of_le fun n =>
    (pointwise (K:=K) (n:=n) (p n)).mkContinuous_norm_le (norm_nonneg _) (pointwise_norm (K:=K) (n:=n) (p n))

def lift (f : E → ℝ) (x : C(K,E)) : C(K,ℝ) :=
  open Classical in
  if h : Continuous (fun t => f (x t)) then ⟨_,h⟩ else 0

omit [CompactSpace K] [NormedSpace ℝ E] in
theorem lift_eq {f : E → ℝ} {x : C(K,E)} (h : Continuous (fun t => f (x t))) (s : K) :
    lift f x s = f (x s) := by rw [lift,dite_eq_left h]; rfl

theorem sum_lift (p : FormalMultilinearSeries ℝ E ℝ) (y : C(K,E))
    (h : y ∈ Metric.eball 0 (liftSeries (K:=K) p).radius) (t : K) :
    HasSum (fun n => p n (fun _ => y t)) ((liftSeries (K:=K) p).sum y t) := by
  have hs := (ContinuousMap.evalCLM ℝ t).hasSum ((liftSeries (K:=K) p).hasSum h)
  exact hs

theorem lift_analytic {f : E → ℝ} {x : E} (h : AnalyticAt ℝ f x) (K : Type)
    [TopologicalSpace K] [CompactSpace K] :
    AnalyticAt ℝ (lift (K:=K) f) (ContinuousMap.const K x) := by
  obtain ⟨p,r,hp⟩ := h
  have hr := hp.r_le.trans (radius_le K p)
  refine HasFPowerSeriesOnBall.analyticAt (p:=liftSeries (K:=K) p) (r:=r) ⟨hr,hp.r_pos,?_⟩
  intro y hy
  have hy' := Metric.eball_subset_eball hr hy
  have he (t : K) : (liftSeries (K:=K) p).sum y t = f (x + y t) := by
    have ht : y t ∈ Metric.eball (0:E) r := by
      rw [Metric.mem_eball,edist_dist,dist_zero_right] at hy ⊢
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (y.norm_coe_le_norm t)) hy
    exact (sum_lift p y hy' t).unique (hp.hasSum ht)
  have hc : Continuous (fun t => f (x+y t)) := by
    rw [← funext he]
    exact ((liftSeries (K:=K) p).sum y).continuous
  have hh : lift f (ContinuousMap.const K x + y) = (liftSeries (K:=K) p).sum y := by
    ext t
    exact (lift_eq (f:=f) (x:=ContinuousMap.const K x + y) hc t).trans (he t).symm
  rw [hh]
  exact (liftSeries (K:=K) p).hasSum hy' 

def pair (K : Type) [TopologicalSpace K] [CompactSpace K] :
    (E × C(K,ℝ)) →L[ℝ] C(K,E × ℝ) :=
  LinearMap.mkContinuous {
    toFun v := ⟨fun t => (v.1,v.2 t),by fun_prop⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl } 1 (by
    intro v
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    exact max_le_max le_rfl (v.2.norm_coe_le_norm t))

def substPath (g : E → ℝ → ℝ) (v : E × Arc 1) := lift (Function.uncurry g) (pair _ v)

theorem substPath_eq (g : E → ℝ → ℝ) {p : E} {x : Arc 1}
    (h : Continuous (fun t => g p (x t))) (s : Inward.Time) :
    substPath g (p,x) s = g p (x s) :=
  lift_eq (f:=Function.uncurry g) (x:=pair _ (p,x)) h s

theorem substPath_reg {g : E → ℝ → ℝ} {p : E}
    (h : AnalyticAt ℝ (Function.uncurry g) (p,0)) :
    AnalyticAt ℝ (substPath g) (p,0) :=
  (lift_analytic h Inward.Time).comp (f:=pair Inward.Time) ((pair Inward.Time).analyticAt (p,0))

end AbelChebyshev.Intercept
end

module

public import Abel.Inward.Match

/-!
# Joining the two inward trajectories and the full return
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Inward
open Arc

def restrict : C(ℝ,ℝ) →L[ℝ] Line := ContinuousMap.compCLM ℝ ℝ
  ⟨Subtype.val,continuous_subtype_val⟩

@[simp] theorem restrict_val (b : C(ℝ,ℝ)) (u : Coord) : restrict b u = b u.val := rfl

def speed (T : ℝ) := 2/T
def u (T t : ℝ) := speed T*t-1
def A (T t : ℝ) := speed T*u T t
def B (T : ℝ) (b : C(ℝ,ℝ)) (t : ℝ) := speed T*b (u T t)

@[fun_prop] theorem A_cont (T : ℝ) : Continuous (A T) := by unfold A u; fun_prop
@[fun_prop] theorem B_cont (T : ℝ) (b : C(ℝ,ℝ)) : Continuous (B T b) := by unfold B u; fun_prop

variable {T : ℝ} {b : C(ℝ,ℝ)} {β : Line} {x y : ℝ}

theorem facts (ht : 0 < T) (b : C(ℝ,ℝ)) :
    ReturnFacts T (A T) (B T b) :=
  returnFacts ht (A_cont T).continuousOn (B_cont T b).continuousOn

theorem speed_pos (ht : 0 < T) : 0 < speed T := div_pos two_pos ht
theorem speed_end (ht : 0 < T) : speed T*T = 2 := div_mul_cancel₀ _ ht.ne'
theorem speed_mid (ht : 0 < T) : speed T*(T/2) = 1 := by rw [← mul_div_assoc,speed_end ht]; norm_num

theorem segment (g : Arc 1) (hg : Valid g) (x : ℝ) :
    Connects (fun t => t-1) (fun t => -extend one_pos g t) 0 1 x (terminal g x) := by
  have hx := (hg.existsOn x).flow_ivp
  refine ⟨extend one_pos (flow one_pos (x,cubic,-g)), fun t ht => ?_,
    (extend_start _ _).trans hx.1,extend_stop _ _⟩
  have hd := hx.2 _ ht
  rw [extend_at _ _ ht] at hd
  simp only [extend_at _ _ ht, ContinuousMap.add_apply,ContinuousMap.mul_apply,
    ContinuousMap.pow_apply,ContinuousMap.neg_apply,cubic,ContinuousMap.coe_mk] at *
  exact hd

theorem first_half (ht : 0 < T) (hs : Small (restrict b)) (x : ℝ) :
    Connects (A T) (B T b) 0 (T/2) x (terminal (left (restrict b)) x) := by
  obtain ⟨Y,hY,hy₀,hy₁⟩ := segment _ hs.l x
  have hm : MapsTo (fun t => speed T*t) (Icc 0 (T/2)) (Icc 0 1) :=
    fun _ h => ⟨mul_nonneg (speed_pos ht).le h.1,
      (mul_le_mul_of_nonneg_left h.2 (speed_pos ht).le).trans_eq (speed_mid ht)⟩
  refine ⟨fun t => Y (speed T*t),hY.retime _ (fun _ => speed T) hm ?_ ?_ ?_,?_,?_⟩
  · intro t _
    simpa using! ((hasDerivAt_id' t).const_mul (speed T)).hasDerivWithinAt
  · exact fun _ _ => rfl
  · intro t h
    simp only [B,u,extend_at _ _ (hm h),left_apply,restrict_val,L,neg_neg]
  · simpa using hy₀
  · simpa [speed_mid ht] using hy₁

theorem second_half (ht : 0 < T) (hs : Small (restrict b)) (x : ℝ) :
    Connects (A T) (B T b) (T/2) T (terminal (right (restrict b)) x) x := by
  obtain ⟨Y,hY,hy₀,hy₁⟩ := segment _ hs.r x
  have hm : MapsTo (fun t => 2-speed T*t) (Icc (T/2) T) (Icc 0 1) := by
    intro t h
    have h₁ := (mul_le_mul_of_nonneg_left h.2 (speed_pos ht).le).trans_eq (speed_end ht)
    have h₂ := (speed_mid ht).symm.trans_le (mul_le_mul_of_nonneg_left h.1 (speed_pos ht).le)
    exact ⟨sub_nonneg.mpr h₁,by linarith⟩
  refine ⟨fun t => Y (2-speed T*t),hY.retime _ (fun _ => -speed T) hm ?_ ?_ ?_,?_,?_⟩
  · intro t _
    simpa using! (((hasDerivAt_id' t).const_mul (speed T)).const_sub 2).hasDerivWithinAt
  · intro t _
    unfold A u
    ring
  · intro t h
    simp only [B,u,extend_at _ _ (hm h),right_apply,restrict_val,R,neg_mul_neg,
      show 1-(2-speed T*t) = speed T*t-1 by ring]
  · simpa [speed_mid ht,show (2:ℝ)-1=1 by norm_num] using hy₁
  · simpa [speed_end ht] using hy₀

structure InwardMatch (β : Line) : Prop where
  small : Small β
  negative : 0 < contrast β low
  positive : contrast β high = 0

theorem InwardMatch.joins (hm : InwardMatch (restrict b)) (ht : 0 < T) (x : ℝ) :
    x ∈ domain T (A T) (B T b) ∧
      terminal (left (restrict b)) x =
        terminal (right (restrict b)) (AbelChebyshev.terminal T (A T) (B T b) x) := by
  obtain ⟨y,hy⟩ := hm.small.range_incl hm.negative hm.positive (mem_range_self
    (f:=terminal (left (restrict b))) x)
  have hc := second_half ht hm.small y
  rw [hy] at hc
  obtain ⟨z,hz,h₀,h₁⟩ := (first_half ht hm.small x).trans hc (half_pos ht).le (half_lt_self ht).le
  have h : Solves T (A T) (B T b) x z := ⟨h₀,hz.cont,hz⟩
  rw [← ((facts ht b).1 _ _ h).1,h₁,hy]
  exact ⟨⟨z,h⟩,rfl⟩

theorem InwardMatch.domain_eq (hm : InwardMatch (restrict b)) (ht : 0 < T) :
    domain T (A T) (B T b) = univ :=
  Set.eq_univ_of_forall fun x => (hm.joins ht x).1

theorem InwardMatch.closed_iff (hm : InwardMatch (restrict b)) (ht : 0 < T) (x : ℝ) :
    x ∈ closed T (A T) (B T b) ↔ gap (restrict b) x = 0 := by
  rw [← (facts ht b).noExtraFixed,displacement,sub_eq_zero,gap,Pi.sub_apply,sub_eq_zero,
    (hm.joins ht x).2,hm.small.r.mono.injective.eq_iff]

end AbelChebyshev.Inward
end

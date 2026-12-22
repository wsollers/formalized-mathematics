import Kinsey.TopologyOfSurfaces.Chapter01.Logarithms
import Kinsey.TopologyOfSurfaces.Chapter06.Boundary
import Kinsey.TopologyOfSurfaces.Chapter11.Fields

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter06 Complex
open scoped ComplexConjugate Real
noncomputable section

def period : ℂ := 2 * π * I

lemma period_ne : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero

def p230_l19 (f : unitInterval → ℂ) (k : ℤ) :=
  f 0 = f 1 ∧ ∃ L : C(unitInterval, ℂ), (∀ t, exp (L t) = f t) ∧ L 1 - L 0 = k * period
abbrev Turns := p230_l19

lemma same_change {f : unitInterval → ℂ} {L M : C(unitInterval, ℂ)}
    (hL : ∀ t, exp (L t) = f t) (hM : ∀ t, exp (M t) = f t) :
    L 1 - L 0 = M 1 - M 0 := by
  let g (t : unitInterval) := M t - M 0 + L 0
  have he : (L : unitInterval → ℂ) = g := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq L.continuous
      (show Continuous g by unfold g; fun_prop) _ 0 (by simp [g])
    funext t
    apply Subtype.ext
    change exp (L t) = exp (M t - M 0 + L 0)
    rw [exp_add,exp_sub,hL,hL,← hM,← hM,div_mul_cancel₀ _ (exp_ne_zero _)]
  exact sub_eq_iff_eq_add.mpr (congrFun he 1)

private lemma liftIntervalLog (f : C(unitInterval, ℂ)) (neverZero : ∀ t, f t ≠ 0) :
    ∃ L : C(unitInterval, ℂ), ∀ t, exp (L t) = f t := by
  have intervalConvex : Convex ℝ unitInterval := convex_Icc 0 1
  letI : ContractibleSpace unitInterval := intervalConvex.contractibleSpace ⟨0,le_rfl,zero_le_one⟩
  letI : LocallyPathConnectedSpace unitInterval := intervalConvex.locallyPathConnectedSpace
  exact Chapter01.lift_log 0 f f.continuous neverZero

theorem p230_l22 (f : C(unitInterval, ℂ)) (hf : ∀ t, f t ≠ 0) (h : f 0 = f 1) :
    ∃! k, Turns f k := by
  obtain ⟨L, expLift⟩ := liftIntervalLog f hf
  obtain ⟨k, endpointShift⟩ :=
    exp_eq_exp_iff_exists_int.mp ((expLift 1).trans (h.symm.trans (expLift 0).symm))
  have liftChange : L 1 - L 0 = k * period := by rw [endpointShift]; unfold period; ring
  refine ⟨k, ⟨h, L, expLift, liftChange⟩, ?_⟩
  rintro m ⟨_, M, expOtherLift, otherChange⟩
  have sameTurnCount := mul_right_cancel₀ period_ne
    (otherChange.symm.trans ((same_change expOtherLift expLift).trans liftChange))
  exact_mod_cast sameTurnCount
abbrev UniqueIntegralTurnCount := p230_l22

theorem p236_l02 {f : unitInterval → ℂ} {k : ℤ} (h : Turns f k)
    (L : C(unitInterval, ℂ)) (hL : ∀ t, exp (L t) = f t) :
    (L 1 - L 0).im / (2 * π) = k := by
  obtain ⟨_,M,hM,hm⟩ := h
  rw [same_change hL hM,hm,div_eq_iff Real.two_pi_pos.ne']
  simp [period]
abbrev AngleChangeInRevolutions := @p236_l02

def loop (t : unitInterval) := exp ((t.val : ℂ) * period)

lemma loop_norm (t : unitInterval) : ‖loop t‖ = 1 := by
  simp [loop,period,norm_exp]

theorem figure_11_6 : Turns loop 1 := by
  refine ⟨by simp [loop,period,exp_two_pi_mul_I],⟨fun t => (t.val : ℂ)*period,
    by fun_prop⟩,fun _ => rfl,by simp⟩
abbrev PositiveRadialTurn := figure_11_6

lemma turns_conj {f : unitInterval → ℂ} {k : ℤ} (h : Turns f k) :
    Turns (fun t => conj (f t)) (-k) := by
  obtain ⟨he,L,hL,hk⟩ := h
  refine ⟨congrArg _ he,⟨fun t => conj (L t),continuous_conj.comp L.continuous⟩,
    fun t => by change exp (conj (L t)) = _; rw [exp_conj,hL],?_⟩
  change conj (L 1) - conj (L 0) = _
  rw [← map_sub,hk]
  have conjugateTwo : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
  simp [period,conjugateTwo]

theorem figure_11_7 : Turns (fun t => conj (loop t)) (-1) := turns_conj figure_11_6
abbrev NegativeReflectedTurn := figure_11_7

lemma turns_sq {f : unitInterval → ℂ} {k : ℤ} (h : Turns f k) :
    Turns (fun t => f t ^ 2) (2*k) := by
  obtain ⟨he,L,hL,hk⟩ := h
  refine ⟨congrArg (fun z => z^2) he,⟨fun t => L t + L t,by fun_prop⟩,?_,?_⟩
  · intro t
    change exp (L t + L t) = f t ^ 2
    rw [exp_add,hL,sq]
  · change L 1 + L 1 - (L 0 + L 0) = _
    push_cast; linear_combination 2 * hk

def IsIndexExample (v : ℂ → ℂ) (k : ℤ) :=
  Continuous v ∧ (∀ z, v z = 0 ↔ z = 0) ∧ Turns (fun t => v (loop t)) k

theorem exercise_11_14_neg_two : IsIndexExample (fun z => conj z ^ 2) (-2) :=
  ⟨by fun_prop,by simp,by simpa using turns_sq figure_11_7⟩
abbrev NegativeDoubleZero := exercise_11_14_neg_two

theorem exercise_11_14_neg_one : IsIndexExample (fun z => conj z) (-1) :=
  ⟨continuous_conj,by simp,figure_11_7⟩
abbrev NegativeSimpleZero := exercise_11_14_neg_one

theorem exercise_11_14_zero : IsIndexExample (fun z => (‖z‖ : ℂ)) 0 := by
  refine ⟨by fun_prop,by simp,by simp [loop_norm],0,by simp [loop_norm], by simp⟩
abbrev ZeroWithFixedDirection := exercise_11_14_zero

theorem exercise_11_14_one : IsIndexExample id 1 :=
  ⟨continuous_id,by simp,figure_11_6⟩
abbrev PositiveSimpleZero := exercise_11_14_one

theorem exercise_11_14_two : IsIndexExample (fun z => z^2) 2 :=
  ⟨by fun_prop, by simp, by simpa using turns_sq figure_11_6⟩
abbrev PositiveDoubleZero := exercise_11_14_two

variable (v : C(ℂ,ℂ))
abbrev Edge := {γ : C(unitInterval,ℂ) // ∀ t, v (γ t) ≠ 0}

/-- The principal endpoint terms cancel at every vertex in a cycle. -/
lemma edge_lift (a : Edge v) :
    ∃ k : ℤ, ∃ L : C(unitInterval,ℂ), (∀ t, exp (L t) = v (a.val t)) ∧
      L 1 - L 0 = log (v (a.val 1)) - log (v (a.val 0)) + k * period := by
  obtain ⟨L, expLift⟩ := liftIntervalLog (v.comp a.val) a.property
  simp only [ContinuousMap.comp_apply] at expLift
  have sameEndpointRatio : exp (L 1 - L 0) = exp (log (v (a.val 1)) - log (v (a.val 0))) := by
    rw [exp_sub,exp_sub,expLift,expLift,exp_log (a.property _),exp_log (a.property _)] <;> rfl
  obtain ⟨k, periodShift⟩ := exp_eq_exp_iff_exists_int.mp sameEndpointRatio
  exact ⟨k, L, expLift, periodShift⟩

def windingChain : Chain (Edge v) →ₗ[ℤ] ℤ :=
  ExtendCells (fun a => (edge_lift v a).choose)

def edgeEnds : Chain (Edge v) →ₗ[ℤ] Chain ℂ :=
  ExtendCells fun a => atom (a.val 1) - atom (a.val 0)

def angleChanges (L : Edge v → C(unitInterval,ℂ)) : Chain (Edge v) →ₗ[ℤ] ℂ :=
  ExtendCells fun a => L a 1 - L a 0

def inPeriods : ℤ →ₗ[ℤ] ℂ where
  toFun m := (m : ℂ)*period
  map_add' m n := by push_cast; ring
  map_smul' m n := by simp [zsmul_eq_mul,mul_assoc]

theorem p234_l04_cycle (c : Chain (Edge v)) (hc : edgeEnds v c = 0)
    (L : Edge v → C(unitInterval,ℂ)) (hL : ∀ a t, exp (L a t) = v (a.val t)) :
    angleChanges v L c = inPeriods (windingChain v c) := by
  let φ := ExtendCells (fun x : ℂ => log (v x))
  have he : angleChanges v L = φ.comp (edgeEnds v) + inPeriods.comp (windingChain v) := by
    apply cells_ext; intro a
    obtain ⟨M,hM,hm⟩ := (edge_lift v a).choose_spec
    simpa [angleChanges,edgeEnds,windingChain,φ,ExtendCells,inPeriods] using
      (same_change (hL a) hM).trans hm
  rw [he,LinearMap.add_apply,LinearMap.comp_apply,hc,map_zero,zero_add] <;> rfl
abbrev CycleLiftVariation := p234_l04_cycle

/-- The same primitive is valid on each incident edge of one cut patch.
It need not continue across a different patch. -/
def Patch (c : Chain (Edge v)) :=
  edgeEnds v c = 0 ∧ ∃ φ : ℂ → ℂ, ∀ a ∈ c.support,
    Continuous (φ ∘ a.val) ∧ ∀ t, exp (φ (a.val t)) = v (a.val t)

lemma patch_zero (c : Chain (Edge v)) (hc : Patch v c) : windingChain v c = 0 := by
  classical
  obtain ⟨isCycle, φ, primitiveOnEdge⟩ := hc
  let L (a : Edge v) : C(unitInterval,ℂ) :=
    if inSupport : a ∈ c.support then ⟨φ ∘ a.val, (primitiveOnEdge a inSupport).1⟩ else
      (edge_lift v a).choose_spec.choose
  have liftOnSupport (a : Edge v) (inSupport : a ∈ c.support) (t : unitInterval) :
      L a t = φ (a.val t) := by
    unfold L
    rw [dif_pos inSupport] <;> rfl
  have expLift (a : Edge v) (t : unitInterval) : exp (L a t) = v (a.val t) := by
    by_cases inSupport : a ∈ c.support
    · rw [liftOnSupport a inSupport]
      exact (primitiveOnEdge a inSupport).2 t
    · unfold L
      rw [dif_neg inSupport]
      exact (edge_lift v a).choose_spec.choose_spec.1 t
  have changeAtBoundary : angleChanges v L c = (ExtendCells φ).comp (edgeEnds v) c := by
    conv_lhs => rw [← Finsupp.sum_single c]
    conv_rhs => rw [← Finsupp.sum_single c]
    simp only [Finsupp.sum,map_sum]
    refine Finset.sum_congr rfl fun a inSupport => ?_
    rw [show Finsupp.single a (c a) = (c a) • atom a by simp [atom,Finsupp.smul_single],
      map_smul,map_smul]
    simp [angleChanges,edgeEnds,ExtendCells,liftOnSupport a inSupport]
  rw [p234_l04_cycle v c isCycle L expLift,LinearMap.comp_apply,isCycle,map_zero] at changeAtBoundary
  change (windingChain v c : ℂ) * period = 0 at changeAtBoundary
  exact_mod_cast (mul_eq_zero.mp changeAtBoundary).resolve_right period_ne

theorem p234_l04_loop (a : Edge v) (h : a.val 0 = a.val 1) :
    Turns (fun t => v (a.val t)) (windingChain v (atom a)) := by
  obtain ⟨L,hL,hk⟩ := (edge_lift v a).choose_spec
  refine ⟨congrArg v h,L,hL,?_⟩
  simpa [h,windingChain,ExtendCells] using hk
abbrev EdgeCountOnLoops := p234_l04_loop

theorem lemma_11_7 (a b : Chain (Edge v)) :
    windingChain v (a+b) = windingChain v a + windingChain v b :=
  map_add _ _ _
abbrev AdditiveWinding := lemma_11_7

theorem exercise_11_11_disjoint (a b : Chain (Edge v)) (h : Disjoint a.support b.support) :
    windingChain v (a+b) = windingChain v a + windingChain v b := lemma_11_7 v a b
abbrev NoCommonEdge := exercise_11_11_disjoint

theorem exercise_11_11_shared (a b c : Chain (Edge v)) :
    windingChain v (a+c) + windingChain v (b-c) = windingChain v (a+b) ∧
    windingChain v (a+c) + windingChain v (b+c) = windingChain v (a+b+(2:ℕ) • c) := by
  simp only [map_add,map_sub,two_smul]; constructor <;> abel
abbrev BothSharedEdgeOrientations := exercise_11_11_shared

theorem figure_11_10 (a b c d e f : Chain (Edge v))
    (h₁ : Patch v (a+e-c-f)) (h₂ : Patch v (b+f-d-e)) :
    windingChain v (a+b) = windingChain v (c+d) := by
  have hu := patch_zero v _ h₁
  have hl := patch_zero v _ h₂
  simp only [map_add,map_sub] at hu hl ⊢
  omega
abbrev AnnulusSeamCancellation := figure_11_10

end
end Kinsey.TopologyOfSurfaces.Chapter11

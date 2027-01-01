import Laures.ABasicCourseInTopology.Chapter07.Circle
import Laures.ABasicCourseInTopology.Chapter02.Projective
import Laures.ABasicCourseInTopology.Chapter06.FixedPoints

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 Set Topology ContinuousMap Projectivization
open scoped unitInterval

abbrev euclid := Complex.orthonormalBasisOneI.repr
def toRound : Circle ≃ₜ ↥(UnitSphere 1) := circleSphere

def direction (z : Circle) := sphereLine 1 (toRound z)

theorem projectivePhase :
    ∃ e : RealProjective 1 ≃ₜ Circle, ∀ z, e (direction z) = z ^ (2 : ℕ) := by
  have p : IsQuotientMap direction := (example_2_4_12 1).2.comp toRound.isQuotientMap
  have c : Continuous (fun z : Circle => z^2) := continuous_id.pow 2
  have s : Function.Surjective (fun z : Circle => z^2) := by
    intro z
    obtain ⟨t,rfl⟩ := wrap_surj z
    refine ⟨Wrap (t/2),?_⟩
    change Wrap (t/2) ^ (2 : ℕ) = Wrap t
    rw [pow_two,← wrap_add,add_halves]
  apply equalFiberHomeomorph p (c.isClosedMap.isQuotientMap c s)
  intro x y
  rw [direction,direction,sphereLine,sphereLine,mk_eq_mk_iff']
  change (∃ a : ℝ, a • euclid y.val = euclid x.val) ↔ x^2 = y^2
  rw [← Circle.coe_inj,Circle.coe_pow,Circle.coe_pow,sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro ⟨a,ha⟩
    have k : a • y.val = x.val := euclid.injective ((map_smul _ _ _).trans ha)
    have hn : |a| = 1 := by simpa [norm_smul,Real.norm_eq_abs] using congrArg norm k
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn with rfl|rfl
    · exact Or.inl (by simpa using k.symm)
    exact Or.inr (by simpa using k.symm)
  · rintro (h|h)
    · exact ⟨1,by rw [h,one_smul]⟩
    exact ⟨-1,by rw [h,map_neg,neg_one_smul]⟩
abbrev ProjectiveLineByDoubling := projectivePhase

abbrev exercise_7_3_122_model :=
  {p : RealProjective 1 × PlaneDisk // euclid p.2.val ∈ p.1.submodule}
abbrev LineDiskBundle := exercise_7_3_122_model

def stripBoundary : C(Circle,LineDiskBundle) where
  toFun z := ⟨(direction z,boundaryIn z),by
    change (toRound z).val ∈ (sphereLine 1 (toRound z)).submodule
    rw [sphereLine,submodule_mk]
    exact Submodule.mem_span_singleton_self _⟩
  continuous_toFun := by
    have h := (example_2_4_12 1).2.continuous.comp toRound.continuous
    exact (h.prodMk boundaryIn.continuous).subtype_mk _

def zeroSection : C(RealProjective 1,LineDiskBundle) :=
  ⟨fun l => ⟨(l,⟨0,by simp⟩),by simp⟩,by fun_prop⟩

def stripCore : LineDiskBundle ≃ₕ RealProjective 1 where
  toFun := ⟨fun z => z.val.1,continuous_subtype_val.fst⟩
  invFun := zeroSection
  right_inv := sameMap fun _ => rfl
  left_inv := ⟨{
    toFun := fun z => ⟨(z.2.val.1,⟨z.1.val • z.2.val.2.val,by
      have h : ‖z.2.val.2.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2.val.2.property
      simpa [Metric.mem_closedBall,norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.property.1] using
        mul_le_one₀ z.1.property.2 (norm_nonneg _) h⟩),by
      rw [map_smul]; exact z.2.val.1.submodule.smul_mem _ z.2.property⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (Prod.ext rfl (Subtype.ext (zero_smul ℝ _)))
    map_one_left := fun z => Subtype.ext (Prod.ext rfl (Subtype.ext (one_smul ℝ _))) }⟩
abbrev StripContractsAlongFibers := stripCore

def stripCircle := stripCore.trans projectivePhase.choose.toHomotopyEquiv

def exercise_7_3_122_group (x : LineDiskBundle) :
    FundamentalGroup LineDiskBundle x ≃* Multiplicative ℤ :=
  (corollary_7_1_17 stripCircle x).trans (exercise_7_1_111 _).symm
abbrev MobiusGroup := exercise_7_3_122_group

theorem exercise_7_3_122_boundary :
    exercise_7_3_122_group (stripBoundary 1)
      (FundamentalGroup.map stripBoundary 1 ⟦turnAt 1⟧) = Multiplicative.ofAdd 2 := by
  let p := ((turnAt 1).map stripBoundary.continuous).map stripCircle.toFun.continuous
  have e : closeLoop p = PowerMap 2 := by
    apply close_unique
    intro t
    change turn t ^ (2 : ℤ) = projectivePhase.choose (direction (turn t * 1))
    rw [mul_one,projectivePhase.choose_spec]
    exact zpow_natCast (turn t) 2
  change Multiplicative.ofAdd (Degree (closeLoop p)) = _
  rw [e,example_6_4_3_degree]
abbrev BoundaryWindsTwice := exercise_7_3_122_boundary

private def halfTurn (t : I) : Circle := Circle.exp (Real.pi*t.val)

private lemma halfTurnSquare (t : I) : halfTurn t ^ (2 : ℕ) = turn t := by
  rw [UnitIntervalExponential,halfTurn,pow_two,← Circle.exp_add]
  congr 1
  ring

private lemma directionEq (z w : Circle) : direction z = direction w ↔ z^(2 : ℕ) = w^(2 : ℕ) := by
  obtain ⟨e,value⟩ := projectivePhase
  rw [← value,← value,e.injective.eq_iff]

-- Turn the fiber through half a circle while moving once around the line.
private def sweep (z : I × I) : LineDiskBundle :=
  ⟨(direction (halfTurn z.1),⟨(2*z.2.val-1)•(halfTurn z.1).val,by
      have low := z.2.property.1
      have high := z.2.property.2
      rw [mem_closedBall_zero_iff,norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs,abs_le]
      constructor <;> linarith⟩),by
    change euclid ((2*z.2.val-1)•(halfTurn z.1).val) ∈ (sphereLine 1 (toRound (halfTurn z.1))).submodule
    rw [map_smul,sphereLine,submodule_mk]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩

private lemma sweepContinuous : Continuous sweep := by
  have turning : Continuous halfTurn := Circle.exp.continuous.comp (by fun_prop)
  have line : Continuous direction := (example_2_4_12 1).2.continuous.comp toRound.continuous
  refine Continuous.subtype_mk ((line.comp (turning.comp continuous_fst)).prodMk
    (Continuous.subtype_mk ?_ _)) _
  exact ((continuous_const.mul continuous_snd.subtype_val).sub continuous_const).smul
    (turning.comp continuous_fst).subtype_val

private lemma sweepOnto : Function.Surjective sweep := by
  rintro ⟨⟨line,vector,bounded⟩,member⟩
  obtain ⟨point,rfl⟩ := ((example_2_4_12 1).2.comp toRound.isQuotientMap).surjective line
  obtain ⟨t,squareValue⟩ := turn_identification.surjective (point^(2 : ℕ))
  have same : direction (halfTurn t) = direction point :=
    (directionEq _ _).mpr ((halfTurnSquare t).trans squareValue)
  have inside : euclid vector ∈ (direction (halfTurn t)).submodule := same ▸ member
  rw [direction,sphereLine,submodule_mk,Submodule.mem_span_singleton] at inside
  obtain ⟨a,scaled⟩ := inside
  have value : a•(halfTurn t).val = vector := euclid.injective ((map_smul _ _ _).trans scaled)
  have small : |a| ≤ 1 := by
    have norms := congrArg norm value
    rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs] at norms
    exact norms.trans_le (mem_closedBall_zero_iff.mp bounded)
  have ends := abs_le.mp small
  refine ⟨(t,⟨(a+1)/2,by constructor <;> linarith⟩),?_⟩
  refine Subtype.ext (Prod.ext same (Subtype.ext ?_))
  change (2*((a+1)/2)-1)•(halfTurn t).val = vector
  rw [show 2*((a+1)/2)-1 = a by ring,value]

private lemma sweepFibers (x y : I × I) :
    (Quot.mk (EndSeam unitInterval.symmHomeomorph) x = Quot.mk _ y) ↔ sweep x = sweep y := by
  have start : halfTurn 0 = 1 := by simp [halfTurn]
  have finish : (halfTurn 1).val = -1 := by simp [halfTurn,Circle.coe_exp]
  have seam (s : I) : sweep (1,s) = sweep (0,unitInterval.symm s) := by
    refine Subtype.ext (Prod.ext ((directionEq _ _).mpr ?_) (Subtype.ext ?_))
    · change halfTurn 1^(2 : ℕ) = halfTurn 0^(2 : ℕ)
      rw [halfTurnSquare,halfTurnSquare,turn_ends]
    · change (2*s.val-1)•(halfTurn 1).val = (2*(1-s.val)-1)•(halfTurn 0).val
      rw [finish,start,Circle.coe_one,Complex.real_smul,Complex.real_smul]
      push_cast
      ring
  have cancel (t a b : I) (same : sweep (t,a) = sweep (t,b)) : a = b := by
    have vectors : (2*a.val-1)•(halfTurn t).val = (2*b.val-1)•(halfTurn t).val :=
      congrArg (fun p : LineDiskBundle => p.val.2.val) same
    have := smul_left_injective ℝ (Circle.coe_ne_zero (halfTurn t)) vectors
    exact Subtype.ext (by linarith)
  constructor
  · intro same
    have respects : ∀ a b, EndSeam unitInterval.symmHomeomorph a b → sweep a = sweep b := by
      rintro _ _ ⟨s⟩
      exact seam s
    exact congrArg (Quot.lift sweep respects) same
  · obtain ⟨t,a⟩ := x
    obtain ⟨t',b⟩ := y
    intro same
    have turns : turn t = turn t' := by
      rw [← halfTurnSquare,← halfTurnSquare]
      exact (directionEq _ _).mp (congrArg (fun p : LineDiskBundle => p.val.1) same)
    rcases (EndpointFibers t t').mp turns with rfl | ⟨left,right⟩
    · rw [cancel t a b same]
    · simp only [mem_insert_iff,mem_singleton_iff] at left right
      rcases left with rfl | rfl <;> rcases right with rfl | rfl
      · rw [cancel 0 a b same]
      · rw [cancel 0 a _ (same.trans (seam b))]
        exact (Quot.sound (EndSeam.glue (h := unitInterval.symmHomeomorph) b)).symm
      · rw [← cancel 0 _ b ((seam a).symm.trans same)]
        exact Quot.sound (EndSeam.glue (h := unitInterval.symmHomeomorph) a)
      · rw [cancel 1 a b same]

-- The lines lie in the plane, so `n = 2`, because of Errata Laures-030.
theorem p204_l33_corrected : Nonempty (LineDiskBundle ≃ₜ MobiusStrip) := by
  obtain ⟨e,_⟩ := projectivePhase
  letI : T2Space (RealProjective 1) := e.symm.t2Space
  obtain ⟨model,_⟩ := equalFiberHomeomorph isQuotientMap_quot_mk
    (sweepContinuous.isClosedMap.isQuotientMap sweepContinuous sweepOnto) sweepFibers
  exact ⟨model.symm⟩
abbrev LineBundleOverProjectiveLineIsMobius := p204_l33_corrected

end Laures.ABasicCourseInTopology.Chapter07

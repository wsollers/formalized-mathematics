import Wilansky.TopologyForAnalysis.Chapter14.Arrows
import Wilansky.TopologyForAnalysis.Chapter12.Duality
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open CategoryTheory Chapter12

structure RealBanach where
  carrier : Type
  [group : NormedAddCommGroup carrier]
  [scalar : NormedSpace ℝ carrier]
  [complete : CompleteSpace carrier]

attribute [instance] RealBanach.group RealBanach.scalar RealBanach.complete
instance : CoeSort RealBanach Type := ⟨RealBanach.carrier⟩

abbrev problem_14_3_201_category : Category.{0} RealBanach where
  Hom X Y := {f : X →L[ℝ] Y // ‖f‖ ≤ 1}
  id X := ⟨ContinuousLinearMap.id ℝ X,ContinuousLinearMap.norm_id_le⟩
  comp f g := ⟨g.val.comp f.val,(g.val.opNorm_comp_le f.val).trans
    (mul_le_one₀ g.property (norm_nonneg _) f.property)⟩
  id_comp _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  comp_id _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  assoc _ _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
abbrev BanachContractionCategory := problem_14_3_201_category -- 335:45-46 | Real Banach spaces and norm-at-most-one linear maps.
attribute [instance] problem_14_3_201_category

variable {X Y : RealBanach}
def dualSpace (X : RealBanach) : RealBanach := ⟨X →L[ℝ] ℝ⟩
def pullDual (f : X ⟶ Y) : dualSpace Y ⟶ dualSpace X := by
  let pull := (ContinuousLinearMap.compL ℝ X Y ℝ).flip f.val
  exact ⟨pull,pull.opNorm_le_bound zero_le_one fun g => (g.opNorm_comp_le f.val).trans
    (by rw [one_mul]; exact mul_le_of_le_one_right (norm_nonneg _) f.property)⟩
def problem_14_3_201_functor : RealBanachᵒᵖ ⥤ RealBanach where
  obj X := dualSpace X.unop
  map f := pullDual f.unop
  map_id _ := Subtype.ext (ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl)
  map_comp _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl)
abbrev BanachDualFunctor := problem_14_3_201_functor -- 335:45-47 | Precomposition gives a contractive map of the full norm duals. | ContinuousLinearMap.compL

theorem problem_14_3_201_a {f g : X ⟶ Y} (same : pullDual f = pullDual g) : f = g := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨test,_,attains⟩ := exists_dual_vector'' ℝ (f.val x - g.val x)
  have agrees : test (f.val x) = test (g.val x) :=
    congrArg (fun h : dualSpace Y ⟶ dualSpace X => (show X →L[ℝ] ℝ from h.val test) x) same
  rw [map_sub,agrees,sub_self] at attains
  exact sub_eq_zero.mp (norm_eq_zero.mp attains.symm)
abbrev DualOperationFaithful := @problem_14_3_201_a -- 335:46-47 | A norming functional detects disagreement at any vector. | exists_dual_vector''

abbrev scalarObject : RealBanach := ⟨ℝ⟩
def problem_14_3_201_hom : RealBanachᵒᵖ ⥤ Type := example_14_3_9 scalarObject
abbrev ContractiveScalarTests := problem_14_3_201_hom -- 335:45-47 | Hom into the real line consists of the closed unit ball of each norm dual, viewed as a set.
def ballPull (f : X ⟶ Y) : (Y ⟶ scalarObject) → (X ⟶ scalarObject) :=
  ContractiveScalarTests.map f.op

theorem problem_14_3_201_a_ball {f g : X ⟶ Y} (same : ballPull f = ballPull g) : f = g := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨test,small,attains⟩ := exists_dual_vector'' ℝ (f.val x - g.val x)
  have agrees : test (f.val x) = test (g.val x) :=
    congrArg (fun h : X ⟶ scalarObject => h.val x) (congrFun same ⟨test,small⟩)
  rw [map_sub,agrees,sub_self] at attains
  exact sub_eq_zero.mp (norm_eq_zero.mp attains.symm)
abbrev ContractiveScalarTestsFaithful := @problem_14_3_201_a_ball -- 335:46-47 | Norming probes already belong to the scalar hom-set. | exists_dual_vector''

theorem problem_14_3_201_b_ball (f : X ⟶ Y) : Function.Injective (ballPull f) ↔ Epi f := by
  constructor
  · intro one
    constructor
    intro Z g h agree
    apply problem_14_3_201_a_ball
    funext t
    apply one
    exact congrArg (fun k : X ⟶ Z => k ≫ t) agree
  intro epic g h same
  exact (cancel_epi f).mp same
abbrev InjectiveBallPullbackIffEpic := @problem_14_3_201_b_ball -- 335:47-48 | Scalar cancellation detects all epimorphisms.

theorem problem_14_3_201_c_ball_forward (f : X ⟶ Y) (onto : Function.Surjective (ballPull f)) :
    Mono f := by
  constructor
  intro Z g h agree
  apply problem_14_3_201_a_ball
  funext t
  obtain ⟨probe,rfl⟩ := onto t
  exact congrArg (fun k : Z ⟶ Y => k ≫ probe) agree
abbrev SurjectiveBallPullbackForcesMono := @problem_14_3_201_c_ball_forward -- 335:47-48 | Lift each test through the given operator before cancelling.

theorem dualTestsCancel (f : X ⟶ Y) [Epi f] (g h : Y →L[ℝ] ℝ)
    (agree : ∀ x, g (f.val x) = h (f.val x)) : g = h := by
  let M := ‖g‖ + ‖h‖ + 1
  have pos : 0 < M := by unfold M; positivity
  have small (u : Y →L[ℝ] ℝ) (bound : ‖u‖ ≤ M) : ‖M⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,mul_one]
    exact bound
  let a : Y ⟶ scalarObject := ⟨M⁻¹ • g,small g (by unfold M; linarith [norm_nonneg h])⟩
  let b : Y ⟶ scalarObject := ⟨M⁻¹ • h,small h (by unfold M; linarith [norm_nonneg g])⟩
  have equal : f ≫ a = f ≫ b := Subtype.ext (ContinuousLinearMap.ext fun x =>
    congrArg (fun r : ℝ => M⁻¹ • r) (agree x))
  have scaled : M⁻¹ • g = M⁻¹ • h := congrArg Subtype.val ((cancel_epi f).mp equal)
  exact smul_right_injective _ (inv_ne_zero pos.ne') scaled

theorem problem_14_3_201_b (f : X ⟶ Y) : Mono (pullDual f) ↔ Epi f := by
  constructor
  · intro monic
    constructor
    intro Z g h agree
    apply problem_14_3_201_a
    apply (cancel_mono (pullDual f)).mp
    exact congrArg pullDual agree
  intro epic
  constructor
  intro Z g h agree
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  apply dualTestsCancel f
  exact fun x => congrArg (fun k : Z ⟶ dualSpace X => (show X →L[ℝ] ℝ from k.val z) x) agree
abbrev DualMonicExactlyOriginalEpic := @problem_14_3_201_b -- 335:47-48 | Rescale two scalar tests together before applying epic cancellation.
theorem problem_14_3_201_c_forward (f : X ⟶ Y) [Epi (pullDual f)] : Mono f := by
  constructor
  intro Z g h agree
  apply problem_14_3_201_a
  apply (cancel_epi (pullDual f)).mp
  exact congrArg pullDual agree
abbrev DualEpicForcesOriginalMonic := @problem_14_3_201_c_forward -- 335:47-48 | Cancel on the dual side and use faithfulness.

private theorem contractiveBound (f : X ⟶ Y) (x : X) : ‖f.val x‖ ≤ ‖x‖ :=
  (f.val.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) f.property)

theorem p332_l11_all_monos (X : RealBanach) [CategoryTheory.Injective X] : Subsingleton X := by
  let half : X ⟶ X := ⟨(1/2 : ℝ) • ContinuousLinearMap.id ℝ X,by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_one₀ (by norm_num) (norm_nonneg _) ContinuousLinearMap.norm_id_le⟩
  haveI : Mono half := by
    constructor
    intro Z g h same
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    exact smul_right_injective _ (by norm_num : (1/2:ℝ) ≠ 0)
      (congrArg (fun k : Z ⟶ X => k.val z) same)
  obtain ⟨back,fixes⟩ := CategoryTheory.Injective.factors (𝟙 X) half
  have trivial (x : X) : x = 0 := by
    have bound := contractiveBound back (half.val x)
    have point : back.val (half.val x) = x :=
      congrArg (fun k : X ⟶ X => k.val x) fixes
    rw [point] at bound
    change ‖x‖ ≤ ‖(1/2:ℝ) • x‖ at bound
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at bound
    exact norm_le_zero_iff.mp (by linarith)
  exact ⟨fun x y => (trivial x).trans (trivial y).symm⟩
abbrev InjectivityAgainstAllMonosForcesZero := p332_l11_all_monos -- 332:10-13 | Categorical injectivity in the contraction category forces triviality because halving cannot split on a nonzero object.

private theorem isoOfTestLift (f : X ⟶ Y) [Epi f] (ontoTests : Function.Surjective (ballPull f)) :
    IsIso f := by
    have preserves (x : X) : ‖f.val x‖ = ‖x‖ := by
      obtain ⟨test,small,attains⟩ := exists_dual_vector'' ℝ x
      obtain ⟨probe,agreement⟩ := ontoTests ⟨test,small⟩
      have agrees : probe.val (f.val x) = test x :=
        congrArg (fun k : X ⟶ scalarObject => k.val x) agreement
      have estimate : ‖probe.val (f.val x)‖ ≤ ‖f.val x‖ := contractiveBound probe (f.val x)
      change test x = ‖x‖ at attains
      rw [agrees,attains,Real.norm_of_nonneg (norm_nonneg _)] at estimate
      exact le_antisymm (contractiveBound f x) estimate
    let embedding : X →ₗᵢ[ℝ] Y := ⟨f.val.toLinearMap,preserves⟩
    have onto : Function.Surjective embedding := by
      intro y
      by_contra outside
      obtain ⟨test,vanishes,one⟩ := problem_12_4_13 f.val.range
        embedding.isometry.isClosedEmbedding.isClosed_range (x := y) outside
      have zero := dualTestsCancel f test 0 (fun x => vanishes _ ⟨x,rfl⟩)
      exact zero_ne_one ((congrArg (fun g : Y →L[ℝ] ℝ => g y) zero).symm.trans one)
    let e := LinearIsometryEquiv.ofSurjective embedding onto
    let back : Y ⟶ X := ⟨e.symm.toContinuousLinearEquiv.toContinuousLinearMap,
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
        rw [one_mul]; exact (e.symm.norm_map y).le⟩
    exact ⟨⟨back,Subtype.ext (ContinuousLinearMap.ext fun x => e.symm_apply_apply x),
      Subtype.ext (ContinuousLinearMap.ext fun y => e.apply_symm_apply y)⟩⟩

theorem problem_14_3_201_d_ball (f : X ⟶ Y) : Function.Bijective (ballPull f) ↔ IsIso f := by
  constructor
  · intro both
    haveI := (problem_14_3_201_b_ball f).mp both.1
    exact isoOfTestLift f both.2
  intro iso
  exact (CategoryTheory.isIso_iff_bijective (ContractiveScalarTests.map f.op)).mp inferInstance
abbrev BijectiveBallPullbackIffIso := @problem_14_3_201_d_ball -- 335:47-49 | A bijection on scalar tests supplies an isometry with dense closed range. | LinearIsometryEquiv.ofSurjective

theorem problem_14_3_201_d (f : X ⟶ Y) : IsIso (pullDual f) ↔ IsIso f := by
  constructor
  · intro iso
    haveI := (problem_14_3_201_b f).mp inferInstance
    apply isoOfTestLift f
    intro test
    refine ⟨⟨(inv (pullDual f)).val test.val,
      (contractiveBound (inv (pullDual f)) test.val).trans test.property⟩,?_⟩
    exact Subtype.ext (congrArg (fun k : dualSpace X ⟶ dualSpace X => k.val test.val)
      (IsIso.inv_hom_id (pullDual f)))
  intro iso
  change IsIso (BanachDualFunctor.map f.op)
  infer_instance
abbrev DualReflectsIsomorphisms := @problem_14_3_201_d -- 335:47-49 | A dual inverse makes the original an isometry; Hahn–Banach excludes a proper closed range. | LinearIsometryEquiv.ofSurjective

theorem problem_14_3_202_counterexample : ¬ Balanced RealBanach := by
  intro balanced
  let half : scalarObject ⟶ scalarObject := ⟨(1/2 : ℝ) • ContinuousLinearMap.id ℝ ℝ,by
    rw [norm_smul,ContinuousLinearMap.norm_id,Real.norm_eq_abs]; norm_num⟩
  have one : Function.Injective half.val := by
    intro x y eq
    change (1/2 : ℝ) * x = (1/2 : ℝ) * y at eq
    exact mul_left_cancel₀ (by norm_num : (1/2:ℝ) ≠ 0) eq
  have onto : Function.Surjective half.val := by
    intro y
    exact ⟨(2:ℝ)*y,show (1/2:ℝ)*(2*y) = y by ring⟩
  haveI : Mono half := by
    constructor
    intro Z g h eq
    exact Subtype.ext (ContinuousLinearMap.ext fun z =>
      one (congrArg (fun k : Z ⟶ scalarObject => k.val z) eq))
  haveI : Epi half := by
    constructor
    intro Z g h eq
    apply Subtype.ext; apply ContinuousLinearMap.ext; intro x
    obtain ⟨y,rfl⟩ := onto x
    exact congrArg (fun k : scalarObject ⟶ Z => k.val y) eq
  haveI := isIso_of_mono_of_epi half
  have backwards : (inv half).val (half.val 1) = (1:ℝ) :=
    congrArg (fun k : scalarObject ⟶ scalarObject => k.val 1) (IsIso.hom_inv_id half)
  have bound := contractiveBound (inv half) (half.val 1)
  rw [backwards] at bound
  change ‖(1:ℝ)‖ ≤ ‖(1/2:ℝ)*1‖ at bound
  norm_num at bound
abbrev BanachContractionsNotBalanced := problem_14_3_202_counterexample -- 335:50-53 | Halving is bijective, but its inverse doubles the norm.

theorem problem_14_3_201_c_ball_counterexample :
    ∃ (X Y : RealBanach) (f : X ⟶ Y), Mono f ∧ ¬ Function.Surjective (ballPull f) := by
  by_contra! all
  apply problem_14_3_202_counterexample
  constructor
  intro X Y f monic epic
  exact (problem_14_3_201_d_ball f).mp ⟨(problem_14_3_201_b_ball f).mpr epic,all X Y f monic⟩
abbrev MonosNeedNotLiftContractiveTests := problem_14_3_201_c_ball_counterexample -- 335:47-48 | Lifting every unit-ball test across monomorphisms would force the contraction category to be balanced.

end Wilansky.TopologyForAnalysis.Chapter14

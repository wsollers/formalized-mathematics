import Laures.ABasicCourseInTopology.Chapter08.Counting
import Laures.ABasicCourseInTopology.Chapter08.Powers
import Laures.ABasicCourseInTopology.Chapter07.Torus

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open CategoryTheory Chapter06 Chapter07

private theorem positiveExponent (n : ℕ) : NeZero ((n+1 : ℕ) : ℤ) :=
  ⟨by omega⟩

-- Index zero denotes the real cover, not the constant zeroth power.
def circleModel : ℕ → Cover.{0,0} Circle
  | 0 => { total := ℝ, p := Wrap, covering := figure_6_6 }
  | n+1 =>
    letI := positiveExponent n
    { total := Circle, p := PowerMap ((n+1 : ℕ) : ℤ), covering := example_8_1_3_power _ }

def circleMark : (n : ℕ) → Fiber (circleModel n).p 1
  | 0 => ⟨(0 : ℝ),wrap_zero⟩
  | n+1 => ⟨(1 : Circle),one_zpow ((n+1 : ℕ) : ℤ)⟩

def circleSubgroup (n : ℕ) : Subgroup (FundamentalGroup Circle 1) :=
  Subgroup.zpowers (exercise_7_1_111 1 (Multiplicative.ofAdd (n : ℤ)))

private theorem circleMapImage (f : CircleMaps) (cover : Covering f) (x b : Circle)
    (projects : f x = b) :
    imageAt cover (b := b) ⟨x,projects⟩ =
      Subgroup.zpowers (exercise_7_1_111 b (Multiplicative.ofAdd (Degree f))) := by
  subst b
  have same : imageAt cover (b := f x) ⟨x,rfl⟩ = (FundamentalGroup.map f x).range := by
    unfold imageAt
    congr 1
    ext loop
    rw [FundamentalGroup.mapOfEq_apply]
    obtain ⟨path⟩ := loop
    rfl
  rw [same,p153_l11]
  have generator := exercise_7_1_111_natural f x 1
  rw [exercise_7_1_111_generator,mul_one] at generator
  exact congrArg Subgroup.zpowers generator

theorem circleModelImage (n : ℕ) :
    imageAt (circleModel n).covering (circleMark n) = circleSubgroup n := by
  cases n with
  | zero =>
    have trivial : circleSubgroup 0 = ⊥ := by
      apply Subgroup.zpowers_eq_bot.mpr
      exact map_one (exercise_7_1_111 1)
    rw [trivial]
    apply eq_bot_iff.mpr
    rintro _ ⟨loop,rfl⟩
    have trivialLoops : Subsingleton (FundamentalGroup ℝ 0) := inferInstance
    have unique : loop = 1 := trivialLoops.elim loop 1
    rw [unique,map_one]
    exact Subgroup.one_mem _
  | succ n =>
    letI := positiveExponent n
    have image := circleMapImage (PowerMap ((n+1 : ℕ) : ℤ)) (example_8_1_3_power _)
      1 1 (one_zpow _)
    rw [example_6_4_3_degree] at image
    exact image

theorem allCircleSubgroups (H : Subgroup (FundamentalGroup Circle 1)) :
    ∃ n, H = circleSubgroup n := by
  let turns := exercise_7_1_111 1
  let generator := turns (Multiplicative.ofAdd 1)
  have powers (k : ℤ) : generator ^ k = turns (Multiplicative.ofAdd k) := by
    unfold generator
    rw [← map_zpow,← Int.ofAdd_mul,one_mul]
  have spans : H ≤ Subgroup.zpowers generator := by
    intro g _
    obtain ⟨k,rfl⟩ := turns.surjective g
    exact ⟨k.toAdd,powers k.toAdd⟩
  obtain ⟨n,generated⟩ := (Subgroup.le_zpowers_iff generator H).mp spans
  exact ⟨n,generated.trans (congrArg Subgroup.zpowers
    ((zpow_natCast generator n).symm.trans (powers n)))⟩

theorem circleInclusion (m n : ℕ) : circleSubgroup m ≤ circleSubgroup n ↔ n ∣ m := by
  unfold circleSubgroup
  rw [Subgroup.zpowers_le,Subgroup.mem_zpowers_iff,← Int.natCast_dvd_natCast]
  constructor
  · rintro ⟨k,equal⟩
    rw [← map_zpow,← Int.ofAdd_mul] at equal
    exact ⟨k,(Multiplicative.ofAdd.injective ((exercise_7_1_111 1).injective equal)).symm⟩
  rintro ⟨k,equal⟩
  exact ⟨k,by rw [← map_zpow,← Int.ofAdd_mul,equal]⟩

local instance circleLocalPaths : LocallyPathConnectedSpace Circle := p177_l31 figure_6_6 wrap_surj

private theorem circleClassification : (fiberAt (1 : Circle)).IsEquivalence :=
  corollary_8_5_1 (universalImpliesSemilocal example_8_5_12_exp wrap_surj) 1

def circleOrbit (n : ℕ) : cosets (circleSubgroup n) ≅ (fiberAt (1 : Circle)).obj (circleModel n) := by
  haveI : ConnectedSpace (circleModel n).total := by
    cases n
    · exact inferInstanceAs (ConnectedSpace ℝ)
    · exact inferInstanceAs (ConnectedSpace Circle)
  rw [← circleModelImage]
  exact p181_l29 _ (circleMark n)

def circleModelMaps (m n : ℕ) :
    (circleModel m ⟶ circleModel n) ≃ (cosets (circleSubgroup m) ⟶ cosets (circleSubgroup n)) := by
  letI := circleClassification
  let fullyFaithful := Functor.FullyFaithful.ofFullyFaithful (fiberAt (1 : Circle))
  let source := circleOrbit m
  let target := circleOrbit n
  refine fullyFaithful.homEquiv.trans ?_
  exact ⟨fun f => source.hom ≫ f ≫ target.inv,fun g => source.inv ≫ g ≫ target.hom,
    by intro f; simp,by intro g; simp⟩

theorem circleArrow (m n : ℕ) : Nonempty (circleModel m ⟶ circleModel n) ↔ n ∣ m := by
  let loops := (exercise_7_1_111 1).symm
  letI : CommGroup (FundamentalGroup Circle 1) :=
    MonoidHom.commGroupOfInjective loops.toMonoidHom loops.injective
  exact (circleModelMaps m n).nonempty_congr.trans (p182_l23.1.trans (circleInclusion m n))

theorem example_8_5_4_circle (P : Cover.{0,0} Circle) [ConnectedSpace P.total] :
    ∃! n : ℕ, Nonempty (P ≅ circleModel n) := by
  letI := circleClassification
  obtain ⟨x⟩ := ((p181_l28 P 1).mp inferInstance).1
  obtain ⟨n,subgroup⟩ := allCircleSubgroups (imageAt P.covering x)
  have orbit := p181_l29 P x
  rw [subgroup] at orbit
  let comparison := (fiberAt (1 : Circle)).preimageIso (orbit.symm ≪≫ circleOrbit n)
  refine ⟨n,⟨comparison⟩,?_⟩
  rintro m ⟨other⟩
  exact Nat.dvd_antisymm ((circleArrow n m).mp ⟨comparison.inv ≫ other.hom⟩)
    ((circleArrow m n).mp ⟨other.inv ≫ comparison.hom⟩)
abbrev ConnectedCircleCovers := example_8_5_4_circle

def circleArrowsAsSheets (m n : ℕ) (divides : n ∣ m) :
    (circleModel m ⟶ circleModel n) ≃ Fiber (circleModel n).p 1 := by
  let loops := (exercise_7_1_111 1).symm
  letI : CommGroup (FundamentalGroup Circle 1) :=
    MonoidHom.commGroupOfInjective loops.toMonoidHom loops.injective
  exact ((circleModelMaps m n).trans (cosetMaps ((circleInclusion m n).mpr divides))).trans
    ((circleOrbit n).app (SingleObj.star _)).toEquiv

def circleAutomorphisms (n : ℕ) : Multiplicative (ZMod n) ≃* Aut (circleModel n) := by
  refine MulEquiv.trans ?_ (p167_l16 (circleModel n)).symm
  cases n with
  | zero => exact (exercise_7_1_111 1).trans (p187_l09 example_8_5_12_exp (circleMark 0))
  | succ n =>
    letI := positiveExponent n
    have deck := exercise_8_1_133_group ((n+1 : ℕ) : ℤ)
    rw [Int.natAbs_natCast] at deck
    exact deck

-- `0 < n` is needed for the count because of Errata Laures-024.
theorem p182_l24_corrected (m n : ℕ) :
    (Nonempty (circleModel m ⟶ circleModel n) ↔ n ∣ m) ∧
    (n ∣ m → 0 < n → Nat.card (circleModel m ⟶ circleModel n) = n) ∧
    Nonempty (Multiplicative (ZMod n) ≃* Aut (circleModel n)) := by
  refine ⟨circleArrow m n,fun divides positive => ?_,⟨circleAutomorphisms n⟩⟩
  rw [Nat.card_congr (circleArrowsAsSheets m n divides)]
  cases n with
  | zero => omega
  | succ n =>
    letI := positiveExponent n
    exact (p163_l32 ((n+1 : ℕ) : ℤ) 1).trans (Int.natAbs_natCast _)
abbrev CircleMorphismCount := p182_l24_corrected

theorem p182_l24_counterexample : Infinite (circleModel 0 ⟶ circleModel 0) := by
  let identify := (circleArrowsAsSheets 0 0 dvd_rfl).trans (example_8_1_3_exponential 1)
  exact Infinite.of_injective identify.symm identify.symm.injective
abbrev InfiniteExponentialEndomorphisms := p182_l24_counterexample

end Laures.ABasicCourseInTopology.Chapter08

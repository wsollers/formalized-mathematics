import Laures.ABasicCourseInTopology.Chapter08.Lifting
import Laures.ABasicCourseInTopology.Chapter06.Lifting
import Laures.ABasicCourseInTopology.Chapter04.SeparationExamples
import Laures.ABasicCourseInTopology.Chapter04.OnePoint
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Set Topology Chapter04 Chapter06
open scoped unitInterval OnePoint

-- One isolated point in each copy of the convergent sequence. The limit
-- has an empty fiber but every neighborhood meets the composite image.
def isolatedGraph : Set (OnePoint ℕ × ℕ) := {z | z.1 = (z.2 : OnePoint ℕ)}

theorem p164_l21 :
    Covering (Subtype.val : isolatedGraph → OnePoint ℕ × ℕ) ∧
    Covering (Prod.fst : OnePoint ℕ × ℕ → OnePoint ℕ) ∧
    ¬ Covering (fun z : isolatedGraph => z.val.1) := by
  have closedGraph : IsClosed isolatedGraph :=
    isClosed_eq continuous_fst (OnePoint.continuous_coe.comp continuous_snd)
  have openGraph : IsOpen isolatedGraph := by
    apply isOpen_prod_iff.mpr
    intro point n equality
    change point = (n : OnePoint ℕ) at equality
    subst point
    have openPoint : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
      simpa using OnePoint.isOpenMap_coe {n} (isOpen_discrete _)
    refine ⟨{(n : OnePoint ℕ)},{n},openPoint,isOpen_discrete _,rfl,rfl,?_⟩
    rintro ⟨a,b⟩ ⟨atPoint,atIndex⟩
    exact (show a = (n : OnePoint ℕ) from atPoint).trans
      (congrArg OnePoint.some (show b = n from atIndex)).symm
  refine ⟨?_,example_8_1_3_product _ _,?_⟩
  · intro point
    by_cases onGraph : point ∈ isolatedGraph
    · let chart : Sheets (Subtype.val : isolatedGraph → OnePoint ℕ × ℕ) isolatedGraph Unit :=
        ⟨fun _ => id,fun _ => continuous_id,fun _ => IsOpenMap.id,fun _ _ => rfl,
          fun _ _ equality => ⟨(),Subtype.ext equality.symm,fun _ _ => rfl⟩⟩
      exact chart.even openGraph continuous_subtype_val onGraph
    letI : IsEmpty (Fiber (Subtype.val : isolatedGraph → OnePoint ℕ × ℕ) point) :=
      ⟨fun x => onGraph ((show x.val.val = point from x.property) ▸ x.val.property)⟩
    exact IsEvenlyCovered.of_preimage_eq_empty _ (closedGraph.isOpen_compl.mem_nhds onGraph)
      (eq_empty_of_forall_notMem fun z outside => outside z.property)
  intro composite
  obtain ⟨U,atLimit,openDomain,⟨sheets⟩⟩ := sheetsAt composite (∞ : OnePoint ℕ)
  obtain ⟨_,inDomain,⟨n,rfl⟩⟩ := mem_closure_iff.mp
    (OnePoint.denseRange_coe (X := ℕ) ∞) U openDomain atLimit
  obtain ⟨label,_,_⟩ := sheets.unique ⟨(n,n),rfl⟩ ⟨n,inDomain⟩ rfl
  exact OnePoint.coe_ne_infty label.val.val.2
    ((show label.val.val.1 = (label.val.val.2 : OnePoint ℕ) from label.val.property).symm.trans label.property)
abbrev CompositionCanFail := p164_l21

abbrev positiveTurn : Ioi (0 : ℝ) → Circle := Wrap ∘ Subtype.val

theorem exercise_8_1_127 : ¬ Covering positiveTurn := by
  intro assumedCovering
  let descendingPath : C(I,ℝ) := ⟨fun t => 1 - t.val,by fun_prop⟩
  let startPoint : Ioi (0 : ℝ) := ⟨1,mem_Ioi.mpr zero_lt_one⟩
  obtain ⟨positiveLift,⟨projectsToPath,startsAtOne⟩,_⟩ := p170_l20 assumedCovering (Wrap.comp descendingPath) startPoint (by simp [descendingPath,startPoint,positiveTurn])
  have uniqueRealLift := figure_6_6.eq_of_comp_eq (continuous_subtype_val.comp positiveLift.continuous)
    descendingPath.continuous projectsToPath 0 (by simp [descendingPath,startsAtOne,startPoint])
  have endsAtZero : (positiveLift 1).val = 0 := by
    simpa [descendingPath] using congrFun uniqueRealLift 1
  exact (show 0 < (positiveLift 1).val from (positiveLift 1).property).ne endsAtZero.symm
abbrev HalfLineStopsLifting := exercise_8_1_127

theorem exercise_8_1_128 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    {p : X → Y} (localHomeomorphism : IsLocalHomeomorph p) : Covering p ∧ ∀ y, Finite (Fiber p y) := by
  have coveringMap := isLocalHomeomorph_iff_isCoveringMap.mp localHomeomorphism
  refine ⟨coveringMap,fun y => ?_⟩
  letI : CompactSpace (Fiber p y) :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage coveringMap.continuous).isCompact
  letI := (coveringMap y).discreteTopology_fiber
  exact finite_of_compact_of_discrete
abbrev CompactLocalHomeomorphism := @exercise_8_1_128

theorem exercise_8_1_129 :
    IsLocalHomeomorph positiveTurn ∧ Function.Surjective positiveTurn ∧ ¬ Covering positiveTurn := by
  refine ⟨figure_6_6.isLocalHomeomorph.comp isOpen_Ioi.isOpenEmbedding_subtypeVal.isLocalHomeomorph,
    ?_,exercise_8_1_127⟩
  intro z
  obtain ⟨t,rfl⟩ := wrap_surj z
  obtain ⟨k,largeEnough⟩ := exists_int_gt (-t)
  exact ⟨⟨t+k,show 0 < t+k by linarith⟩,(p125_l36 _ t).mpr ⟨k,by ring⟩⟩
abbrev SurjectiveButNotCovering := exercise_8_1_129

theorem exercise_8_1_131_1 : Covering (fun _ : ℕ => ()) ∧ CompactSpace Unit ∧ ¬ CompactSpace ℕ :=
  ⟨IsCoveringMap.of_discreteTopology _,inferInstance,fun _ =>
    Set.infinite_univ (isCompact_univ.finite_of_discrete : (univ : Set ℕ).Finite)⟩
abbrev InfiniteSheetsNotCompact := exercise_8_1_131_1

theorem exercise_8_1_131_2 : Covering (Empty.elim : Empty → ℝ) ∧ CompactSpace Empty ∧
    ¬ CompactSpace ℝ := ⟨IsCoveringMap.of_isEmpty _,inferInstance,figure_4_4_real.2.2.1⟩
abbrev CompactTotalCanMissBase := exercise_8_1_131_2

theorem exercise_8_1_131_3 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {p : X → Y} (coveringMap : Covering p) : T2Space X := by
  refine ⟨fun x y distinct => ?_⟩
  by_cases sameProjection : p x = p y
  · exact coveringMap.isSeparatedMap x y sameProjection distinct
  obtain ⟨U,V,openLeft,openRight,leftMem,rightMem,disjointImages⟩ := t2_separation sameProjection
  exact ⟨_,_,openLeft.preimage coveringMap.continuous,openRight.preimage coveringMap.continuous,leftMem,rightMem,
    disjoint_left.mpr (fun _ a b => disjoint_left.mp disjointImages a b)⟩
abbrev HausdorffPullsUp := @exercise_8_1_131_3

theorem exercise_8_1_131_4 : Covering (Empty.elim : Empty → Clump) ∧ T2Space Empty ∧
    ¬ T2Space Clump := ⟨IsCoveringMap.of_isEmpty _,inferInstance,figure_4_4_clump.2.2.1⟩
abbrev HausdorffCanMissBadPart := exercise_8_1_131_4

open Polynomial in
theorem exercise_8_1_132 (p : Polynomial ℂ) (largeDegree : 2 ≤ p.natDegree) : ¬ Covering p.eval := by
  intro coveringMap
  have injectiveEvaluation := (exercise_8_2_136 coveringMap).injective
  let normalized := p - Polynomial.C (p.eval 0)
  have degreeUnchanged : normalized.natDegree = p.natDegree := natDegree_sub_C
  have nonzero : normalized ≠ 0 := fun vanishes => by rw [vanishes,natDegree_zero] at degreeUnchanged; omega
  have rootsAtZero : normalized.roots = Multiset.replicate normalized.roots.card 0 := by
    apply Multiset.eq_replicate_card.mpr
    intro z root
    apply injectiveEvaluation
    simpa [normalized,IsRoot,sub_eq_zero] using (mem_roots nonzero).mp root
  have evaluationFormula (z : ℂ) : normalized.eval z = normalized.leadingCoeff * z ^ p.natDegree := by
    rw [(IsAlgClosed.splits normalized).eval_eq_prod_roots,rootsAtZero,IsAlgClosed.card_roots_eq_natDegree,degreeUnchanged]
    simp
  let ζ := Complex.exp (2 * Real.pi * Complex.I / p.natDegree)
  have primitive : IsPrimitiveRoot ζ p.natDegree := Complex.isPrimitiveRoot_exp _ (by omega)
  have equalValues : normalized.eval ζ = normalized.eval 1 := by
    rw [evaluationFormula,evaluationFormula,primitive.pow_eq_one,one_pow]
  exact primitive.ne_one largeDegree (injectiveEvaluation (by simpa [normalized] using equalValues))
abbrev PolynomialCoverHasSmallDegree := exercise_8_1_132

end Laures.ABasicCourseInTopology.Chapter08

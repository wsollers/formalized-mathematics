import Wilansky.TopologyForAnalysis.Chapter05.ProgressionSpace
import Wilansky.TopologyForAnalysis.Chapter04.FunctionalSeparation
import Wilansky.TopologyForAnalysis.Chapter04.FiniteSpaces
import Wilansky.TopologyForAnalysis.Chapter02.SeparationExamples
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.Topology.Piecewise
import Mathlib.SetTheory.Cardinal.Arithmetic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Chapter02 Chapter04 MeasureTheory

theorem example_5_2_9 {a b : ℝ} {G : Set ℝ}
    (dense : Icc a b ⊆ closure G) (opened : IsOpen (Subtype.val ⁻¹' G : Set ↥(Icc a b))) :
    IsTotallyDisconnected (Icc a b \ G) := by
  intro A inside connected x left y right
  have rule {u v : ℝ} (first : u ∈ A) (second : v ∈ A) : v ≤ u := by
    by_contra! ordered
    obtain ⟨z,above,below⟩ := exists_between ordered
    obtain ⟨t,interval,member⟩ := mem_closure_iff.mp
      (dense ⟨(inside first).1.1.trans above.le,below.le.trans (inside second).1.2⟩)
      (Ioo u v) isOpen_Ioo ⟨above,below⟩
    exact (inside (connected.ordConnected.out first second
      ⟨interval.1.le,interval.2.le⟩)).2 member
  exact le_antisymm (rule right left) (rule left right)
abbrev DenseOpenIntervalComplementTotallyDisconnected := @example_5_2_9

theorem p093_l28 (bound : ENNReal) (small : bound < 1) :
    ∃ F ⊆ Icc (0:ℝ) 1, IsClosed F ∧ ¬ Dense F ∧ IsTotallyDisconnected F ∧
      ¬ F.Countable ∧ bound < volume F := by
  let Q := range ((↑) : ℚ → ℝ)
  have count : Q.Countable := countable_range _
  have large : bound < volume (Icc (0:ℝ) 1 \ Q) := by
    rw [measure_sdiff_null (count.measure_zero volume),Real.volume_Icc]
    simpa using small
  have measurable : MeasurableSet (Icc (0 : ℝ) 1 \ Q) :=
    measurableSet_Icc.diff count.measurableSet
  obtain ⟨F, inside, compact, positive⟩ := measurable.exists_lt_isCompact large
  have avoids : Q ⊆ Fᶜ := fun _ rational member => (inside member).2 rational
  have dense : Dense Fᶜ := (show Dense Q from Rat.denseRange_cast).mono avoids
  refine ⟨F,inside.trans sdiff_subset,compact.isClosed,fun all => ?_,?_,
    fun finite => (not_lt_of_ge bot_le) (positive.trans_eq (finite.measure_zero volume)),positive⟩
  · have zero : (0:ℝ) ∈ F := compact.isClosed.closure_subset (all _)
    exact (inside zero).2 ⟨0,by simp⟩
  · have disconnected := example_5_2_9 (a := 0) (b := 1) (G := Fᶜ)
      (fun x _ => dense x) (compact.isClosed.isOpen_compl.preimage continuous_subtype_val)
    exact fun A subset => disconnected A (fun _ member =>
      ⟨(inside (subset member)).1,fun outside => outside (subset member)⟩)
abbrev LargeClosedTotallyDisconnectedSets := p093_l28

variable {X : Type*} [TopologicalSpace X]

theorem problem_5_2_112_a :
    (∃ f : C(X,ℝ), f * f = f ∧ f ≠ 0 ∧ f ≠ 1) ↔ Disconnected X := by
  classical
  constructor
  · rintro ⟨f,square,nonzero,nonunit⟩
    have values (x : X) : f x = 0 ∨ f x = 1 := by
      have equation : f x * f x = f x := DFunLike.congr_fun square x
      exact (mul_eq_zero.mp (show f x * (f x - 1) = 0 by nlinarith)).imp_right sub_eq_zero.mp
    let U := {x | f x = 1}
    have complement : Uᶜ = {x | f x = 0} := by
      ext x; simp only [U,mem_compl_iff,mem_setOf_eq]; rcases values x with h | h <;> simp [h]
    refine ⟨U,⟨isClosed_eq f.continuous continuous_const,isClosed_compl_iff.mp ?_⟩,?_,?_⟩
    · rw [complement]; exact isClosed_eq f.continuous continuous_const
    · intro empty
      apply nonzero
      ext x
      exact (values x).resolve_right (eq_empty_iff_forall_notMem.mp empty x)
    · intro whole
      exact nonunit (ContinuousMap.ext fun x => eq_univ_iff_forall.mp whole x)
  · rintro ⟨U,both,nonempty,proper⟩
    let f : C(X,ℝ) := ⟨U.piecewise (fun _ => 1) (fun _ => 0),
      Continuous.piecewise (by rw [isClopen_iff_frontier_eq_empty.mp both]; simp)
        continuous_const continuous_const⟩
    obtain ⟨x,inside⟩ := nonempty_iff_ne_empty.mpr nonempty
    obtain ⟨y,outside⟩ := nonempty_compl.mpr proper
    refine ⟨f,?_,fun equal => ?_,fun equal => ?_⟩
    · ext z; by_cases member : z ∈ U <;> simp [f,Set.piecewise,member]
    · simpa [f,Set.piecewise,inside] using DFunLike.congr_fun equal x
    · simpa [f,Set.piecewise,show y ∉ U from outside] using DFunLike.congr_fun equal y
abbrev NontrivialIdempotentIffDisconnected := @problem_5_2_112_a

theorem problem_5_2_112_b [T35Space X] : IsDomain C(X,ℝ) ↔ Nonempty X ∧ Subsingleton X := by
  constructor
  · intro domain
    refine ⟨by
      by_contra! empty
      exact zero_ne_one (show (0 : C(X,ℝ)) = 1 by ext x; exact isEmptyElim x),⟨?_⟩⟩
    intro x y
    by_contra different
    obtain ⟨f,first,second,_⟩ := p081_l10.mp inferInstance x {y} isClosed_singleton different
    have zero : f x = 0 := first rfl
    have one : f y = 1 := second rfl
    let low : C(X,ℝ) := ⟨fun z => max (1 - 2*f z) 0,by fun_prop⟩
    let high : C(X,ℝ) := ⟨fun z => max (2*f z - 1) 0,by fun_prop⟩
    have vanish : low * high = 0 := by
      ext z
      change max (1 - 2*f z) 0 * max (2*f z - 1) 0 = 0
      rcases le_total (2*f z) 1 with left | right
      · rw [max_eq_right (sub_nonpos.mpr left),mul_zero]
      · rw [max_eq_right (sub_nonpos.mpr right),zero_mul]
    rcases mul_eq_zero.mp vanish with equal | equal
    · simpa [low,zero] using DFunLike.congr_fun equal x
    · have vanishesAtY := DFunLike.congr_fun equal y
      norm_num [high,one] at vanishesAtY
  · rintro ⟨⟨x⟩,single⟩
    apply Function.Injective.isDomain (ContinuousMap.evalAlgHom ℝ ℝ x)
    intro f g equal
    ext y; rw [Subsingleton.elim y x]; exact equal
abbrev ContinuousDomainIffSingleton := @problem_5_2_112_b

open Cardinal in
theorem problem_5_2_202 (I : Type*) [Infinite I] :
    ∃ S : Set (I → ℕ+), #S = #I ∧ @T2Space S
      (TopologicalSpace.induced Subtype.val (@Pi.topologicalSpace I (fun _ => ℕ+)
        (fun _ => ProgressionTopology))) ∧
      @IsPreconnected (I → ℕ+) (@Pi.topologicalSpace I (fun _ => ℕ+)
        (fun _ => ProgressionTopology)) S := by
  classical
  letI : TopologicalSpace ℕ+ := ProgressionTopology
  letI := p092_l52
  letI := example_5_2_8
  let axis (i : I) (n : ℕ+) : I → ℕ+ := fun j => if j = i then n else 1
  let S := ⋃ i, range (axis i)
  refine ⟨S,?_,inferInstance,isPreconnected_iUnion ⟨fun _ => 1,mem_iInter.mpr fun i =>
    ⟨1,by ext; simp [axis]⟩⟩ (fun i => isPreconnected_range ?_)⟩
  · apply le_antisymm
    · let param (p : I × ℕ+) : S := ⟨axis p.1 p.2,mem_iUnion.mpr ⟨_,mem_range_self _⟩⟩
      have onto : Function.Surjective param := by
        rintro ⟨f,member⟩
        obtain ⟨i,n,rfl⟩ := mem_iUnion.mp member
        exact ⟨(i,n),rfl⟩
      apply (mk_le_of_surjective onto).trans_eq
      simp [mk_prod,mk_pnat,mk_mul_aleph0_eq]
    · let mark (i : I) : S := ⟨axis i 2,mem_iUnion.mpr ⟨i,mem_range_self _⟩⟩
      apply mk_le_of_injective (f := mark)
      intro i j equal
      by_contra distinct
      simpa [mark,axis,distinct] using congrFun (congrArg Subtype.val equal) i
  · exact continuous_pi fun j => Continuous.if_const _ continuous_id continuous_const
abbrev ConnectedHausdorffSpaceOfEachInfiniteSize := problem_5_2_202

abbrev noProperClopen {n : ℕ} (family : FamilyCode n) :=
  ∀ U ∈ family, Uᶜ ∈ family → U = ∅ ∨ U = Finset.univ

def problem_5_2_205_def (n : ℕ) :=
  (Finset.univ.filter fun family : FamilyCode n =>
    passesTopologyTest family ∧ noProperClopen family).card
abbrev ConnectedTopologyCount := problem_5_2_205_def
def problem_5_2_205_tzero (n : ℕ) :=
  letI topologyTest : ∀ family : FamilyCode n, Decidable (passesTopologyTest family) :=
    fun _ => inferInstance
  letI connectednessTest : ∀ family : FamilyCode n, Decidable (noProperClopen family) :=
    fun _ => inferInstance
  (Finset.univ.filter fun family : FamilyCode n => passesTopologyTest family ∧
    noProperClopen family ∧ ∀ x y : Fin n, x ≠ y → ∃ U ∈ family, ¬ (x ∈ U ↔ y ∈ U)).card
abbrev ConnectedKolmogorovCount := problem_5_2_205_tzero
theorem problem_5_2_205_a : ConnectedTopologyCount 1 = 1 := by decide
abbrev OnePointConnectedCount := problem_5_2_205_a
theorem problem_5_2_205_b : ConnectedKolmogorovCount 1 = 1 := by decide
abbrev OnePointConnectedKolmogorovCount := problem_5_2_205_b
theorem problem_5_2_205_c : ConnectedKolmogorovCount 2 = 2 := by decide
abbrev TwoPointConnectedKolmogorovCount := problem_5_2_205_c
theorem problem_5_2_205_d : ConnectedTopologyCount 2 = 3 := by decide
abbrev TwoPointConnectedCount := problem_5_2_205_d
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem p095_l28_tzero : ConnectedKolmogorovCount 3 = 12 := by decide
abbrev ThreePointConnectedKolmogorovCount := p095_l28_tzero
set_option maxHeartbeats 6000000 in
theorem p095_l28 : ConnectedTopologyCount 3 = 19 := by decide
abbrev ThreePointConnectedCount := p095_l28

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem p095_l28_four_tzero : ConnectedKolmogorovCount 4 = 146 := by
  refine (countByPoint (0 : Fin 4) (fun family =>
    noProperClopen family ∧ ∀ x y : Fin 4, x ≠ y → ∃ U ∈ family, ¬ (x ∈ U ↔ y ∈ U))).trans ?_
  decide +kernel
abbrev FourPointConnectedKolmogorovCount := p095_l28_four_tzero

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem p095_l28_four : ConnectedTopologyCount 4 = 233 := by
  refine (countByPoint (0 : Fin 4) noProperClopen).trans ?_
  decide +kernel
abbrev FourPointConnectedCount := p095_l28_four

end Wilansky.TopologyForAnalysis.Chapter05

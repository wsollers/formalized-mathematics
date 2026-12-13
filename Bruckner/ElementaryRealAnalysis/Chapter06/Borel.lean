import Bruckner.ElementaryRealAnalysis.Chapter04.Components
import Bruckner.ElementaryRealAnalysis.Chapter04.OpenClosed
import Bruckner.ElementaryRealAnalysis.Chapter04.Topology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Order.IsLUB

/-! §6.6. Index zero denotes the book's first term. Mathlib supplies `IsGδ`;
its dual below uses the same predicate on the complement. Both are related
to the book's sequence descriptions, including the empty family cases. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Filter Chapter04
open scoped Topology

abbrev definition_6_14 (H : Set ℝ) : Prop := IsGδ H

abbrev CountableIntersectionOfOpenSets := definition_6_14

theorem definition_6_14_iff (H : Set ℝ) :
    IsGδ H ↔ ∃ G : ℕ → Set ℝ, (∀ n, IsOpen (G n)) ∧ H = ⋂ n, G n :=
  isGδ_iff_eq_iInter_nat

abbrev GDeltaSequenceCriterion := definition_6_14_iff

abbrev IsFσ {X : Type*} [TopologicalSpace X] (E : Set X) : Prop := IsGδ Eᶜ

abbrev definition_6_18 (E : Set ℝ) : Prop := IsFσ E

abbrev CountableUnionOfClosedSets := definition_6_18

theorem definition_6_18_iff {X : Type*} [TopologicalSpace X] (E : Set X) :
    IsFσ E ↔ ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ E = ⋃ n, F n := by
  constructor
  · intro h
    obtain ⟨G, ho, he⟩ := isGδ_iff_eq_iInter_nat.mp h
    refine ⟨fun n => (G n)ᶜ, fun n => (ho n).isClosed_compl, ?_⟩
    rw [← compl_iInter, ← he, compl_compl]
  · rintro ⟨F, hc, rfl⟩
    unfold IsFσ
    rw [compl_iUnion]
    exact IsGδ.iInter_of_isOpen fun n => (hc n).isOpen_compl

abbrev FSigmaSequenceCriterion := @definition_6_18_iff

section

variable {X ι : Type*} [TopologicalSpace X] {A B : Set X}

theorem IsFσ.of_isClosed (h : IsClosed A) : IsFσ A := h.isOpen_compl.isGδ

theorem IsFσ.inter (hA : IsFσ A) (hB : IsFσ B) : IsFσ (A ∩ B) := by
  unfold IsFσ
  rw [compl_inter]
  exact IsGδ.union hA hB

theorem IsFσ.iUnion [Countable ι] {F : ι → Set X} (hF : ∀ i, IsFσ (F i)) :
    IsFσ (⋃ i, F i) := by
  unfold IsFσ
  rw [compl_iUnion]
  exact IsGδ.iInter hF

end

theorem p394_l11 {ι : Type*} [Countable ι] (F : ι → Set ℝ)
    (hF : ∀ i, MeasurableSet (F i)) :
    MeasurableSet (⋃ i, F i) ∧ MeasurableSet (⋂ i, F i) :=
  ⟨MeasurableSet.iUnion hF, MeasurableSet.iInter hF⟩

abbrev BorelSetsClosedUnderCountableOperations := @p394_l11

theorem p394_l15 (E : Set ℝ) (hE : IsGδ E ∨ IsFσ E) : MeasurableSet E := by
  rcases hE with h | h
  · exact h.measurableSet
  · exact MeasurableSet.of_compl (IsGδ.measurableSet h)

abbrev BothLowClassesAreBorel := p394_l15

theorem p394_l21 (C : Set (Set ℝ)) (hC : ∀ U ∈ C, IsOpen U) :
    IsOpen (⋃₀ C) :=
  theorem_4_17_3 C hC

abbrev ArbitraryOpenUnionsStayOpen := p394_l21

private theorem intervalThickenings (a b : ℝ) :
    Icc a b = ⋂ n : ℕ, Ioo (a - 1 / ((n : ℝ) + 1)) (b + 1 / ((n : ℝ) + 1)) := by
  ext x
  simp only [mem_Icc, mem_iInter, mem_Ioo]
  constructor
  · rintro ⟨hl, hu⟩ n
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨(sub_lt_self _ hp).trans_le hl, hu.trans_lt (lt_add_of_pos_right _ hp)⟩
  · intro h
    constructor
    · by_contra! hxa
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxa)
      linarith only [hn, (h n).1]
    · by_contra! hbx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hbx)
      linarith only [hn, (h n).2]

theorem p394_l24 :
    (⋂ n : ℕ, Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) = {0} ∧
      IsClosed ({0} : Set ℝ) ∧ ¬ IsOpen ({0} : Set ℝ) := by
  refine ⟨?_, isClosed_singleton, not_isOpen_singleton _⟩
  simpa only [Icc_self, zero_sub, zero_add] using (intervalThickenings 0 0).symm

abbrev ShrinkingOpenIntervalsMeetOnlyAtZero := p394_l24

theorem p394_l33 (q : ℕ → ℝ) (hq : range q = RationalPoints) :
    (⋂ k, ({q k} : Set ℝ)ᶜ) = RationalPointsᶜ ∧
      (∀ k, IsOpen ({q k} : Set ℝ)ᶜ) ∧ IsGδ RationalPointsᶜ ∧
      ¬ IsOpen RationalPointsᶜ ∧ ¬ IsClosed RationalPointsᶜ := by
  refine ⟨?_, fun _ => isClosed_singleton.isOpen_compl,
    (countable_range ((↑) : ℚ → ℝ)).isGδ_compl,
    fun h => example_4_10_6 (isOpen_compl_iff.mp h),
    fun h => example_4_13_6 (isClosed_compl_iff.mp h)⟩
  rw [← compl_iUnion, iUnion_singleton_eq_range, hq]

abbrev IrrationalsAsIntersectionOfPuncturedLines := p394_l33

theorem p394_l13 :
    (∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n)) ∧
      ¬ IsClosed (⋃ n, F n) ∧ ¬ IsOpen (⋃ n, F n)) ∧
    (∃ G : ℕ → Set ℝ, (∀ n, IsOpen (G n)) ∧
      ¬ IsOpen (⋂ n, G n) ∧ ¬ IsClosed (⋂ n, G n)) := by
  obtain ⟨q, hq⟩ := (countable_range ((↑) : ℚ → ℝ)).exists_eq_range (range_nonempty _)
  have h := p394_l33 q hq.symm
  refine ⟨⟨fun n => {q n}, fun _ => isClosed_singleton, ?_⟩,
    ⟨fun n => ({q n} : Set ℝ)ᶜ, h.2.1, ?_⟩⟩
  · rw [iUnion_singleton_eq_range, hq.symm]
    exact ⟨example_4_10_6, example_4_13_6⟩
  · rw [h.1]
    exact h.2.2.2

abbrev CountableOperationsCanLeaveBothElementaryClasses := p394_l13

theorem example_6_15 (a b : ℝ) :
    Icc a b = (⋂ n : ℕ, Ioo (a - 1 / ((n : ℝ) + 1)) (b + 1 / ((n : ℝ) + 1))) ∧
    Ioc a b = (⋂ n : ℕ, Ioo a (b + 1 / ((n : ℝ) + 1))) ∧
    IsGδ (Icc a b) ∧ IsGδ (Ioc a b) := by
  have hc := intervalThickenings a b
  have ho : Ioc a b = ⋂ n : ℕ, Ioo a (b + 1 / ((n : ℝ) + 1)) := by
    ext x
    simp only [mem_Ioc, mem_iInter, mem_Ioo]
    constructor
    · rintro ⟨hl, hu⟩ n
      exact ⟨hl, hu.trans_lt (lt_add_of_pos_right _ (by positivity))⟩
    · intro h
      refine ⟨(h 0).1, ?_⟩
      by_contra! hbx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hbx)
      linarith only [hn, (h n).2]
  refine ⟨hc, ho, ?_, ?_⟩
  · rw [hc]
    exact IsGδ.iInter_of_isOpen fun _ => isOpen_Ioo
  · rw [ho]
    exact IsGδ.iInter_of_isOpen fun _ => isOpen_Ioo

abbrev ClosedAndHalfOpenIntervalIntersections := example_6_15

theorem p395_l39 {a b : ℝ} (hab : a < b) :
    ∃ c d : ℕ → ℝ, StrictAnti c ∧ StrictMono d ∧ Tendsto c atTop (𝓝 a) ∧
      Tendsto d atTop (𝓝 b) ∧ (∀ j, c j < d j) ∧ Ioo a b = ⋃ j, Icc (c j) (d j) := by
  obtain ⟨c, d, hc, hd, hci, hdi, hcd, hca, hdb⟩ :=
    exists_seq_strictAnti_strictMono_tendsto hab
  refine ⟨c, d, hc, hd, hca, hdb, fun j => hcd j j, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj, hj'⟩ :=
      ((hca.eventually (eventually_lt_nhds hx.1)).and
        (hdb.eventually (eventually_gt_nhds hx.2))).exists
    exact mem_iUnion.mpr ⟨j, hj.le, hj'.le⟩
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact Icc_subset_Ioo (hci j).1 (hdi j).2 hj

abbrev OpenIntervalByExpandingClosedIntervals := @p395_l39

private theorem openIntervalFSigma {J : Set ℝ} (ho : IsOpen J) (hc : J.OrdConnected) :
    IsFσ J := by
  -- Truncate before taking real endpoints, so components may also be rays or ℝ.
  have he : J = ⋃ n : ℕ, J ∩ Ioo (-(n : ℝ)) n := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact mem_iUnion.mpr ⟨n, hx, abs_lt.mp hn⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hn.1
  rw [he]
  apply IsFσ.iUnion
  intro n
  let I := J ∩ Ioo (-(n : ℝ)) n
  change IsFσ I
  rcases I.eq_empty_or_nonempty with h | h
  · rw [h]
    exact IsFσ.of_isClosed isClosed_empty
  have hl : BddBelow I := ⟨-(n : ℝ), fun _ hx => hx.2.1.le⟩
  have hu : BddAbove I := ⟨(n : ℝ), fun _ hx => hx.2.2.le⟩
  have hi : IsConnected I := ⟨h, (hc.inter ordConnected_Ioo).isPreconnected⟩
  have hI : IsOpen I := ho.inter isOpen_Ioo
  have hi' : I = Ioo (sInf I) (sSup I) := by
    refine Subset.antisymm ?_ (hi.Ioo_csInf_csSup_subset hl hu)
    simpa only [hI.interior_eq, interior_Icc] using
      interior_mono (subset_Icc_csInf_csSup hl hu)
  rw [hi'] at h
  obtain ⟨c, d, _, _, _, _, _, hu'⟩ := p395_l39 (nonempty_Ioo.mp h)
  rw [hi', hu']
  exact IsFσ.iUnion fun _ => IsFσ.of_isClosed isClosed_Icc

theorem p395_l32 {G : Set ℝ} (ho : IsOpen G) : IsFσ G := by
  rcases G.eq_empty_or_nonempty with h | h
  · rw [h]
    exact IsFσ.of_isClosed isClosed_empty
  obtain ⟨C, ⟨_, hc, _, hi, _, he⟩, _⟩ := theorem_4_15 ho h
  haveI : Countable C := hc.to_subtype
  rw [← he, sUnion_eq_iUnion]
  exact IsFσ.iUnion fun J : C => openIntervalFSigma (hi J J.property).2.1 (hi J J.property).2.2

abbrev OpenSetsByCountablyManyClosedPieces := @p395_l32

theorem theorem_6_16 (E : Set ℝ) (h : IsOpen E ∨ IsClosed E) : IsGδ E := by
  rcases h with ho | hc
  · exact ho.isGδ
  · have hg : IsGδ (Eᶜ)ᶜ := p395_l32 hc.isOpen_compl
    rwa [compl_compl] at hg

abbrev OpenAndClosedSetsAreGDelta := theorem_6_16

theorem p396_l23 : Dense RationalPoints ∧ IsMeagre RationalPoints :=
  ⟨Chapter01.theorem_1_15, eventually_residual_irrational⟩

abbrev RationalsDenseButFirstCategory := p396_l23

theorem theorem_6_17 {H : Set ℝ} (hg : IsGδ H) (hd : Dense H) : H ∈ residual ℝ :=
  residual_of_dense_Gδ hg hd

abbrev DenseGDeltaIsResidual := @theorem_6_17

theorem p397_l18 (A : Set ℝ) :
    (IsOpen A ↔ IsClosed Aᶜ) ∧ (IsGδ A → IsFσ Aᶜ) ∧ (IsFσ A → IsGδ Aᶜ) := by
  refine ⟨theorem_4_16 A, ?_, fun h => h⟩
  intro h
  unfold IsFσ
  rwa [compl_compl]

abbrev ComplementExchangesTheLowBorelClasses := p397_l18

theorem theorem_6_20 (A : Set ℝ) : IsGδ A ↔ IsFσ Aᶜ := by
  unfold IsFσ
  rw [compl_compl]

abbrev GDeltaIffComplementFSigma := theorem_6_20

theorem p397_l28 {H : Set ℝ} (hg : IsGδ H) (hd : Dense H) : ¬ H.Countable := by
  intro hc
  exact not_isMeagre_of_mem_residual (theorem_6_17 hg hd)
    (residual_of_dense_Gδ hc.isGδ_compl (hc.dense_compl ℝ))

abbrev DenseGDeltaIsUncountable := @p397_l28

theorem example_6_19 :
    (∀ r : ℕ → ℝ, range r = RationalPoints →
      RationalPoints = (⋃ n, {r n}) ∧ ∀ n, IsClosed ({r n} : Set ℝ)) ∧
    IsFσ RationalPoints ∧ ¬ IsGδ RationalPoints ∧ ¬ IsFσ RationalPointsᶜ := by
  have hc : RationalPoints.Countable := countable_range _
  have hn : ¬ IsGδ RationalPoints := fun h => p397_l28 h p396_l23.1 hc
  refine ⟨?_, hc.isGδ_compl, hn, fun h => hn ((theorem_6_20 _).mpr h)⟩
  intro r hr
  exact ⟨hr.symm.trans (iUnion_singleton_eq_range r).symm, fun _ => isClosed_singleton⟩

abbrev RationalsFSigmaNotGDelta := example_6_19

theorem example_6_21 {a b : ℝ} (hab : a < b) :
    Ioc a b = (⋂ n : ℕ, Ioo a (b + 1 / ((n : ℝ) + 1))) ∧
    Ioc a b = (⋃ n : ℕ, Icc (a + (b - a) / ((n : ℝ) + 1)) b) ∧
    IsGδ (Ioc a b) ∧ IsFσ (Ioc a b) := by
  have hu : Ioc a b = ⋃ n : ℕ, Icc (a + (b - a) / ((n : ℝ) + 1)) b := by
    ext x
    constructor
    · intro hx
      have ht : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, one_mul, mul_zero] using
          (tendsto_const_nhds (x := b - a)).mul
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      obtain ⟨n, hn⟩ := (ht.eventually (eventually_lt_nhds (sub_pos.mpr hx.1))).exists
      exact mem_iUnion.mpr ⟨n, by linarith only [hn], hx.2⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      have hp : 0 < (b - a) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hab) (by positivity)
      exact ⟨(lt_add_of_pos_right _ hp).trans_le hn.1, hn.2⟩
  refine ⟨(example_6_15 a b).2.1, hu, (example_6_15 a b).2.2.2, ?_⟩
  rw [hu]
  exact IsFσ.iUnion fun _ => IsFσ.of_isClosed isClosed_Icc

abbrev HalfOpenIntervalInBothClasses := @example_6_21

theorem theorem_6_22 (E : Set ℝ) (h : IsOpen E ∨ IsClosed E) : IsFσ E ∧ IsGδ E :=
  ⟨h.elim p395_l32 IsFσ.of_isClosed, theorem_6_16 E h⟩

abbrev OpenAndClosedSetsBelongToBothClasses := theorem_6_22

theorem p398_l24 :
    (∀ E : Set ℝ, IsClopen E ↔ E = ∅ ∨ E = univ) ∧
      {E : Set ℝ | IsGδ E ∧ IsFσ E}.Infinite := by
  refine ⟨fun _ => isClopen_iff, ?_⟩
  have hi : (range fun x : ℝ => ({x} : Set ℝ)).Infinite :=
    infinite_range_of_injective singleton_injective
  apply hi.mono
  rintro _ ⟨x, rfl⟩
  exact and_comm.mp (theorem_6_22 {x} (Or.inr isClosed_singleton))

abbrev TwoClopenSetsButInfinitelyManyAmbiguousSets := p398_l24

end Bruckner.ElementaryRealAnalysis.Chapter06

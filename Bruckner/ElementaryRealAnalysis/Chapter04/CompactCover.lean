import Bruckner.ElementaryRealAnalysis.Chapter04.PointExamples
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Bornology.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences

/-! §§4.5.4–4.5.5. The covers in these sections use open intervals, including
rays. On the line these are the nonempty open order-connected sets. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set

noncomputable section

abbrev definition_4_28 (A : Set ℝ) (C : Set (Set ℝ)) : Prop :=
  (∀ U ∈ C, IsOpen U ∧ U.OrdConnected ∧ U.Nonempty) ∧ A ⊆ ⋃₀ C

abbrev OpenIntervalCover := definition_4_28

abbrev HasFiniteIntervalSubcover (A : Set ℝ) (C : Set (Set ℝ)) : Prop :=
  ∃ D ⊆ C, D.Finite ∧ A ⊆ ⋃₀ D

abbrev definition_4_29 (A : Set ℝ) : Prop :=
  ∀ C, OpenIntervalCover A C → HasFiniteIntervalSubcover A C

abbrev HeineBorelProperty := definition_4_29

private theorem finiteCoverOfCompact {A : Set ℝ} (hA : IsCompact A) :
    HeineBorelProperty A := by
  intro C hC
  have hc : A ⊆ ⋃ U ∈ C, U := by rw [← sUnion_eq_biUnion]; exact hC.2
  obtain ⟨D, hD, hf, hd⟩ := hA.elim_finite_subcover_image (b := C)
    (c := fun U => U) (fun U hU => (hC.1 U hU).1) hc
  exact ⟨D, hD, hf, by rw [sUnion_eq_biUnion]; exact hd⟩

theorem example_4_30 {A : Set ℝ} (hA : A.Finite) : HeineBorelProperty A := by
  exact finiteCoverOfCompact hA.isCompact

abbrev FiniteSetsHaveFiniteSubcovers := @example_4_30

private theorem noFiniteBoundedCover {A : Set ℝ} {C : Set (Set ℝ)}
    (ha : ¬ Bornology.IsBounded A) (hc : ∀ U ∈ C, Bornology.IsBounded U) :
    ¬ HasFiniteIntervalSubcover A C := by
  rintro ⟨D, hd, hf, h⟩
  exact ha (((Bornology.isBounded_sUnion hf).mpr fun U hu => hc U (hd hu)).subset h)

private theorem noFiniteCoverAwayFrom {A : Set ℝ} {C : Set (Set ℝ)} {z : ℝ}
    (hz : z ∈ closure A) (hc : ∀ U ∈ C, z ∉ closure U) :
    ¬ HasFiniteIntervalSubcover A C := by
  rintro ⟨D, hd, hf, h⟩
  have hz' := closure_mono h hz
  rw [hf.closure_sUnion] at hz'
  obtain ⟨U, hu, hU⟩ := mem_iUnion₂.mp hz'
  exact hc U (hd hu) hU

private theorem countingUnbounded : ¬ Bornology.IsBounded CountingPoints := by
  intro h
  obtain ⟨b, hb⟩ := h.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt b
  exact (hn.trans (lt_add_of_pos_right _ zero_lt_one)).not_ge
    (hb (show (n : ℝ) + 1 ∈ CountingPoints from ⟨n, rfl⟩))

abbrev CountingIntervalFamily := range fun n : ℕ => Ioo (0 : ℝ) ((n : ℝ) + 1)

theorem example_4_31 :
    OpenIntervalCover CountingPoints CountingIntervalFamily ∧
      ¬ HasFiniteIntervalSubcover CountingPoints CountingIntervalFamily ∧
      ¬ HeineBorelProperty CountingPoints := by
  have hc : OpenIntervalCover CountingPoints CountingIntervalFamily := by
    constructor
    · rintro _ ⟨n, rfl⟩
      exact ⟨isOpen_Ioo, ordConnected_Ioo, nonempty_Ioo.mpr (by positivity)⟩
    · rintro _ ⟨n, rfl⟩
      refine mem_sUnion.mpr ⟨Ioo 0 (((n + 1 : ℕ) : ℝ) + 1), ⟨n + 1, rfl⟩, ?_⟩
      exact ⟨by positivity, by simp only [Nat.cast_add, Nat.cast_one]; linarith⟩
  have hn : ¬ HasFiniteIntervalSubcover CountingPoints CountingIntervalFamily := by
    apply noFiniteBoundedCover countingUnbounded
    rintro _ ⟨n, rfl⟩
    exact Metric.isBounded_Ioo _ _
  exact ⟨hc, hn, fun h => hn (h _ hc)⟩

abbrev CountingNumbersRequireInfinitelyManyIntervals := example_4_31

abbrev ReciprocalCountingPoints := range fun n : ℕ => 1 / ((n : ℝ) + 1)
abbrev ReciprocalIntervalFamily := range fun n : ℕ => Ioo (1 / ((n : ℝ) + 1)) 2

private theorem reciprocalInUnitInterval : ReciprocalCountingPoints ⊆ Ioc (0 : ℝ) 1 := by
  rintro _ ⟨n, rfl⟩
  refine ⟨by positivity, ?_⟩
  simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 from zero_lt_one)
    (show (1 : ℝ) ≤ n + 1 by simp)

private theorem zeroInReciprocalClosure : (0 : ℝ) ∈ closure ReciprocalCountingPoints := by
  apply Real.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, ⟨n, rfl⟩, ?_⟩
  rw [sub_zero, abs_of_pos (show 0 < 1 / ((n : ℝ) + 1) by positivity)]
  exact hn

theorem example_4_32 :
    OpenIntervalCover ReciprocalCountingPoints ReciprocalIntervalFamily ∧
      ¬ HasFiniteIntervalSubcover ReciprocalCountingPoints ReciprocalIntervalFamily ∧
      ¬ HeineBorelProperty ReciprocalCountingPoints := by
  have hc : OpenIntervalCover ReciprocalCountingPoints ReciprocalIntervalFamily := by
    constructor
    · rintro _ ⟨n, rfl⟩
      have h := reciprocalInUnitInterval (show 1 / ((n : ℝ) + 1) ∈ ReciprocalCountingPoints
        from ⟨n, rfl⟩)
      exact ⟨isOpen_Ioo, ordConnected_Ioo, nonempty_Ioo.mpr (by linarith [h.2])⟩
    · intro x hx
      obtain ⟨h0, h1⟩ := reciprocalInUnitInterval hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
      exact mem_sUnion.mpr ⟨Ioo (1 / ((n : ℝ) + 1)) 2, ⟨n, rfl⟩, hn, by linarith⟩
  have hn : ¬ HasFiniteIntervalSubcover ReciprocalCountingPoints ReciprocalIntervalFamily := by
    apply noFiniteCoverAwayFrom zeroInReciprocalClosure
    rintro _ ⟨n, rfl⟩ h
    have hle : 1 / ((n : ℝ) + 1) ≤ 0 :=
      closure_minimal (fun _ hy => hy.1.le :
        Ioo (1 / ((n : ℝ) + 1)) 2 ⊆ Ici (1 / ((n : ℝ) + 1)))
        isClosed_Ici h
    exact (not_le.mpr (by positivity)) hle
  exact ⟨hc, hn, fun h => hn (h _ hc)⟩

abbrev ReciprocalsRequireInfinitelyManyIntervals := example_4_32

theorem p271_l04 :
    IsClosed CountingPoints ∧ ¬ Bornology.IsBounded CountingPoints ∧
      Bornology.IsBounded ReciprocalCountingPoints ∧ ¬ IsClosed ReciprocalCountingPoints := by
  refine ⟨(isClosed_iff_derivedSet_subset _).mpr ?_, countingUnbounded,
    (Metric.isBounded_Ioc 0 1).subset reciprocalInUnitInterval, ?_⟩
  · rw [example_4_6_3]
    exact empty_subset _
  · intro h
    exact lt_irrefl _ (reciprocalInUnitInterval (h.closure_subset zeroInReciprocalClosure)).1

abbrev ClosednessAndBoundednessSeparatelyInsufficient := p271_l04

theorem p271_l13 {A : Set ℝ} (ha : A.Nonempty) (hc : IsClosed A)
    (hb : Bornology.IsBounded A) :
    IsLeast A (sInf A) ∧ IsGreatest A (sSup A) ∧ A ⊆ Icc (sInf A) (sSup A) ∧
      IsOpen (Icc (sInf A) (sSup A) \ A) := by
  have hk := Metric.isCompact_of_isClosed_isBounded hc hb
  have hl := hk.sInf_mem ha
  have hr := hk.sSup_mem ha
  refine ⟨hk.isLeast_sInf ha, hk.isGreatest_sSup ha, hb.subset_Icc_sInf_sSup, ?_⟩
  have heq : Icc (sInf A) (sSup A) \ A = Ioo (sInf A) (sSup A) \ A := by
    ext x
    constructor
    · rintro ⟨⟨hx, hy⟩, hn⟩
      exact ⟨⟨hx.lt_of_ne (fun e => hn (e ▸ hl)), hy.lt_of_ne (fun e => hn (e.symm ▸ hr))⟩, hn⟩
    · exact fun h => ⟨Ioo_subset_Icc_self h.1, h.2⟩
  rw [heq]
  exact isOpen_Ioo.sdiff hc

abbrev OpenGapsOfClosedBoundedHull := @p271_l13

theorem p271_l15 {A : Set ℝ} {C : Set (Set ℝ)} (ha : A.Nonempty) (hc : IsClosed A)
    (hb : Bornology.IsBounded A) (hC : OpenIntervalCover A C) :
    let V := Icc (sInf A) (sSup A) \ A
    ∀ x ∈ Icc (sInf A) (sSup A), ∃ δ : ℝ, 0 < δ ∧
      ((x ∈ A ∧ ∃ U ∈ C, Ioo (x - δ) (x + δ) ⊆ U) ∨
        (x ∈ V ∧ Ioo (x - δ) (x + δ) ⊆ V)) := by
  intro V x hx
  by_cases h : x ∈ A
  · obtain ⟨U, hu, hxU⟩ := mem_sUnion.mp (hC.2 h)
    have hi : x ∈ interior U := by rw [(hC.1 U hu).1.interior_eq]; exact hxU
    obtain ⟨δ, hδ, hsub⟩ := (definition_4_1 _ _).mp hi
    exact ⟨δ, hδ, Or.inl ⟨h, U, hu, hsub⟩⟩
  · have ho : IsOpen V := (p271_l13 ha hc hb).2.2.2
    have hi : x ∈ interior V := by rw [ho.interior_eq]; exact ⟨hx, h⟩
    obtain ⟨δ, hδ, hsub⟩ := (definition_4_1 _ _).mp hi
    exact ⟨δ, hδ, Or.inr ⟨⟨hx, h⟩, hsub⟩⟩

abbrev TwoTypesOfHullNeighborhoods := @p271_l15

abbrev SymmetricCountingIntervals :=
  range fun n : ℕ => Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)

theorem p272_l32 :
    OpenIntervalCover (Set.univ : Set ℝ) SymmetricCountingIntervals ∧
      ∀ A : Set ℝ, ¬ Bornology.IsBounded A → ¬ HasFiniteIntervalSubcover A SymmetricCountingIntervals := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨isOpen_Ioo, ordConnected_Ioo, nonempty_Ioo.mpr (neg_lt_self (by positivity))⟩
  · intro x _
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact mem_sUnion.mpr ⟨Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), ⟨n, rfl⟩,
      abs_lt.mp (hn.trans (lt_add_of_pos_right _ zero_lt_one))⟩
  · intro A ha
    apply noFiniteBoundedCover ha
    rintro _ ⟨n, rfl⟩
    exact Metric.isBounded_Ioo _ _

abbrev ExpandingIntervalsDetectUnboundedSets := p272_l32

abbrev PuncturedRayFamily (z : ℝ) :=
  (range fun n : ℕ => Iio (z - 1 / ((n : ℝ) + 1))) ∪
    (range fun n : ℕ => Ioi (z + 1 / ((n : ℝ) + 1)))

theorem p272_l39 (z : ℝ) :
    OpenIntervalCover {z}ᶜ (PuncturedRayFamily z) ∧
      ∀ A : Set ℝ, z ∈ derivedSet A → ¬ HasFiniteIntervalSubcover A (PuncturedRayFamily z) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨isOpen_Iio, ordConnected_Iio, nonempty_Iio⟩
    · exact ⟨isOpen_Ioi, ordConnected_Ioi, nonempty_Ioi⟩
  · intro x hx
    rcases lt_or_gt_of_ne (show x ≠ z from hx) with h | h
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact mem_sUnion.mpr ⟨Iio (z - 1 / ((n : ℝ) + 1)), Or.inl ⟨n, rfl⟩,
        mem_Iio.mpr (by linarith)⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact mem_sUnion.mpr ⟨Ioi (z + 1 / ((n : ℝ) + 1)), Or.inr ⟨n, rfl⟩,
        mem_Ioi.mpr (by linarith)⟩
  · intro A hz
    apply noFiniteCoverAwayFrom (derivedSet_subset_closure A hz)
    rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · rw [closure_Iio, mem_Iic]
      exact not_le.mpr (sub_lt_self z (by positivity))
    · rw [closure_Ioi, mem_Ici]
      exact not_le.mpr (lt_add_of_pos_right z (by positivity))

abbrev OppositeRaysDetectMissingLimitPoints := p272_l39

theorem theorem_4_33 (A : Set ℝ) :
    HeineBorelProperty A ↔ IsClosed A ∧ Bornology.IsBounded A := by
  constructor
  · intro h
    constructor
    · apply (isClosed_iff_derivedSet_subset A).mpr
      intro z hz
      by_contra hn
      have hsub : A ⊆ {z}ᶜ := by
        intro x hx
        exact fun h => hn ((show x = z from h) ▸ hx)
      obtain ⟨hc, hf⟩ := p272_l39 z
      exact hf A hz (h _ ⟨hc.1, hsub.trans hc.2⟩)
    · by_contra hn
      obtain ⟨hc, hf⟩ := p272_l32
      exact hf A hn (h _ ⟨hc.1, (subset_univ _).trans hc.2⟩)
  · exact fun h => finiteCoverOfCompact (Metric.isCompact_iff_isClosed_bounded.mpr h)

abbrev HeineBorelForRealIntervalCovers := theorem_4_33

abbrev definition_4_34 (E : Set ℝ) := IsCompact E
abbrev CompactRealSet := definition_4_34

theorem p274_l10 (E : Set ℝ) :
    (CompactRealSet E ↔ IsClosed E ∧ Bornology.IsBounded E) ∧
    (CompactRealSet E ↔ IsSeqCompact E) ∧ (CompactRealSet E ↔ HeineBorelProperty E) := by
  exact ⟨Metric.isCompact_iff_isClosed_bounded, isCompact_iff_isSeqCompact,
    Metric.isCompact_iff_isClosed_bounded.trans (theorem_4_33 E).symm⟩

abbrev ThreeRealCompactnessTests := p274_l10

/-- The punctured interval as an ambient metric space is bounded and closed
in itself; its missing endpoint still prevents compactness. -/
theorem p274_l13 :
    let X := Ioc (0 : ℝ) 1
    IsClosed (Set.univ : Set X) ∧ Bornology.IsBounded (Set.univ : Set X) ∧
      ¬ IsCompact (Set.univ : Set X) ∧ ¬ IsSeqCompact (Set.univ : Set X) := by
  dsimp only
  have hn : ¬ IsCompact (Set.univ : Set (Ioc (0 : ℝ) 1)) := by
    rw [← isCompact_iff_isCompact_univ]
    intro hk
    exact (not_le.mpr zero_lt_one) (isClosed_Ioc_iff.mp hk.isClosed)
  refine ⟨isClosed_univ, ?_, hn, fun h => hn h.isCompact⟩
  rw [← Bornology.isBounded_image_subtype_val, image_univ, Subtype.range_coe]
  exact Metric.isBounded_Ioc _ _

abbrev BoundedClosedSpaceWithoutCompactness := p274_l13

end

end Bruckner.ElementaryRealAnalysis.Chapter04

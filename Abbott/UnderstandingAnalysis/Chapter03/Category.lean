import Abbott.UnderstandingAnalysis.Chapter03.OpenClosed
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Order.IntermediateValue

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

def FSigma (A : Set ℝ) : Prop := IsGδ Aᶜ

theorem RationalComplement : RationalPointsᶜ = {x : ℝ | Irrational x} := rfl

theorem RationalMeagre : IsMeagre RationalPoints := by
  rw [RationalPoints,show range ((↑) : ℚ → ℝ) = ⋃ q : ℚ, {(q:ℝ)} by ext; simp]
  exact isMeagre_iUnion fun q => IsNowhereDense.isMeagre
    (isClosed_singleton.isNowhereDense_iff.2
      (interior_eq_empty_iff_dense_compl.2 (dense_compl_singleton _)))

theorem definition_3_5_1 (A : Set ℝ) : (FSigma A ↔ ∃ f : ℕ → Set ℝ, (∀ n, IsClosed (f n)) ∧ A = ⋃ n, f n) ∧
    (IsGδ A ↔ ∃ f : ℕ → Set ℝ, (∀ n, IsOpen (f n)) ∧ A = ⋂ n, f n) := by
  refine ⟨?_,isGδ_iff_eq_iInter_nat⟩
  rw [FSigma,isGδ_iff_eq_iInter_nat]
  constructor
  · rintro ⟨f,h,he⟩
    refine ⟨fun n => (f n)ᶜ,fun n => (h n).isClosed_compl,?_⟩
    rw [← compl_iInter,← he,compl_compl]
  · rintro ⟨f,h,rfl⟩
    exact ⟨fun n => (f n)ᶜ,fun n => (h n).isOpen_compl,compl_iUnion f⟩
abbrev CountableClosedAndOpenFamilies := @definition_3_5_1

theorem exercise_3_5_1 (A : Set ℝ) : IsGδ A ↔ FSigma Aᶜ := by simp [FSigma]
abbrev SigmaDeltaDuality := @exercise_3_5_1

theorem exercise_3_5_2_a {ι : Type*} [Countable ι] (A : ι → Set ℝ) (h : ∀ i, FSigma (A i)) :
    FSigma (⋃ i, A i) := by rw [FSigma,compl_iUnion]; exact IsGδ.iInter h
abbrev SigmaCountableUnion := @exercise_3_5_2_a

theorem exercise_3_5_2_b {ι : Type*} [Finite ι] (A : ι → Set ℝ) (h : ∀ i, FSigma (A i)) :
    FSigma (⋂ i, A i) := by rw [FSigma,compl_iInter]; exact IsGδ.iUnion h
abbrev SigmaFiniteIntersection := @exercise_3_5_2_b

theorem exercise_3_5_2_c {ι : Type*} [Finite ι] (A : ι → Set ℝ) (h : ∀ i, IsGδ (A i)) :
    IsGδ (⋃ i, A i) := IsGδ.iUnion h
abbrev DeltaFiniteUnion := @exercise_3_5_2_c

theorem exercise_3_5_2_d {ι : Type*} [Countable ι] (A : ι → Set ℝ) (h : ∀ i, IsGδ (A i)) :
    IsGδ (⋂ i, A i) := IsGδ.iInter h
abbrev DeltaCountableIntersection := @exercise_3_5_2_d

theorem exercise_3_2_15_a (a b : ℝ) : IsGδ (Icc a b) := isClosed_Icc.isGδ
abbrev ClosedIntervalDelta := @exercise_3_2_15_a

theorem exercise_3_2_15_b (a b : ℝ) : IsGδ (Ioc a b) ∧ FSigma (Ioc a b) := by
  change IsGδ (Ioi a ∩ Iic b) ∧ IsGδ (Ioi a ∩ Iic b)ᶜ
  rw [compl_inter]
  exact ⟨isOpen_Ioi.isGδ.inter isClosed_Iic.isGδ,
    isOpen_Ioi.isClosed_compl.isGδ.union isClosed_Iic.isOpen_compl.isGδ⟩
abbrev HalfOpenIntervalBoth := @exercise_3_2_15_b

theorem exercise_3_2_15_c : FSigma RationalPoints ∧ IsGδ {x : ℝ | Irrational x} := by
  have h : FSigma RationalPoints := by
    rw [FSigma,RationalPoints,show range ((↑) : ℚ → ℝ) = ⋃ q : ℚ, {(q:ℝ)} by ext; simp,compl_iUnion]
    exact IsGδ.iInter fun _ => isClosed_singleton.isOpen_compl.isGδ
  exact ⟨h,h⟩
abbrev RationalSigmaIrrationalDelta := @exercise_3_2_15_c

theorem exercise_3_5_3_a (a b : ℝ) : IsGδ (Icc a b) := exercise_3_2_15_a a b
abbrev ClosedIntervalDeltaAgain := @exercise_3_5_3_a

theorem exercise_3_5_3_b (a b : ℝ) : IsGδ (Ioc a b) ∧ FSigma (Ioc a b) := exercise_3_2_15_b a b
abbrev HalfOpenIntervalAgain := @exercise_3_5_3_b

theorem exercise_3_5_3_c : FSigma RationalPoints ∧ IsGδ {x : ℝ | Irrational x} := exercise_3_2_15_c
abbrev RationalIrrationalAgain := @exercise_3_5_3_c

theorem theorem_3_5_2 (G : ℕ → Set ℝ) (ho : ∀ n, IsOpen (G n)) (hd : ∀ n, Dense (G n)) :
    (⋂ n, G n).Nonempty := (dense_iInter_of_isOpen ho hd).nonempty
abbrev DenseOpenIntersection := @theorem_3_5_2

theorem exercise_3_5_6 : ¬ FSigma {x : ℝ | Irrational x} ∧ ¬ IsGδ RationalPoints := by
  have h : ¬ IsGδ RationalPoints := fun hg =>
    not_isMeagre_of_isGδ_of_dense hg Rat.denseRange_cast RationalMeagre
  exact ⟨fun hf => h ((exercise_3_5_1 _).2 hf),h⟩
abbrev IrrationalsNotSigma := @exercise_3_5_6

theorem theorem_P120L026 (A : Set ℝ) : Dense A ↔ closure A = univ := dense_iff_closure_eq
abbrev DenseClosure := @theorem_P120L026

theorem definition_3_5_3 (A : Set ℝ) : IsNowhereDense A ↔ interior (closure A) = ∅ := Iff.rfl
abbrev NowhereDenseInterior := @definition_3_5_3

theorem exercise_3_5_8 (A : Set ℝ) : IsNowhereDense A ↔ Dense (closure A)ᶜ := interior_eq_empty_iff_dense_compl
abbrev DenseOutsideClosure := @exercise_3_5_8

theorem exercise_3_5_9_c : Dense {x : ℝ | Irrational x} := dense_irrational
abbrev IrrationalsDense := @exercise_3_5_9_c

theorem theorem_P121L032 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] :
    ¬ IsMeagre (univ : Set X) := not_isMeagre_of_isOpen isOpen_univ univ_nonempty
abbrev CompleteMetricBaire := @theorem_P121L032

theorem theorem_3_5_4 (E : ℕ → Set ℝ) (h : ∀ n, IsNowhereDense (E n)) : (⋃ n, E n) ≠ univ := by
  intro he
  exact theorem_P121L032 (X := ℝ) (he ▸ isMeagre_iUnion fun n => (h n).isMeagre)
abbrev BaireCategory := @theorem_3_5_4

theorem exercise_3_5_5 (E : ℕ → Set ℝ) (hc : ∀ n, IsClosed (E n)) (hi : ∀ n, interior (E n) = ∅) :
    (⋃ n, E n) ≠ univ := theorem_3_5_4 E fun n => (hc n).isNowhereDense_iff.2 (hi n)
abbrev ClosedThinCoverImpossible := @exercise_3_5_5

theorem exercise_3_5_10 (E : ℕ → Set ℝ) (h : ∀ n, IsNowhereDense (E n)) : (⋃ n, E n) ≠ univ := by
  intro he
  apply exercise_3_5_5 (fun n => closure (E n)) (fun _ => isClosed_closure) h
  exact eq_univ_of_forall fun x => iUnion_mono (fun n => subset_closure (s := E n))
    (show x ∈ ⋃ n, E n by rw [he]; trivial)
abbrev BaireViaClosures := @exercise_3_5_10

theorem definition_P121L016 (A : Set ℝ) : IsMeagre A ↔ ∃ S : Set (Set ℝ), (∀ t ∈ S, IsNowhereDense t) ∧
    S.Countable ∧ A ⊆ ⋃₀ S := isMeagre_iff_countable_union_isNowhereDense
abbrev MeagreCoverCharacterization := @definition_P121L016

theorem exercise_3_4_7_a : IsTotallyDisconnected RationalPoints := by
  apply isTotallyDisconnected_iff_lt.2
  intro x _ y _ h
  obtain ⟨z,hz,hi⟩ := dense_irrational.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr h)
  exact ⟨z,hi,hz⟩
abbrev RationalTotalDisconnection := @exercise_3_4_7_a

theorem exercise_3_4_7_b : IsTotallyDisconnected {x : ℝ | Irrational x} := by
  apply isTotallyDisconnected_iff_lt.2
  intro x _ y _ h
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  exact ⟨q,fun hi => hi ⟨q,rfl⟩,hq,hq'⟩
abbrev IrrationalTotalDisconnection := @exercise_3_4_7_b

end Abbott.UnderstandingAnalysis.Chapter03

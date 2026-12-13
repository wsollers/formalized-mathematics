import Abbott.UnderstandingAnalysis.Chapter07.Spikes
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannExamplesCriterion
import Abbott.UnderstandingAnalysis.Chapter03.TopologyDetails

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

open Bruckner.ElementaryRealAnalysis.Chapter06
open Bruckner.ElementaryRealAnalysis.Chapter05 (RealCharacteristic)
variable {S : Set ℝ}
theorem charBound (S : Set ℝ) (x : ℝ) : |RealCharacteristic S x| ≤ 1 := by
  by_cases h : x ∈ S <;> simp [RealCharacteristic,Bruckner.ElementaryRealAnalysis.Chapter05.p318_l29,h]
theorem charRI (h : volume (closure S) = 0) (r : a < b) :
    HasRiemannIntegral (RealCharacteristic S) a b 0 := by
  have k (z : ℝ) (hz : z ∉ closure S) : RealCharacteristic S z = 0 :=
    indicator_of_notMem (fun w => hz (subset_closure w)) _
  exact (riemannIntegral_iff (sparseRI r isClosed_closure h ⟨1,fun y _ => charBound S y⟩ k)).mpr
    (nullSupport h k a b).symm

theorem example_7_3_3 : ¬ RiemannIntegrable (RealCharacteristic RationalPoints) 0 1 :=
  exercise_8_6_1 zero_lt_one
abbrev DirichletObstruction := @example_7_3_3

theorem exercise_7_3_3 : HasRiemannIntegral (RealCharacteristic (range (fun n : ℕ => 1/(n+1:ℝ)))) 0 1 0 := by
  apply charRI _ zero_lt_one
  apply measure_mono_null (closure_minimal (subset_insert _ _)
    tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range.isClosed)
  exact ((countable_range _).insert _).measure_zero _
abbrev ReciprocalSpikes := @exercise_7_3_3

theorem exercise_7_3_7_b : RiemannIntegrable (fun _ => 0) 0 1 ∧ RationalPoints.Countable ∧
    (∀ z ∉ RationalPoints, RealCharacteristic RationalPoints z = 0) ∧
    ¬ RiemannIntegrable (RealCharacteristic RationalPoints) 0 1 :=
  ⟨theorem_7_2_9 zero_lt_one continuousOn_const,countable_range _,fun _ h => indicator_of_notMem h _,example_7_3_3⟩
abbrev CountableChange := @exercise_7_3_7_b

theorem exercise_7_3_9_a (r : a < b) (h : GloballyBoundedOn f (Icc a b))
    (k : HasSmallFiniteCovers (Chapter06.badSet f (Icc a b))) : RiemannIntegrable f a b :=
  (theorem_7_6_5 r h).mpr ((definition_6_30_iff _).mp (smallFiniteCovers_null k))
abbrev ContentCriterion := @exercise_7_3_9_a

theorem exercise_7_3_9_b (h : S.Finite) : HasSmallFiniteCovers S :=
  smallFiniteCovers_of_compact h.isCompact ((definition_6_30_iff _).mpr (h.countable.measure_zero _))
abbrev FiniteContent := @exercise_7_3_9_b

theorem exercise_7_3_9_c : HasSmallFiniteCovers cantorSet :=
  p408_l18.mp ((definition_6_30_iff _).mpr Chapter03.theorem_P098L102)
abbrev CantorContent := @exercise_7_3_9_c

theorem exercise_7_3_9_d : HasRiemannIntegral (RealCharacteristic cantorSet) 0 1 0 :=
  charRI (by rw [isClosed_cantorSet.closure_eq]; exact Chapter03.theorem_P098L102) zero_lt_one
abbrev CantorIntegral := @exercise_7_3_9_d

theorem exercise_7_6_2_a (x : ℝ) : ContinuousAt (RealCharacteristic cantorSet) x ↔ x ∉ cantorSet := by
  constructor
  · intro h hx
    have k : cantorSet ∈ 𝓝 x := by
      have w : RealCharacteristic cantorSet x = 1 := indicator_of_mem hx _
      filter_upwards [h.eventually (lt_mem_nhds (by rw [w]; norm_num : 0 < RealCharacteristic cantorSet x))] with z hz
      by_contra e
      exact hz.ne (indicator_of_notMem e _).symm
    obtain ⟨u,v,⟨t,hv⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp k
    have d := measure_mono_null s Chapter03.theorem_P098L102
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at d
    linarith
  intro hx
  exact continuousAt_const.congr ((isClosed_cantorSet.isOpen_compl.eventually_mem hx).mono
    (fun z hz => (show RealCharacteristic cantorSet z = 0 from indicator_of_notMem hz _).symm))
abbrev CantorJumps := @exercise_7_6_2_a

theorem exercise_7_6_2_b : RiemannIntegrable (RealCharacteristic cantorSet) 0 1 := ⟨_,exercise_7_3_9_d⟩
abbrev CantorIntegrable := @exercise_7_6_2_b

theorem definition_7_6_1 (S : Set ℝ) : IsNullSet S ↔ volume S = 0 := definition_6_30_iff _
abbrev NullCover := @definition_7_6_1

theorem example_7_6_2 (h : S.Finite) : volume S = 0 := h.countable.measure_zero _
abbrev FiniteNull := @example_7_6_2

theorem exercise_7_6_3 (h : S.Countable) : volume S = 0 := h.measure_zero _
abbrev CountableNull := @exercise_7_6_3

theorem exercise_7_6_4 : volume cantorSet = 0 := Chapter03.theorem_P098L102
abbrev CantorNull := @exercise_7_6_4

theorem exercise_7_6_5 {T : Set ℝ} (h : volume S = 0) (k : volume T = 0) {U : ℕ → Set ℝ}
    (w : ∀ i, volume (U i) = 0) : volume (S ∪ T) = 0 ∧ volume (⋃ i, U i) = 0 :=
  ⟨measure_union_null h k,measure_iUnion_null w⟩
abbrev UnionNull := @exercise_7_6_5

theorem theorem_P256L043 : (∫ z in (0:ℝ)..1, RealCharacteristic RationalPoints z) = 0 :=
  nullSupport (exercise_7_6_3 (S := RationalPoints) (countable_range _))
    (fun _ h => indicator_of_notMem h _) 0 1
abbrev LebesgueDirichlet := @theorem_P256L043

end Abbott.UnderstandingAnalysis.Chapter07

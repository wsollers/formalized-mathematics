import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Extension

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {A B : Set (R n)}

local notation "I" => definition_11_4
local notation "E" => definition_11_4_elementary
local notation "Box" => helper_box

open scoped ENNReal symmDiff
variable {m : OuterMeasure (R n)} {C D : Set (R n)}

local notation "d" => definition_11_9
local notation "MF" => definition_11_9_finite
local notation "Meas" => definition_11_9_measurable

variable [NeZero n] {μ : Set (R n) → ℝ≥0∞}
local notation "Reg" => definition_11_5
local notation "M" => definition_11_7

variable (h : Reg n μ) (f : ∀ A ∈ E n, μ A ≠ ∞)
local notation "O" => M h f

open TopologicalSpace MeasurableSpace

theorem helper_open_boxes (a : IsOpen A) :
    ∃ t : Set (Set (R n)), t ⊆ {B | B ∈ I n ∧ IsOpen B} ∧ t.Countable ∧ A = ⋃ B ∈ t, B := by
  apply IsTopologicalBasis.exists_countable_biUnion_of_isOpen _ a
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.2)
  intro x U hx p
  obtain ⟨ε,l,u⟩ := Metric.isOpen_iff.mp p x hx
  refine ⟨Metric.ball x ε,⟨?_,Metric.isOpen_ball⟩,Metric.mem_ball_self l,u⟩
  rw [ball_pi x l]
  refine ⟨fun i => Metric.ball (x i) ε,fun i => ?_,rfl⟩
  dsimp only; rw [Real.ball_eq_Ioo]
  exact ⟨bddBelow_Ioo,bddAbove_Ioo,ordConnected_Ioo⟩
noncomputable abbrev CountableOpenBoxCover := @helper_open_boxes

theorem helper_box_generate : (inferInstance : MeasurableSpace (R n)) = MeasurableSpace.generateFrom (I n) := by
  apply le_antisymm
  · rw [show (inferInstance : MeasurableSpace (R n)) = borel (R n) from BorelSpace.measurable_eq]
    apply MeasurableSpace.generateFrom_le
    intro S s
    obtain ⟨t,b,c,rfl⟩ := helper_open_boxes (show IsOpen S from s)
    exact MeasurableSet.biUnion c fun T ht => GenerateMeasurable.basic _ (b ht).1
  apply MeasurableSpace.generateFrom_le
  intro S s
  exact helper_elementary_measurable (subset_supClosure s)
noncomputable abbrev IntervalsGenerateBorel := @helper_box_generate

theorem helper_borel_le : (inferInstance : MeasurableSpace (R n)) ≤ (O).caratheodory := by
  rw [helper_box_generate]
  exact MeasurableSpace.generateFrom_le fun _ s => helper_elementary_split h f (subset_supClosure s)
noncomputable abbrev BorelSetsSplitOuterContent := @helper_borel_le

theorem remarks_11_11 (a : IsOpen A ∨ IsClosed A) : Meas O A :=
  (helper_measurable_iff h f).mpr (helper_borel_le h f A
    (a.elim IsOpen.measurableSet IsClosed.measurableSet))
noncomputable abbrev OpenClosedMeasurable := @remarks_11_11

theorem helper_borel_outer (A : Set (R n)) : (O).toMeasure (helper_borel_le h f) A = O A := by
  refine le_antisymm ?_ (le_toMeasure_apply _ _ _)
  rw [definition_11_7_inf]
  refine le_iInf fun t => le_iInf fun u => le_iInf fun v => ?_
  refine (measure_mono v).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => ?_))
  rw [toMeasure_apply _ _ (u i).2.measurableSet,theorem_11_8 h f (u i).1]
noncomputable abbrev BorelRestrictionOuterValues := @helper_borel_outer

theorem remarks_11_11_volume (A : Set (R n)) : helper_lebesgue_outer n A = volume A := by
  let a := example_11_6 n
  let b := fun S => helper_elementary_finite (n := n) (A := S) volume
  let ν := (M a b).toMeasure (helper_borel_le a b)
  have e (S : Set (R n)) (s : S ∈ E n) : volume S = ν S :=
    ((helper_borel_outer a b S).trans (theorem_11_8 a b s)).symm
  have u : (⋃ i, helper_cube n i) = univ := by
    simpa using (helper_cube_cover (univ : Set (R n))).symm
  have l : volume = ν := by
    apply Measure.ext_of_generateFrom_of_iUnion (I n) (helper_cube n) helper_box_generate
      (helper_box_semiring n).isPiSystem u
    · exact fun i => ⟨_,fun _ => ⟨bddBelow_Icc,bddAbove_Icc,ordConnected_Icc⟩,rfl⟩
    · exact fun i => helper_elementary_finite _ (helper_cube_mem i)
    exact fun S s => e S (subset_supClosure s)
  exact (helper_borel_outer a b A).symm.trans (congrArg (fun m : Measure (R n) => m A) l.symm)
noncomputable abbrev LebesgueExtensionIsVolume := @remarks_11_11_volume

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11

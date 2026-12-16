import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.OuterRegular
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.PerfectSets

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

theorem remarks_11_11_c :
    definition_11_1_sigma {S : Set (R n) | MeasurableSet S} ∧
    (∀ C : Set (Set (R n)), definition_11_1_sigma C → (∀ S, IsOpen S → S ∈ C) →
      ∀ S, MeasurableSet S → S ∈ C) ∧
    ∀ S, MeasurableSet S → Meas O S := by
  refine ⟨⟨by
    intro U V a b
    change MeasurableSet U at a
    change MeasurableSet V at b
    exact ⟨a.union b,a.diff b⟩,
    fun s p => MeasurableSet.iUnion (f := s) (fun i => show MeasurableSet (s i) from p i)⟩,?_,fun S s =>
      (helper_measurable_iff h f).mpr (helper_borel_le h f S s)⟩
  intro C r a S orig
  have s : MeasurableSet[borel (R n)] S := by
    rw [← (show (inferInstance : MeasurableSpace (R n)) = borel (R n) from BorelSpace.measurable_eq)]
    exact orig
  clear orig
  change MeasurableSpace.GenerateMeasurable {T | IsOpen T} S at s
  induction s with
  | basic U t => exact a U t
  | empty => exact a _ isOpen_empty
  | compl T _ t => simpa only [Set.compl_eq_univ_sdiff] using (r.1 (a _ isOpen_univ) t).2
  | iUnion t _ l => exact r.2 t l
noncomputable abbrev BorelRing := @remarks_11_11_c

theorem remarks_11_11_null_variation :
    (volume : Measure ℝ) {0} = 0 ∧ Measure.dirac (0:ℝ) {0} = 1 := by simp
noncomputable abbrev NullityDependsOnMeasure := @remarks_11_11_null_variation

open Chapter02

theorem remarks_11_11_stages (j : ℕ) :
    volume (definition_2_44_stage j) = ENNReal.ofReal (2/3) ^ j := by
  unfold definition_2_44_stage
  induction j with
  | zero => simp
  | succ j ih =>
    have c := isCompact_Icc.of_isClosed_subset (isClosed_preCantorSet j)
      preCantorSet_subset_unitInterval
    have b : Disjoint ((fun x : ℝ => x/3) '' preCantorSet j)
        ((fun x : ℝ => (2+x)/3) '' preCantorSet j) := by
      rw [disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
      linarith [(preCantorSet_subset_unitInterval hx).2,(preCantorSet_subset_unitInterval hy).1]
    have e := helper_volume_cantor_affine (preCantorSet j) 0
    simp only [zero_add] at e
    rw [preCantorSet_succ,measure_union b (c.image (by fun_prop)).measurableSet,e,
      helper_volume_cantor_affine,ih,← add_mul,← ENNReal.ofReal_add (by norm_num)
        (by norm_num),pow_succ']
    norm_num
noncomputable abbrev CantorStageVolumes := @remarks_11_11_stages

theorem remarks_11_11_f :
    (∀ S : Set ℝ, S.Countable → volume S = 0) ∧
    definition_2_4_uncountable definition_2_44 ∧ definition_2_18h definition_2_44 ∧
      volume definition_2_44 = 0 :=
  ⟨fun _ c => c.measure_zero _,cantor_uncountable,cantor_perfect,cantor_measure_zero⟩
noncomputable abbrev CantorNullity := @remarks_11_11_f

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11

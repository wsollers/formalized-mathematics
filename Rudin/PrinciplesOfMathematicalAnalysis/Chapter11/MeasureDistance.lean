import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Outer
import Mathlib.Topology.EMetricSpace.Basic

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

def definition_11_9 (m : OuterMeasure (R n)) (A B : Set (R n)) := m (A ∆ B)
noncomputable abbrev MeasureDistance := @definition_11_9
local notation "d" => definition_11_9

def definition_11_9_finite (m : OuterMeasure (R n)) (A : Set (R n)) :=
  ∃ s : ℕ → Set (R n), (∀ i, s i ∈ E n) ∧ Tendsto (fun i => d m A (s i)) atTop (𝓝 0)
noncomputable abbrev FinitelyMeasurable := @definition_11_9_finite
local notation "MF" => definition_11_9_finite

def definition_11_9_measurable (m : OuterMeasure (R n)) (A : Set (R n)) :=
  ∃ s : ℕ → Set (R n), (∀ i, MF m (s i)) ∧ A = ⋃ i, s i
noncomputable abbrev CountableMeasurability := @definition_11_9_measurable

theorem theorem_11_10_symm (A B C D : Set (R n)) :
    A ∆ B = B ∆ A ∧ A ∆ A = ∅ ∧ A ∆ C ⊆ A ∆ B ∪ B ∆ C ∧
    ((A ∪ C) ∆ (B ∪ D)) ⊆ A ∆ B ∪ C ∆ D ∧
    ((A ∩ C) ∆ (B ∩ D)) ⊆ A ∆ B ∪ C ∆ D ∧
    ((A \ C) ∆ (B \ D)) ⊆ A ∆ B ∪ C ∆ D := by
  refine ⟨symmDiff_comm _ _,symmDiff_self _,symmDiff_triangle A B C,?_,?_,?_⟩ <;> grind
noncomputable abbrev SymmetricDifferenceBounds := @theorem_11_10_symm

theorem helper_distance_triangle (m : OuterMeasure (R n)) (A B C : Set (R n)) :
    d m A C ≤ d m A B + d m B C :=
  (measure_mono (show A ∆ C ⊆ A ∆ B ∪ B ∆ C from symmDiff_triangle A B C)).trans
    (measure_union_le _ _)
noncomputable abbrev OuterTriangle := @helper_distance_triangle

theorem theorem_11_10_distance (m : OuterMeasure (R n)) (A B C D : Set (R n)) :
    d m A B = d m B A ∧ d m A A = 0 ∧ d m A C ≤ d m A B + d m B C ∧
    d m (A ∪ C) (B ∪ D) ≤ d m A B + d m C D ∧
    d m (A ∩ C) (B ∩ D) ≤ d m A B + d m C D ∧
    d m (A \ C) (B \ D) ≤ d m A B + d m C D := by
  obtain ⟨e,l,_,u,v,w⟩ := theorem_11_10_symm A B C D
  exact ⟨congrArg m e,by simp [definition_11_9,l],helper_distance_triangle m A B C,
    (measure_mono u).trans (measure_union_le _ _),(measure_mono v).trans (measure_union_le _ _),
    (measure_mono w).trans (measure_union_le _ _)⟩
noncomputable abbrev MeasureDistanceBounds := @theorem_11_10_distance

def helper_distance_space (m : OuterMeasure (R n)) : PseudoEMetricSpace (Set (R n)) where
  edist := d m
  edist_self := fun x => (theorem_11_10_distance m x x x x).2.1
  edist_comm := fun x y => (theorem_11_10_distance m x y x y).1
  edist_triangle := helper_distance_triangle m
noncomputable abbrev OuterPseudometric := @helper_distance_space

theorem theorem_11_10_quotient (m : OuterMeasure (R n)) (A B : Set (R n)) :
    letI := helper_distance_space m
    (SeparationQuotient.mk A = SeparationQuotient.mk B ↔ d m A B = 0) ∧
    (MF m A ↔ SeparationQuotient.mk A ∈ closure (SeparationQuotient.mk '' E n)) := by
  letI := helper_distance_space m
  constructor
  · rw [← edist_eq_zero,SeparationQuotient.edist_mk]
    rfl
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨s,h,t⟩
    refine ⟨fun i => SeparationQuotient.mk (s i),fun i => mem_image_of_mem _ (h i),?_⟩
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [SeparationQuotient.edist_mk,edist_comm _ A] using
      (show Tendsto (fun i => edist A (s i)) atTop (𝓝 0) from t)
  rintro ⟨s,h,t⟩
  choose a p q using h
  refine ⟨a,p,?_⟩
  rw [tendsto_iff_edist_tendsto_0] at t
  simp_rw [← q,SeparationQuotient.edist_mk,edist_comm _ A] at t
  exact t
noncomputable abbrev MeasureMetricQuotient := @theorem_11_10_quotient

theorem theorem_11_10_reverse (m : OuterMeasure (R n)) (A B : Set (R n)) :
    m A - m B ≤ d m A B ∧ m B - m A ≤ d m A B := by
  have e (U V : Set (R n)) : m U - m V ≤ d m U V := by
    apply tsub_le_iff_right.mpr
    simpa [definition_11_9,Set.symmDiff_def] using helper_distance_triangle m U V ∅
  exact ⟨e A B,by rw [(theorem_11_10_distance m A B A B).1]; exact e B A⟩
noncomputable abbrev OuterContentDifference := @theorem_11_10_reverse

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11

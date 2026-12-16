import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Approximation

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

open scoped Function

theorem theorem_11_10_split (a : Meas O A) :
    ∃ s : ℕ → Set (R n), (∀ i, MF O (s i)) ∧ Pairwise (Disjoint on s) ∧
      A = ⋃ i, s i ∧ O A = ∑' i, O (s i) := by
  obtain ⟨t,b,rfl⟩ := a
  have r := helper_ring (theorem_11_10_limits_ring O) ⟨t 0,b 0⟩
  have p : ∀ i, MF O (disjointed t i) := r.disjointed_mem (s := t) b
  refine ⟨disjointed t,p,disjoint_disjointed _,iUnion_disjointed.symm,?_⟩
  rw [← iUnion_disjointed (f := t)]
  exact (O).iUnion_eq_of_caratheodory
    (fun i => helper_finite_split h f (p i)) (disjoint_disjointed t)
noncomputable abbrev DisjointFinitePieces := @theorem_11_10_split

theorem theorem_11_10_closure :
    definition_11_1_sigma {A | Meas O A} ∧
    ∀ s : ℕ → Set (R n), (∀ i, Meas O (s i)) → Meas O (⋂ i, s i) := by
  have j : definition_11_1_sigma {A | Meas O A} := by
    constructor
    · intro A B a b
      have u := (helper_measurable_iff h f).mp a
      have w := (helper_measurable_iff h f).mp b
      exact ⟨(helper_measurable_iff h f).mpr (u.union w),(helper_measurable_iff h f).mpr (u.diff w)⟩
    intro s b
    exact (helper_measurable_iff h f).mpr (@MeasurableSet.iUnion _ _ _ _ s
      (fun i => (helper_measurable_iff h f).mp (b i)))
  exact ⟨j,fun s b => (definition_11_1_iInter j (s := s) b).2⟩
noncomputable abbrev MeasurableClosure := @theorem_11_10_closure

theorem theorem_11_10 :
    definition_11_1_sigma {A | Meas O A} ∧
    ∀ s : ℕ → Set (R n), (∀ i, Meas O (s i)) → Pairwise (Disjoint on s) →
      O (⋃ i, s i) = ∑' i, O (s i) :=
  ⟨(theorem_11_10_closure h f).1,fun s a =>
    (O).iUnion_eq_of_caratheodory (fun i => (helper_measurable_iff h f).mp (a i))⟩
noncomputable abbrev MeasureExtension := @theorem_11_10

def theorem_11_10_measure : @Measure (R n) (O).caratheodory :=
  (O).toMeasure (ms := (O).caratheodory) le_rfl
noncomputable abbrev ExtendedMeasure := @theorem_11_10_measure

theorem theorem_11_10_measure_apply (a : Meas O A) :
    theorem_11_10_measure h f A = O A :=
  toMeasure_apply (ms := (O).caratheodory) O le_rfl ((helper_measurable_iff h f).mp a)
noncomputable abbrev ExtendedMeasureValue := @theorem_11_10_measure_apply

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11

import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.MeasureDistance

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

theorem helper_elementary_point (x : R n) : {x} ∈ E n := by
  refine subset_supClosure (s := I n) ⟨fun i => Icc (x i) (x i),fun i =>
    ⟨bddBelow_Icc,bddAbove_Icc,ordConnected_Icc⟩,?_⟩
  ext y; simp [helper_box_mem,funext_iff]
noncomputable abbrev ElementarySingleton := @helper_elementary_point

def helper_lebesgue_outer (n : ℕ) [NeZero n] :=
  M (example_11_6 n) (fun _ => helper_elementary_finite volume)
noncomputable abbrev ElementaryLebesgueOuterMeasure := @helper_lebesgue_outer
local notation "L" => helper_lebesgue_outer

theorem theorem_11_10_zero (a : A.Countable) : d (L n) A ∅ = 0 := by
  have q (x : R n) : L n {x} = 0 := by
    unfold helper_lebesgue_outer
    rw [theorem_11_8 _ _ (helper_elementary_point x),measure_singleton]
  simp only [definition_11_9,Set.symmDiff_def,sdiff_empty,empty_sdiff,union_empty]
  rw [← biUnion_of_singleton A]
  exact (measure_biUnion_null_iff a).mpr fun x _ => q x
noncomputable abbrev CountableZeroDistance := @theorem_11_10_zero

theorem theorem_11_10_infinite : d (L 1) univ ∅ = ∞ := by
  simp only [definition_11_9,Set.symmDiff_def,sdiff_empty,empty_sdiff,union_empty]
  by_contra b
  let t := (L 1 univ).toReal + 1
  have a : Box (fun _ : Fin 1 => Icc 0 t) ∈ E 1 :=
    subset_supClosure (s := I 1) ⟨_,fun _ => ⟨bddBelow_Icc,bddAbove_Icc,ordConnected_Icc⟩,rfl⟩
  have e : L 1 (Box (fun _ : Fin 1 => Icc 0 t)) = ENNReal.ofReal t := by
    unfold helper_lebesgue_outer
    rw [theorem_11_8 _ _ a]
    rw [helper_box,volume_pi_pi];simp
  have q := measure_mono (μ := L 1) (subset_univ (Box (fun _ : Fin 1 => Icc 0 t)))
  rw [e,ENNReal.ofReal_le_iff_le_toReal b] at q
  unfold t at q;linarith
noncomputable abbrev UnboundedMeasureDistance := @theorem_11_10_infinite

omit [NeZero n] in
theorem helper_outer_limit {s : ℕ → Set (R n)} (a : Tendsto (fun i => d m A (s i)) atTop (𝓝 0)) :
    Tendsto (fun i => m (s i)) atTop (𝓝 (m A)) := by
  letI := helper_distance_space m
  have b : Tendsto s atTop (𝓝 A) := by
    rw [tendsto_iff_edist_tendsto_0]
    simp_rw [edist_comm _ A]
    exact a
  have e (V : Set (R n)) : edist V ∅ = m V := by
    change m (V ∆ ∅) = m V
    simp [Set.symmDiff_def]
  simpa only [e] using b.edist (tendsto_const_nhds (x := (∅ : Set (R n))))
noncomputable abbrev OuterContentContinuous := @helper_outer_limit

omit [NeZero n] in
theorem theorem_11_10_limits {s t : ℕ → Set (R n)}
    (a : Tendsto (fun i => d m A (s i)) atTop (𝓝 0))
    (b : Tendsto (fun i => d m B (t i)) atTop (𝓝 0)) :
    Tendsto (fun i => d m (A ∪ B) (s i ∪ t i)) atTop (𝓝 0) ∧
    Tendsto (fun i => d m (A ∩ B) (s i ∩ t i)) atTop (𝓝 0) ∧
    Tendsto (fun i => d m (A \ B) (s i \ t i)) atTop (𝓝 0) ∧
    Tendsto (fun i => m (s i)) atTop (𝓝 (m A)) := by
  have l := a.add b
  rw [zero_add] at l
  have r (i) := (theorem_11_10_distance m A (s i) B (t i)).2.2.2
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
      (fun _ => bot_le) (fun i => (r i).1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
      (fun _ => bot_le) (fun i => (r i).2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
      (fun _ => bot_le) (fun i => (r i).2.2),helper_outer_limit a⟩
noncomputable abbrev MeasuredSetLimits := @theorem_11_10_limits

theorem theorem_11_10_limits_ring (m : OuterMeasure (R n)) : definition_11_1 {A | MF m A} := by
  rintro A B ⟨s,p,a⟩ ⟨t,q,b⟩
  obtain ⟨u,_,w,_⟩ := theorem_11_10_limits a b
  have r := (definition_11_4_ring n).1
  exact ⟨⟨_,fun i => (r (p i) (q i)).1,u⟩,⟨_,fun i => (r (p i) (q i)).2,w⟩⟩
noncomputable abbrev FiniteMeasurableRing := @theorem_11_10_limits_ring

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11

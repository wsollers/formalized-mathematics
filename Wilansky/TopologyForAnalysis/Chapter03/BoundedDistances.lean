import Wilansky.TopologyForAnalysis.Chapter03.Sequences
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology Chapter02
variable {X : Type*} {d e : X → X → ℝ}

theorem distanceLimit {ι : Type*} (valid : IsSemimetric d) (u : ι → X) (x : X) (source : Filter ι) :
    Tendsto u source (@nhds X (DistanceTopology d) x) ↔
      Tendsto (fun i => d (u i) x) source (𝓝 0) := by
  letI := asSpace valid
  change Tendsto u source (@nhds X (DistanceTopology (dist : X → X → ℝ)) x) ↔ _
  rw [p035_l32]
  exact tendsto_iff_dist_tendsto_zero

theorem example_3_1_6_a (valid : IsSemimetric d) (_other : IsSemimetric e) :
    StrongerDistance d e ↔ SequentiallyStronger (DistanceTopology d) (DistanceTopology e) := by
  apply theorem_3_1_2
  letI := asSpace valid
  change @FirstCountableTopology X (DistanceTopology (dist : X → X → ℝ))
  rw [p035_l32]
  exact example_3_1_5
abbrev CompareSemimetricsBySequences := @example_3_1_6_a

theorem example_3_1_6_b (valid : IsSemimetric d) (other : IsSemimetric e)
    (smaller : ∀ x y, e x y ≤ d x y) : StrongerDistance d e :=
  problem_2_3_3 valid other 1 fun x y => by simpa using smaller x y
abbrev SmallerDistancesCoarser := @example_3_1_6_b

abbrev p048_l24 := Chapter02.compress
abbrev Compress := p048_l24

theorem compressBounds {r : ℝ} (positive : 0 ≤ r) :
    0 ≤ Compress r ∧ Compress r < 1 ∧ Compress r ≤ r := by
  have denom : 0 < 1+r := by linarith
  exact ⟨div_nonneg positive denom.le,(div_lt_iff₀ denom).2 (by linarith),
    (div_le_iff₀ denom).2 (by nlinarith)⟩

theorem example_3_1_7_a (valid : IsSemimetric d) :
    IsSemimetric (fun x y => Compress (d x y)) :=
  (problem_2_3_102_a valid).1
abbrev CompressedSemimetric := @example_3_1_7_a

theorem p048_l43 {ι : Type*} {source : Filter ι} {u : ι → ℝ} (positive : ∀ i, 0 ≤ u i) :
    Tendsto (fun i => Compress (u i)) source (𝓝 0) ↔ Tendsto u source (𝓝 0) := by
  constructor
  · intro limit
    have restored : (fun i => Compress (u i) / (1 - Compress (u i))) = u := by
      funext i
      have denom := sub_pos.2 (compressBounds (positive i)).2.1
      apply (div_eq_iff denom.ne').2
      have upper : 0 < 1 + u i := by linarith [positive i]
      unfold Compress p048_l24 Chapter02.compress
      field_simp
      ring
    rw [← restored]
    simpa [Pi.div_def] using
      limit.div ((tendsto_const_nhds (x := (1 : ℝ))).sub limit) (by norm_num)
  · intro limit
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds limit
      (fun i => (compressBounds (positive i)).1) (fun i => (compressBounds (positive i)).2.2)
abbrev CompressionReflectsZero := @p048_l43

theorem example_3_1_7_b (valid : IsSemimetric d) :
    EquivalentDistances d (fun x y => Compress (d x y)) := by
  exact (problem_2_3_102_a valid).2
abbrev CompressionEquivalent := @example_3_1_7_b

theorem problem_3_1_12_a :
    EquivalentDistances (dist : ℝ → ℝ → ℝ) (fun x y => Compress |x-y|) := by
  simpa only [Real.dist_eq] using example_3_1_7_b (distSemimetric (X := ℝ))
abbrev RealCompressionEquivalent := problem_3_1_12_a

theorem problem_3_1_12_b : ¬ ∃ k : ℝ, 0 < k ∧ ∀ x y : ℝ, |x-y| ≤ k * Compress |x-y| := by
  rintro ⟨k,positive,bound⟩
  have impossible := bound k 0
  rw [sub_zero,abs_of_pos positive] at impossible
  exact impossible.not_gt (mul_lt_of_lt_one_right positive (compressBounds positive.le).2.1)
abbrev NoReverseLinearComparison := problem_3_1_12_b

theorem example_3_1_6_c :
    ∃ d e : ℝ → ℝ → ℝ, IsSemimetric d ∧ IsSemimetric e ∧
      StrongerDistance d e ∧ ¬ ∀ x y, e x y ≤ d x y := by
  have valid := distSemimetric (X := ℝ)
  refine ⟨fun x y => Compress (dist x y),dist,example_3_1_7_a valid,valid,
    (example_3_1_7_b valid).symm.le,?_⟩
  intro ordinaryLeCompressed
  apply problem_3_1_12_b
  exact ⟨1,one_pos,fun x y => by simpa only [one_mul,Real.dist_eq] using ordinaryLeCompressed x y⟩
abbrev DominationNotNecessary := example_3_1_6_c

theorem problem_3_1_101_a (valid : IsSemimetric d) :
    IsSemimetric (fun x y => min 1 (d x y)) := by
  simpa only [min_comm (1 : ℝ)] using (problem_2_3_102_b valid).1
abbrev TruncatedSemimetric := @problem_3_1_101_a

theorem problem_3_1_101_b (valid : IsSemimetric d) :
    EquivalentDistances d (fun x y => min 1 (d x y)) := by
  simpa only [min_comm (1 : ℝ)] using (problem_2_3_102_b valid).2
abbrev UnitTruncationEquivalent := @problem_3_1_101_b

end Wilansky.TopologyForAnalysis.Chapter03

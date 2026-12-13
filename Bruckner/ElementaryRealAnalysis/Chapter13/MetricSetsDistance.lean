import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergence
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricSets
import Bruckner.ElementaryRealAnalysis.Chapter13.SequenceSpaces
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exercises 13.5.4–5. An infimum of distances need not be attained.
The diameter in the second exercise is extended-real, not `Metric.diam`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Set
open scoped ENNReal

theorem exercise_13_5_4_point {X : Type*} [MetricSpace X] {E : Set X} {x : X}
    (hc : IsClosed E) (hx : x ∉ E) :
    0 < Metric.infEDist x E ∧
      (E.Nonempty → IsGLB ((dist x ·) '' E) (Metric.infDist x E) ∧ 0 < Metric.infDist x E) :=
  ⟨Metric.infEDist_pos_iff_notMem_closure.mpr (fun h => hx (hc.closure_subset h)),
    fun hne => ⟨p840_l09 x hne, (hc.notMem_iff_infDist_pos hne).mp hx⟩⟩

abbrev OutsidePointHasPositiveDistanceToClosedSet := @exercise_13_5_4_point

/-- Note 306, PDF 952. At the shared abscissa `log (b/4)`, the separation
of the two graphs is strictly less than any proposed positive lower bound `b`. -/
theorem note_306 :
    let E := {z : Rn 2 | z 1 = Real.exp (z 0)}
    let F := {z : Rn 2 | z 1 = -Real.exp (z 0)}
    E.Nonempty ∧ F.Nonempty ∧ IsClosed E ∧ IsClosed F ∧ Disjoint E F ∧
      IsGLB (Set.image2 dist E F) 0 := by
  have h₀ : Continuous (fun z : Rn 2 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h₁ : Continuous (fun z : Rn 2 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have he := Real.continuous_exp.comp h₀
  refine ⟨⟨!₂[0, Real.exp 0], rfl⟩, ⟨!₂[0, -Real.exp 0], rfl⟩,
    isClosed_eq h₁ he, isClosed_eq h₁ he.neg, Set.disjoint_left.mpr ?_, ?_, ?_⟩
  · intro z hz hz'
    change z 1 = Real.exp (z 0) at hz
    change z 1 = -Real.exp (z 0) at hz'
    linarith [Real.exp_pos (z 0)]
  · rintro _ ⟨x, _, y, _, rfl⟩
    exact dist_nonneg
  · intro b hb
    by_contra! h
    let t := Real.log (b / 4)
    let x : Rn 2 := !₂[t, Real.exp t]
    let y : Rn 2 := !₂[t, -Real.exp t]
    have hl : b ≤ dist x y := hb ⟨x, rfl, y, rfl, rfl⟩
    have hu := (p833_l22 x y).2.2
    change dist x y ≤ |t - t| + |Real.exp t - -Real.exp t| at hu
    have ht : Real.exp t = b / 4 := Real.exp_log (by positivity)
    rw [sub_self, abs_zero, ht, abs_of_pos (by linarith : 0 < b / 4 - -(b / 4))] at hu
    linarith

abbrev OppositeExponentialGraphsHaveZeroSeparation := note_306

theorem exercise_13_5_4_sets :
    ∃ E F : Set (Rn 2), E.Nonempty ∧ F.Nonempty ∧ IsClosed E ∧ IsClosed F ∧
      Disjoint E F ∧ IsGLB (Set.image2 dist E F) 0 :=
  ⟨{z | z 1 = Real.exp (z 0)}, {z | z 1 = -Real.exp (z 0)}, note_306⟩

abbrev DisjointClosedSetsCanHaveZeroSeparation := exercise_13_5_4_sets

theorem exercise_13_5_5 :
    Metric.ediam {x : RealSquareSequences | ∀ i, |x i| ≤ 1} = ⊤ := by
  apply Metric.ediam_eq_top_iff_unbounded.mpr
  intro hb
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hb
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
  let u : ℕ → ℝ := fun i => if i < n then 1 else 0
  have hu : Memℓp u 2 := by
    apply (p825_l21_iff u).mpr
    apply summable_of_ne_finset_zero (s := Finset.range n)
    intro i hi
    simp [u, show ¬ i < n from fun h => hi (Finset.mem_range.mpr h)]
  let x : RealSquareSequences := ⟨u, hu⟩
  have hx : ∀ i, |x i| ≤ 1 := by
    intro i
    change |if i < n then (1 : ℝ) else 0| ≤ 1
    split <;> norm_num
  have hzero : ∀ i, |(0 : RealSquareSequences) i| ≤ 1 := by
    intro i
    change |(0 : ℝ)| ≤ 1
    norm_num
  have hnorm := @hC x hx 0 hzero
  rw [dist_zero_right] at hnorm
  have hs := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x (Finset.range n)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
  have hsum : ∑ i ∈ Finset.range n, ‖x i‖ ^ 2 = (n : ℝ) := by
    calc
      _ = ∑ _i ∈ Finset.range n, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        change ‖u i‖ ^ 2 = 1
        simp [u, Finset.mem_range.mp hi]
      _ = _ := by simp
  rw [hsum] at hs
  exact hn.not_ge (hs.trans ((sq_le_sq₀ (norm_nonneg x) ((norm_nonneg x).trans hnorm)).mpr hnorm))

abbrev CoordinatewiseUnitCubeHasInfiniteSquareSequenceDiameter := exercise_13_5_5

end Bruckner.ElementaryRealAnalysis.Chapter13

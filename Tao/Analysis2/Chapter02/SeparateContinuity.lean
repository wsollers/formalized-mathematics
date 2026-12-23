import Tao.Analysis2.Chapter02.Arithmetic

/-! Exercises 2.2.10–12. Restrictions to lines and curves (PDF 43). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Filter Topology
open scoped Classical

def SeparatelyContinuous (f : Coordinates 2 → ℝ) : Prop :=
  (∀ x : ℝ, ContinuousIn RealDistance RealDistance (fun y => f ![x,y])) ∧
  (∀ y : ℝ, ContinuousIn RealDistance RealDistance (fun x => f ![x,y]))

theorem exercise_2_2_10 {f : Coordinates 2 → ℝ} (hf : ContinuousIn euclideanDistance RealDistance f) :
    SeparatelyContinuous f := by
  have hi : ContinuousIn RealDistance RealDistance id := continuousBridge.mpr continuous_id
  have hc : ∀ c : ℝ, ContinuousIn RealDistance RealDistance (fun _ : ℝ => c) :=
    fun _ => continuousBridge.mpr continuous_const
  exact ⟨fun x => corollary_2_1_7_b (f := realPair (fun _ => x) id)
    example_1_1_4 (example_1_1_6 _) example_1_1_4
    ((lemma_2_2_1_b example_1_1_4 _ _).mp ⟨hc x, hi⟩) hf,
    fun y => corollary_2_1_7_b (f := realPair id (fun _ => y))
      example_1_1_4 (example_1_1_6 _) example_1_1_4
      ((lemma_2_2_1_b example_1_1_4 _ _).mp ⟨hi, hc y⟩) hf⟩

abbrev JointImpliesSeparate := @exercise_2_2_10

def mixedRatio (z : Coordinates 2) : ℝ := z 0 * z 1 / (z 0 ^ 2 + z 1 ^ 2)

theorem mixedRatio_eq (z : Coordinates 2) :
    mixedRatio z = if z ≠ ![0,0] then z 0 * z 1 / (z 0 ^ 2 + z 1 ^ 2) else 0 := by
  by_cases h : z = ![0,0]
  · simp [mixedRatio, h]
  · simp [mixedRatio, h]

theorem mixedRatioSlice (x : ℝ) : Continuous (fun y => x * y / (x ^ 2 + y ^ 2)) := by
  by_cases h : x = 0
  · simpa only [h, zero_mul, zero_div] using (continuous_const (X := ℝ) (y := (0 : ℝ)))
  · exact (continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_id.pow 2))
      (fun y => (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg y)).ne')

theorem curveTest {f : Coordinates 2 → ℝ}
    (h : ContinuousAtIn euclideanDistance RealDistance f ![0,0])
    {g : ℝ → ℝ} (hg : Continuous g) (hzero : g 0 = 0) :
    Tendsto (fun x => f ![x,g x]) (𝓝[≠] 0) (𝓝 (f ![0,0])) := by
  have hp := (lemma_2_2_1_b example_1_1_4 id g).mp
    ⟨continuousBridge.mpr continuous_id, continuousBridge.mpr hg⟩
  have he : realPair id g 0 = ![0,0] := by simp [realPair, hzero]
  rw [← he] at h ⊢
  have hc := corollary_2_1_7_a example_1_1_4 (example_1_1_6 _) example_1_1_4 (hp 0) h
  exact (continuousAtBridge.mp hc).continuousWithinAt.tendsto

theorem exercise_2_2_11 :
    SeparatelyContinuous mixedRatio ∧
    ¬ ContinuousAtIn euclideanDistance RealDistance mixedRatio ![0,0] ∧
    ¬ ContinuousIn euclideanDistance RealDistance mixedRatio := by
  have hn : ¬ ContinuousAtIn euclideanDistance RealDistance mixedRatio ![0,0] := by
    intro h
    have ht := curveTest h continuous_id rfl
    have hc : Tendsto (fun x : ℝ => mixedRatio ![x,id x]) (𝓝[≠] 0) (𝓝 (1/2)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_mem_nhdsWithin] with x hx
      have hx' : x ≠ 0 := hx
      change 1 / 2 = x * x / (x ^ 2 + x ^ 2)
      rw [eq_div_iff (by positivity)]
      ring
    have he := tendsto_nhds_unique ht hc
    norm_num [mixedRatio] at he
  refine ⟨⟨fun x => continuousBridge.mpr (mixedRatioSlice x), fun y => ?_⟩, hn,
    fun h => hn (h _)⟩
  apply continuousBridge.mpr
  change Continuous (fun x : ℝ => x * y / (x ^ 2 + y ^ 2))
  simpa only [mul_comm y, add_comm (y ^ 2)] using mixedRatioSlice y

abbrev SeparateDoesNotImplyJoint := exercise_2_2_11

def parabolicRatio (z : Coordinates 2) : ℝ := z 0 ^ 2 / z 1

theorem parabolicRatio_eq (z : Coordinates 2) :
    parabolicRatio z = if z 1 ≠ 0 then z 0 ^ 2 / z 1 else 0 := by
  by_cases h : z 1 = 0 <;> simp [parabolicRatio, h]

theorem exercise_2_2_12 :
    (∀ x y : ℝ, Tendsto (fun t => parabolicRatio ![t * x,t * y]) (𝓝 0)
      (𝓝 (parabolicRatio ![0,0]))) ∧
    ¬ ContinuousAtIn euclideanDistance RealDistance parabolicRatio ![0,0] := by
  constructor
  · intro x y
    have he (t : ℝ) : parabolicRatio ![t * x,t * y] = t * (x ^ 2 / y) := by
      change (t * x) ^ 2 / (t * y) = _
      by_cases h : t = 0
      · simp [h]
      rw [mul_pow, mul_div_mul_comm, sq, mul_div_cancel_right₀ _ h]
    simp_rw [he]
    simpa [parabolicRatio] using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (x ^ 2 / y)
  · intro h
    have ht := curveTest (g := fun t => t ^ 2) h (continuous_id.pow 2) (by norm_num)
    have hc : Tendsto (fun x : ℝ => parabolicRatio ![x,x ^ 2]) (𝓝[≠] 0) (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_mem_nhdsWithin] with x hx
      exact (div_self (pow_ne_zero 2 (show x ≠ 0 from hx))).symm
    have he := tendsto_nhds_unique ht hc
    norm_num [parabolicRatio] at he

abbrev LineTestsDoNotSuffice := exercise_2_2_12

end

end Tao.Analysis2.Chapter02

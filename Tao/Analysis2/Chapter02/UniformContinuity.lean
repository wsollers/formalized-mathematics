import Tao.Analysis2.Chapter02.Extrema
import Tao.Analysis1.Chapter09.UniformExamples

/-! §2.3. Compact domains and a uniform radius (PDF 44–45). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set
open scoped Classical

variable {X Y Z : Type*} {d : X → X → ℝ} {ρ : Y → Y → ℝ} {σ : Z → Z → ℝ}
  {f : X → Y} {g : Y → Z}

def definition_2_3_4 (d : X → X → ℝ) (ρ : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ x y, d x y < δ → ρ (f x) (f y) < ε

abbrev UniformIn := @definition_2_3_4

theorem uniformBridge [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    UniformIn dist dist f ↔ UniformContinuous f := Metric.uniformContinuous_iff.symm

theorem p044_l18 (hf : UniformIn d ρ f) : ContinuousIn d ρ f := by
  intro x ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  exact ⟨δ, hδ, fun y hy => h y x hy⟩

abbrev UniformImpliesContinuous := @p044_l18
abbrev exercise_2_3_3_continuity := @p044_l18
abbrev VerifyUniformImpliesContinuous := @exercise_2_3_3_continuity

open Tao.Analysis1.Chapter09 in
theorem exercise_2_3_3 :
    ContinuousIn RealDistance RealDistance (fun x => x ^ 2) ∧
    ¬ UniformIn RealDistance RealDistance (fun x => x ^ 2) := by
  refine ⟨continuousBridge.mpr example_9_9_11.1, fun h => example_9_9_11.2 ?_⟩
  exact definition_9_9_2_iff.mpr (uniformBridge.mp h).uniformContinuousOn

abbrev ContinuousWithoutUniformity := exercise_2_3_3
abbrev p044_l19 := exercise_2_3_3
abbrev PointwiseConverseFails := p044_l19

theorem p044_l26 (hd : MetricLaws d) (hρ : MetricLaws ρ) {ε r : ℝ} {a x y : X}
    (h : ∀ z, d z a < r → ρ (f z) (f a) < ε / 2)
    (hx : x ∈ OpenBall d a (r / 2)) (hy : d y x < r / 2) : ρ (f x) (f y) < ε := by
  change d x a < r / 2 at hx
  have hxa := h x (by linarith [hd.nonneg x a])
  have hya := h y (by linarith [hd.triangle y x a])
  rw [hρ.symm (f y)] at hya
  linarith [hρ.triangle (f x) (f a) (f y)]

abbrev HalfBallEstimate := @p044_l26

theorem theorem_2_3_5 (hd : MetricLaws d) (hρ : MetricLaws ρ) (hc : CompactIn d) (f : X → Y) :
    ContinuousIn d ρ f ↔ UniformIn d ρ f := by
  refine ⟨fun hf ε hε => ?_, p044_l18⟩
  choose r hr h using fun x => hf x (ε / 2) (half_pos hε)
  let V := fun x => OpenBall d x (r x / 2)
  have ho : ∀ x, OpenIn d (V x) :=
    fun x => (proposition_1_2_15_c hd x _ (half_pos (hr x))).1
  have hcover : univ ⊆ ⋃ x, V x :=
    fun x _ => mem_iUnion.mpr ⟨x, (remark_1_2_4 hd x).2.1 _ (half_pos (hr x))⟩
  obtain ⟨F, hF⟩ := theorem_1_5_8 hd (compactUniv hc) V ho hcover
  rcases isEmpty_or_nonempty X with he | hne
  · exact ⟨1, zero_lt_one, fun x => isEmptyElim x⟩
  obtain ⟨z⟩ := hne
  obtain ⟨w, hw, _⟩ := mem_iUnion₂.mp (hF (mem_univ z))
  obtain ⟨a, _, ha⟩ := F.exists_min_image (fun x => r x / 2) ⟨w, hw⟩
  refine ⟨r a / 2, half_pos (hr a), fun x y hxy => ?_⟩
  obtain ⟨b, hb, hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
  rw [hd.symm] at hxy
  exact p044_l26 hd hρ (h b) hx (hxy.trans_le (ha b hb))

abbrev UniformOnCompactDomain := @theorem_2_3_5

theorem exercise_2_3_4 (hf : UniformIn d ρ f) (hg : UniformIn ρ σ g) :
    UniformIn d σ (g ∘ f) := by
  intro ε hε
  obtain ⟨η, hη, hg'⟩ := hg ε hε
  obtain ⟨δ, hδ, hf'⟩ := hf η hη
  exact ⟨δ, hδ, fun x y hxy => hg' _ _ (hf' x y hxy)⟩

abbrev ComposeUniform := @exercise_2_3_4

theorem exercise_2_3_5 {f g : X → ℝ} (hf : UniformIn d RealDistance f)
    (hg : UniformIn d RealDistance g) : UniformIn d euclideanDistance (realPair f g) := by
  intro ε hε
  obtain ⟨δ, hδ, hf'⟩ := hf _ (half_pos hε)
  obtain ⟨η, hη, hg'⟩ := hg _ (half_pos hε)
  refine ⟨min δ η, lt_min hδ hη, fun x y hxy => ?_⟩
  apply (equation_1_1 _ _).1.trans_lt
  rw [taxicabDistance, Fin.sum_univ_two]
  exact (add_lt_add (hf' _ _ (lt_min_iff.mp hxy).1)
    (hg' _ _ (lt_min_iff.mp hxy).2)).trans_eq (add_halves ε)

abbrev PairUniform := @exercise_2_3_5

end

end Tao.Analysis2.Chapter02

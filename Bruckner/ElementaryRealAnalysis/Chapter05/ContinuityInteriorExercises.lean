import Bruckner.ElementaryRealAnalysis.Chapter05.ContinuityInterior

/-! §5.4.2. Exercises 5.4.7–13. In the sequence tests, position `n` in
Lean represents the book's position `n + 1`. The center is not excluded. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

theorem exercise_5_4_7 (x : ℝ) : ContinuousAt (fun y : ℝ => y ^ 2) x := by
  apply (p332_l05 _ _).mpr
  intro ε hε
  let M := 1 + (|x| + |x|)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨min 1 (ε / M), lt_min one_pos (div_pos hε hM), ?_⟩
  intro y hy
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hy
  have hsum : |y + x| < M := by
    calc
      |y + x| = |(y - x) + (x + x)| := by rw [show y - x + (x + x) = y + x by ring]
      _ ≤ |y - x| + |x + x| := abs_add_le _ _
      _ < M := add_lt_add_of_lt_of_le h₁ (abs_add_le _ _)
  rw [sq_sub_sq, abs_mul]
  exact (mul_le_mul_of_nonneg_right hsum.le (abs_nonneg _)).trans_lt ((lt_div_iff₀' hM).mp h₂)

abbrev SquareContinuousByAbsoluteError := exercise_5_4_7

theorem exercise_5_4_8 (x : ℝ) : ContinuousAt (fun y : ℝ => |y|) x := by
  apply (p332_l05 _ _).mpr
  intro ε hε
  exact ⟨ε, hε, fun y hy => (abs_abs_sub_abs_le_abs_sub y x).trans_lt hy⟩

abbrev AbsoluteValueContinuousByAbsoluteError := exercise_5_4_8

theorem exercise_5_4_9 (f : ℝ → ℝ) (x : ℝ) :
    (Tendsto f (𝓝[≠] x) (𝓝 (f x)) ↔ ∀ V ∈ 𝓝 (f x), ∃ U ∈ 𝓝 x, f '' U ⊆ V) ∧
    ((∀ V ∈ 𝓝 (f x), ∃ U ∈ 𝓝 x, f '' U ⊆ V) ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, |y - x| < δ → |f y - f x| < ε) := by
  exact ⟨(definition_5_29 f x).symm.trans (p332_l04 f x),
    (p332_l04 f x).symm.trans (p332_l05 f x)⟩

abbrev ThreeEquivalentContinuityTests := exercise_5_4_9

private theorem reciprocalRadius {x : ℝ} (hx : 0 < x) (E : Set ℝ)
    (hl : Ioo 0 x ⊆ E) (hr : E ⊆ Ioi 0) :
    IsGreatest {δ : ℝ | 0 < δ ∧ ∀ y ∈ E, |y - x| < δ → |1 / y - 1 / x| < 1}
      (x ^ 2 / (1 + x)) := by
  have hp := add_pos one_pos hx
  refine ⟨⟨div_pos (pow_pos hx 2) hp, ?_⟩, ?_⟩
  · intro y hy h
    apply (p333_l26 hx (hr hy) 1).2.mpr
    have hd := (lt_div_iff₀ hp).mp h
    rw [mul_add, mul_one] at hd
    have hle : x - y ≤ |y - x| := by rw [abs_sub_comm]; exact le_abs_self _
    calc
      |y - x| < x ^ 2 - |y - x| * x := by linarith only [hd]
      _ ≤ x ^ 2 - (x - y) * x := sub_le_sub_left (mul_le_mul_of_nonneg_right hle hx.le) _
      _ = 1 * y * x := by ring
  · intro δ hδ
    let y := x / (1 + x)
    have hy : 0 < y := div_pos hx hp
    have he : y * (1 + x) = x := div_mul_cancel₀ _ hp.ne'
    have hdist : x - y = y * x := by
      rw [mul_add, mul_one] at he
      linarith only [he]
    have hyx : y < x := by
      rw [← sub_pos, hdist]
      exact mul_pos hy hx
    have hcut : |y - x| = x ^ 2 / (1 + x) := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hyx), eq_div_iff hp.ne', sub_mul, he]
      ring
    apply le_of_not_gt
    intro h
    have hbad := (p333_l26 hx hy 1).2.mp (hδ.2 y (hl ⟨hy, hyx⟩) (hcut.trans_lt h))
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hyx), hdist, one_mul] at hbad
    exact lt_irrefl _ hbad

/-- The strict input test excludes the point at exactly this distance.
The same sharp radius applies on the interval used later in Example 5.45. -/
theorem exercise_5_4_10_corrected {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    IsGreatest {δ : ℝ | 0 < δ ∧ ∀ y ∈ Ioi (0 : ℝ),
      |y - x| < δ → |1 / y - 1 / x| < 1} (x ^ 2 / (1 + x)) ∧
    IsGreatest {δ : ℝ | 0 < δ ∧ ∀ y ∈ Ioo (0 : ℝ) 1,
      |y - x| < δ → |1 / y - 1 / x| < 1} (x ^ 2 / (1 + x)) := by
  exact ⟨reciprocalRadius hx.1 _ (fun _ hy => hy.1) (fun _ hy => hy),
    reciprocalRadius hx.1 _ (fun _ hy => ⟨hy.1, hy.2.trans hx.2⟩) (fun _ hy => hy.1)⟩

abbrev SharpUnitErrorReciprocalRadius := @exercise_5_4_10_corrected

theorem exercise_5_4_10_obstruction {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ y ∈ Ioi (0 : ℝ), |y - x| < δ → |1 / y - 1 / x| < 1) ∧
      ¬ δ < x ^ 2 / (1 + x) := by
  obtain ⟨hp, hw⟩ := (exercise_5_4_10_corrected hx).1.1
  exact ⟨_, hp, hw, lt_irrefl _⟩

abbrev StrictReciprocalRadiusBoundFails := @exercise_5_4_10_obstruction

theorem exercise_5_4_11 (f : ℝ → ℝ) (x : ℝ) :
    ContinuousAt f x ↔ ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => f (u n)) atTop (𝓝 (f x)) := by
  exact (definition_5_29 f x).trans (p314_l25 f x)

abbrev PointContinuityBySequences := exercise_5_4_11

theorem exercise_5_4_11_relative {E : Set ℝ} {x : ℝ} (hx : x ∈ E) (f : ℝ → ℝ) :
    ContinuousWithinAt f E x ↔ ∀ u : ℕ → ℝ, (∀ n, u n ∈ E) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => f (u n)) atTop (𝓝 (f x)) := by
  constructor
  · intro h u hu ht
    exact h.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hu⟩)
  · intro h
    rw [continuousWithinAt_iff_continuousAt_restrict f hx, ContinuousAt,
      tendsto_nhds_iff_seq_tendsto]
    intro u hu
    exact h (fun n => (u n : ℝ)) (fun n => (u n).property) (tendsto_subtype_rng.mp hu)

abbrev RelativeContinuityByDomainSequences := @exercise_5_4_11_relative

theorem exercise_5_4_12_a :
    ∃ (E : Set ℝ) (f : ℝ → ℝ), (0 : ℝ) ∉ E ∧ E ∈ 𝓝[≠] (0 : ℝ) ∧
      Tendsto f (𝓝[≠] 0) (𝓝 0) ∧ ContinuousAt f 0 ∧
      ¬ ((0 : ℝ) ∈ E ∧ ContinuousWithinAt f E 0) := by
  refine ⟨{(0 : ℝ)}ᶜ, fun _ => 0, by simp, self_mem_nhdsWithin,
    tendsto_const_nhds, continuousAt_const, ?_⟩
  simp

abbrev MissingCenterWithContinuousExtension := exercise_5_4_12_a

theorem exercise_5_4_12_b :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ (¬ ∃ L : ℝ, Tendsto f (𝓝[≠] 0) (𝓝 L)) ∧
      ¬ ContinuousAt f 0 := by
  let f (y : ℝ) := if y = 0 then 0 else |y| / y
  have hn : ¬ ∃ L : ℝ, Tendsto f (𝓝[≠] 0) (𝓝 L) := by
    rintro ⟨L, h⟩
    refine exercise_5_1_16 ⟨L, h.congr' (eventually_nhdsWithin_of_forall ?_)⟩
    intro y hy
    simp only [f, if_neg (show y ≠ 0 from hy)]
  exact ⟨f, by simp [f], hn, fun h => hn ⟨_, (definition_5_29 f 0).mp h⟩⟩

abbrev DefinedCenterWithoutALimit := exercise_5_4_12_b

theorem exercise_5_4_12_c :
    ∃ f : ℝ → ℝ, (∀ y, f y = if y = 0 then 1 else 0) ∧ f 0 = 1 ∧
      Tendsto f (𝓝[≠] 0) (𝓝 0) ∧ ¬ ContinuousAt f 0 := by
  let f (y : ℝ) : ℝ := if y = 0 then 1 else 0
  have he : f 0 = 1 := by simp [f]
  have ht : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall ?_)
    intro y hy
    simp only [f, if_neg (show y ≠ 0 from hy)]
  refine ⟨f, fun _ => rfl, he, ht, ?_⟩
  intro h
  exact one_ne_zero (he.symm.trans (tendsto_nhds_unique ((definition_5_29 f 0).mp h) ht))

abbrev DefinedCenterDifferentFromTheLimit := exercise_5_4_12_c

def exercise_5_4_13_def (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun h => f (x + h) - f (x - h)) (𝓝[>] (0 : ℝ)) (𝓝 0)

abbrev SymmetricallyContinuousAt := exercise_5_4_13_def

theorem exercise_5_4_13 {f : ℝ → ℝ} {x : ℝ} (hf : ContinuousAt f x) :
    SymmetricallyContinuousAt f x := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr : Tendsto (fun h => x + h) (𝓝[>] 0) (𝓝 x) := by
    simpa only [add_zero] using ht.const_add x
  have hl : Tendsto (fun h => x - h) (𝓝[>] 0) (𝓝 x) := by
    simpa only [sub_zero] using ht.const_sub x
  unfold SymmetricallyContinuousAt exercise_5_4_13_def
  simpa only [Function.comp_def, sub_self] using (hf.tendsto.comp hr).sub (hf.tendsto.comp hl)

abbrev ContinuityImpliesSymmetricContinuity := @exercise_5_4_13

theorem exercise_5_4_13_converse :
    ∃ f : ℝ → ℝ, SymmetricallyContinuousAt f 0 ∧ ¬ ContinuousAt f 0 := by
  obtain ⟨f, he, _, _, hn⟩ := exercise_5_4_12_c
  refine ⟨f, ?_, hn⟩
  unfold SymmetricallyContinuousAt exercise_5_4_13_def
  refine tendsto_const_nhds.congr fun h => ?_
  simp [he]

abbrev SymmetricContinuityDoesNotImplyContinuity := exercise_5_4_13_converse

end Bruckner.ElementaryRealAnalysis.Chapter05

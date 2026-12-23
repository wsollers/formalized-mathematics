import Tao.Analysis2.Chapter02.Pairing

/-! Exercise 2.2.8. The sum metric on two arbitrary metric spaces. -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01

variable {X Y Z : Type*} {d : X → X → ℝ} {ρ : Y → Y → ℝ} {σ : Z → Z → ℝ}

def sumDistance (d : X → X → ℝ) (ρ : Y → Y → ℝ) (x y : X × Y) : ℝ :=
  d x.1 y.1 + ρ x.2 y.2

theorem exercise_2_2_8_metric (hd : MetricLaws d) (hρ : MetricLaws ρ) :
    MetricLaws (sumDistance d ρ) := by
  unfold sumDistance
  refine ⟨fun x y => add_nonneg (hd.nonneg ..) (hρ.nonneg ..), fun x => ?_, fun x y h => ?_,
    fun x y => ?_, fun x y z => ?_⟩
  · rw [hd.self, hρ.self, add_zero]
  · by_cases h₁ : x.1 = y.1
    · exact add_pos_of_nonneg_of_pos (hd.nonneg ..) (hρ.pos _ _ (fun h₂ => h (Prod.ext h₁ h₂)))
    · exact add_pos_of_pos_of_nonneg (hd.pos _ _ h₁) (hρ.nonneg ..)
  · rw [hd.symm x.1, hρ.symm x.2]
  · linarith [hd.triangle x.1 y.1 z.1, hρ.triangle x.2 y.2 z.2]

abbrev ProductMetricLaws := @exercise_2_2_8_metric

theorem exercise_2_2_8_limit (hd : MetricLaws d) (hρ : MetricLaws ρ)
    (m : ℤ) (u : ℕ → X × Y) (x : X × Y) :
    ConvergesIn (sumDistance d ρ) m u x ↔
      ConvergesIn d m (Prod.fst ∘ u) x.1 ∧ ConvergesIn ρ m (Prod.snd ∘ u) x.2 := by
  constructor
  · intro h
    constructor
    · intro ε hε
      obtain ⟨N, hm, hN⟩ := h ε hε
      exact ⟨N, hm, fun n hn => (le_add_of_nonneg_right (hρ.nonneg ..)).trans (hN n hn)⟩
    · intro ε hε
      obtain ⟨N, hm, hN⟩ := h ε hε
      exact ⟨N, hm, fun n hn => (le_add_of_nonneg_left (hd.nonneg ..)).trans (hN n hn)⟩
  · rintro ⟨hx, hy⟩ ε hε
    obtain ⟨N, hm, hN⟩ := hx _ (half_pos hε)
    obtain ⟨M, _, hM⟩ := hy _ (half_pos hε)
    exact ⟨max N M, by omega, fun n hn =>
      (add_le_add (hN n (by omega)) (hM n (by omega))).trans_eq (add_halves ε)⟩

abbrev ProductLimit := @exercise_2_2_8_limit

theorem exercise_2_2_8_at (hd : MetricLaws d) (hρ : MetricLaws ρ) (hσ : MetricLaws σ)
    (f : Z → X) (g : Z → Y) (z : Z) :
    (ContinuousAtIn σ d f z ∧ ContinuousAtIn σ ρ g z) ↔
      ContinuousAtIn σ (sumDistance d ρ) (Pairing f g) z := by
  rw [(theorem_2_1_4 hσ hd _ _).1, (theorem_2_1_4 hσ hρ _ _).1,
    (theorem_2_1_4 hσ (exercise_2_2_8_metric hd hρ) _ _).1]
  constructor
  · exact fun h u hu => (exercise_2_2_8_limit hd hρ _ _ _).mpr ⟨h.1 u hu, h.2 u hu⟩
  · exact fun h => ⟨fun u hu => ((exercise_2_2_8_limit hd hρ _ _ _).mp (h u hu)).1,
      fun u hu => ((exercise_2_2_8_limit hd hρ _ _ _).mp (h u hu)).2⟩

abbrev ProductContinuousAt := @exercise_2_2_8_at

theorem exercise_2_2_8 (hd : MetricLaws d) (hρ : MetricLaws ρ) (hσ : MetricLaws σ)
    (f : Z → X) (g : Z → Y) :
    (ContinuousIn σ d f ∧ ContinuousIn σ ρ g) ↔
      ContinuousIn σ (sumDistance d ρ) (Pairing f g) :=
  ⟨fun h z => (exercise_2_2_8_at hd hρ hσ f g z).mp ⟨h.1 z, h.2 z⟩,
    fun h => ⟨fun z => ((exercise_2_2_8_at hd hρ hσ f g z).mpr (h z)).1,
      fun z => ((exercise_2_2_8_at hd hρ hσ f g z).mpr (h z)).2⟩⟩

abbrev ProductContinuous := @exercise_2_2_8

end

end Tao.Analysis2.Chapter02

import Tao.Analysis2.Chapter02.Arithmetic

/-! §2.3. Compact images and the maximum principle (PDF 43–45). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Filter Topology Set
open scoped Classical

variable {X Y : Type*} {d : X → X → ℝ} {ρ : Y → Y → ℝ}

theorem compactUniv (hc : CompactIn d) : CompactSubset d univ := by
  apply (compactSubsetCriterion _ _).mpr
  intro u _
  obtain ⟨v, x, ⟨φ, hφ, hv⟩, hx⟩ := hc u
  have he : v = u ∘ φ := funext hv
  exact ⟨x, mem_univ _, φ, hφ, he ▸ hx⟩

theorem continuousPreservesTail {u : ℕ → X} {x : X} {f : X → Y}
    (hf : ContinuousIn d ρ f) (hu : ConvergesIn d 0 u x) :
    ConvergesIn ρ 0 (f ∘ u) (f x) := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hf x ε hε
  obtain ⟨N, hm, hN⟩ := hu _ (half_pos hδ)
  exact ⟨N, hm, fun n hn => (hd _ ((hN n hn).trans_lt (half_lt_self hδ))).le⟩

theorem theorem_2_3_1 {f : X → Y} (hf : ContinuousIn d ρ f)
    {K : Set X} (hK : CompactSubset d K) : CompactSubset ρ (f '' K) := by
  apply (compactSubsetCriterion _ _).mpr
  intro v hv
  choose u hu he using hv
  obtain ⟨x, hx, φ, hφ, hlim⟩ := (compactSubsetCriterion _ _).mp hK u hu
  refine ⟨f x, mem_image_of_mem _ hx, φ, hφ, ?_⟩
  have heq : v ∘ φ = f ∘ (u ∘ φ) := funext fun n => (he (φ n)).symm
  rw [heq]
  exact continuousPreservesTail hf hlim

abbrev ContinuousImageCompact := @theorem_2_3_1
abbrev exercise_2_3_1 := @theorem_2_3_1
abbrev VerifyContinuousImageCompact := @exercise_2_3_1

variable {f : X → ℝ}

theorem compactBound (hc : CompactIn d) (hf : ContinuousIn d RealDistance f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, |f x| ≤ M := by
  have h := theorem_2_3_1 hf (compactUniv hc)
  obtain ⟨M, hm, hb⟩ := (corollary_1_5_6 example_1_1_4 _ h).2 0
  refine ⟨M, hm, fun x => ?_⟩
  have ht : |f x - 0| < M := hb (mem_image_of_mem f (mem_univ x))
  simpa using ht.le

/-- The maximizing sequence is chosen in the domain as in Analysis I, Proposition 9.6.7. -/
theorem compactMaximum [Nonempty X] (hc : CompactIn d) (hf : ContinuousIn d RealDistance f) :
    ∃ x, ∀ y, f y ≤ f x := by
  obtain ⟨B, _, hb⟩ := compactBound hc hf
  have hbound : BddAbove (range f) := ⟨B, by
    rintro _ ⟨x, rfl⟩
    exact (le_abs_self _).trans (hb x)⟩
  let M := sSup (range f)
  have hex : ∀ n : ℕ, ∃ x, M - 1 / ((n : ℝ) + 1) < f x := by
    intro n
    obtain ⟨_, ⟨x, rfl⟩, h⟩ := exists_lt_of_lt_csSup (range_nonempty f)
      (sub_lt_self M (show 0 < 1 / ((n : ℝ) + 1) by positivity))
    exact ⟨x, h⟩
  choose u hu using hex
  obtain ⟨v, x, ⟨φ, hφ, hv⟩, hx⟩ := hc u
  have hs : Tendsto (fun n => M - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 M) := by
    simpa using (tendsto_const_nhds (x := M)).sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  have hl : Tendsto (f ∘ v) atTop (𝓝 (f x)) :=
    convergenceBridge.mp (continuousPreservesTail hf hx)
  have hmax : M ≤ f x :=
    le_of_tendsto_of_tendsto' hs hl (fun n => by rw [Function.comp_apply, hv]; exact (hu _).le)
  exact ⟨x, fun y => (le_csSup hbound (mem_range_self y)).trans hmax⟩

theorem proposition_2_3_2 (hd : MetricLaws d) (hc : CompactIn d) (hf : ContinuousIn d RealDistance f) :
    (∃ M : ℝ, 0 < M ∧ ∀ x, |f x| ≤ M) ∧
      (Nonempty X → (∃ x, ∀ y, f y ≤ f x) ∧ ∃ x, ∀ y, f x ≤ f y) := by
  refine ⟨compactBound hc hf, fun h => ⟨compactMaximum hc hf, ?_⟩⟩
  have hneg := (corollary_2_2_3_b hd hf hf (-1)).2.2.2.2.2.1
  obtain ⟨x, hx⟩ := compactMaximum hc hneg
  exact ⟨x, fun y => by simpa using hx y⟩

abbrev MaximumPrinciple := @proposition_2_3_2
abbrev exercise_2_3_2 := @proposition_2_3_2
abbrev VerifyMaximumPrinciple := @exercise_2_3_2

theorem remark_2_3_3 :
    ¬ CompactIn RealDistance ∧ ContinuousIn RealDistance RealDistance id ∧
      ¬ (∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |id x| ≤ M) ∧
      ¬ (∃ x : ℝ, ∀ y, id y ≤ id x) ∧ ¬ (∃ x : ℝ, ∀ y, id x ≤ id y) := by
  have hf : ContinuousIn RealDistance RealDistance id := continuousBridge.mpr continuous_id
  have hu : ¬ (∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |id x| ≤ M) := by
    rintro ⟨M, _, h⟩
    exact (lt_add_one M).not_ge ((le_abs_self _).trans (h (M + 1)))
  exact ⟨fun hc => hu (compactBound hc hf), hf, hu,
    fun ⟨x, hx⟩ => (lt_add_one x).not_ge (hx (x + 1)),
    fun ⟨x, hx⟩ => (sub_lt_self x zero_lt_one).not_ge (hx (x - 1))⟩

abbrev NoncompactExtremaFailure := remark_2_3_3

end

end Tao.Analysis2.Chapter02

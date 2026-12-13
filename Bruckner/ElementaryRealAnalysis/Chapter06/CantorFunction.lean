import Bruckner.ElementaryRealAnalysis.Chapter04.CountableCantor
import Bruckner.ElementaryRealAnalysis.Chapter06.CantorFunctionConstruction
import Bruckner.ElementaryRealAnalysis.Chapter06.Density
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.MonotoneContinuity

/-! ## §6.5.3 — The devil's staircase and Exercise 6.5.11 (PDF 391–393)

Density and monotonicity imply continuity, including at zero and one.
Consequently the open steps extend over their endpoints, and the compact
image of the Cantor set contains the dense set of step heights.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Chapter04

noncomputable section

private lemma approximateHeight (n : ℕ) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ w : List Bool, w.length = n ∧ |y - p391_l31 w| ≤ (1 / 2 : ℝ) ^ n := by
  induction n generalizing y with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    rw [p391_l31, pow_zero, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  | succ n ih =>
    by_cases h : y ≤ 1 / 2
    · obtain ⟨w, hw, he⟩ := ih (2 * y) ⟨by linarith [hy.1], by linarith⟩
      refine ⟨false :: w, by simp [hw], ?_⟩
      rw [abs_le] at he
      rw [abs_le, p391_l31, pow_succ]
      constructor <;> norm_num <;> linarith [he.1, he.2]
    · obtain ⟨w, hw, he⟩ := ih (2 * y - 1) ⟨by linarith, by linarith [hy.2]⟩
      refine ⟨true :: w, by simp [hw], ?_⟩
      rw [abs_le] at he
      rw [abs_le, p391_l31, pow_succ]
      constructor <;> norm_num <;> linarith [he.1, he.2]

theorem exercise_6_5_11_a : closure (CantorFunction '' CantorGapOpenSet) = Icc 0 1 := by
  refine Subset.antisymm (closure_minimal ?_ isClosed_Icc) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact p392_l06 (Ioo_subset_Icc_self hx.1)
  · intro y hy
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    obtain ⟨w, _, hw⟩ := approximateHeight n y hy
    obtain ⟨x, hx⟩ := (p391_l32 w).1
    refine ⟨p391_l31 w, ⟨x, (p391_l32 w).2 hx, p391_l33 w hx⟩, ?_⟩
    rw [Real.dist_eq]
    exact hw.trans_lt hn

abbrev CantorStepValuesAreDense := exercise_6_5_11_a

theorem exercise_6_5_11_c : ContinuousOn CantorFunction (Icc 0 1) := by
  let f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun x => ⟨CantorFunction x, p392_l06 x.property⟩
  have hm : Monotone f := fun x y hxy => exercise_6_5_11_b x.property y.property hxy
  have hd : DenseRange f := by
    rw [DenseRange, Subtype.dense_iff]
    refine (le_of_eq exercise_6_5_11_a.symm).trans (closure_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    let t : Icc (0 : ℝ) 1 := ⟨x, Ioo_subset_Icc_self hx.1⟩
    exact ⟨f t, ⟨t, rfl⟩, rfl⟩
  exact continuousOn_iff_continuous_restrict.mpr
    (continuous_subtype_val.comp (hm.continuous_of_denseRange hd))

abbrev CantorFunctionContinuousByDenseMonotoneRange := exercise_6_5_11_c

theorem p392_l12 (w : List Bool) :
    EqOn CantorFunction (fun _ => CantorStepHeight w)
      (Icc (cantorGapPoint w (1 / 3)) (cantorGapPoint w (2 / 3))) := by
  obtain ⟨hl, hm, hr⟩ := cantorGapBounds w
  intro x hx
  have hI : x ∈ Icc (0 : ℝ) 1 := ⟨hl.le.trans hx.1, hx.2.trans hr.le⟩
  have hs : CantorGapInterval w ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => Ioo_subset_Icc_self ((p391_l32 w).2 ht).1
  have hcl : x ∈ closure (CantorGapInterval w) := by
    rwa [CantorGapInterval, cantorGapInterval, closure_Ioo hm.ne]
  exact ((exercise_6_5_11_c x hI).mono hs).eq_const_of_mem_closure hcl
    (fun _ ht => p391_l33 w ht)

abbrev CantorStepsIncludeBothEndpoints := p392_l12

private lemma zeroTwoPrefix (w : List Bool) (a : ℕ → Fin 3)
    (ha : ∀ i, a i = 0 ∨ a i = 2) :
    ∀ i, CantorGapDigits w a i = 0 ∨ CantorGapDigits w a i = 2 := by
  induction w with
  | nil => exact ha
  | cons b w ih =>
    intro i
    cases i with
    | zero => cases b <;> simp [CantorGapDigits, cantorGapDigits, ternaryStart]
    | succ i => exact ih i

/-- Either expansion of either endpoint gives the same step height. The
membership argument uses the *existence* of a zero/two expansion. -/
theorem p392_l12_endpoints (w : List Bool) (a : ℕ → Fin 3)
    (ha : (a = CantorGapDigits w (TernaryStart 0 (fun _ => 2)) ∨
           a = CantorGapDigits w (TernaryStart 1 (fun _ => 0))) ∨
          (a = CantorGapDigits w (TernaryStart 2 (fun _ => 0)) ∨
           a = CantorGapDigits w (TernaryStart 1 (fun _ => 2)))) :
    Real.ofDigits a ∈ cantorSet ∧ CantorFunction (Real.ofDigits a) = CantorStepHeight w := by
  have h := (cantorGapBounds w).2.1.le
  rcases ha with hl | hr
  · rw [(p389_l30 w a).1.mpr hl]
    refine ⟨(note_4_6_5 _).mpr ?_, p392_l12 w (left_mem_Icc.mpr h)⟩
    refine ⟨CantorGapDigits w (TernaryStart 0 (fun _ => 2)),
      zeroTwoPrefix w _ ?_, (p389_l30 w _).1.mpr (Or.inl rfl)⟩
    intro i
    cases i <;> simp [TernaryStart, ternaryStart]
  · rw [(p389_l30 w a).2.mpr hr]
    refine ⟨(note_4_6_5 _).mpr ?_, p392_l12 w (right_mem_Icc.mpr h)⟩
    refine ⟨CantorGapDigits w (TernaryStart 2 (fun _ => 0)),
      zeroTwoPrefix w _ ?_, (p389_l30 w _).2.mpr (Or.inl rfl)⟩
    intro i
    cases i <;> simp [TernaryStart, ternaryStart]

abbrev CantorStepValueIndependentOfEndpointExpansion := p392_l12_endpoints

theorem exercise_6_5_11_d :
    CantorFunction '' cantorSet = Icc 0 1 ∧ ¬ cantorSet.Countable := by
  have hs : CantorFunction '' CantorGapOpenSet ⊆ CantorFunction '' cantorSet := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, _⟩ := (p392_l04_gaps.2 x).mp hx
    have h := p392_l12_endpoints w (CantorGapDigits w (TernaryStart 1 (fun _ => 0)))
      (Or.inl (Or.inr rfl))
    exact ⟨_, h.1, h.2.trans (p391_l33 w hw).symm⟩
  have hc := (isCompact_cantorSet.image_of_continuousOn
    (exercise_6_5_11_c.mono cantorSet_subset_unitInterval)).isClosed
  have he : CantorFunction '' cantorSet = Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact p392_l06 (cantorSet_subset_unitInterval hx)
    · rw [← exercise_6_5_11_a]
      exact closure_minimal hs hc
  refine ⟨he, ?_⟩
  intro hk
  obtain ⟨y, hy, hy'⟩ := ((hk.image CantorFunction).dense_compl ℝ).exists_between
    (show (0 : ℝ) < 1 by norm_num)
  apply hy
  rw [he]
  exact Ioo_subset_Icc_self hy'

abbrev CantorFunctionCoversUnitIntervalOnUncountableCantorSet := exercise_6_5_11_d

theorem p392_l07 :
    DenseIn (CantorFunction '' CantorGapOpenSet) (Icc 0 1) ∧
    MonotoneOn CantorFunction (Icc 0 1) ∧ ContinuousOn CantorFunction (Icc 0 1) ∧
    CantorFunction '' cantorSet = Icc 0 1 :=
  ⟨exercise_6_5_11_a.symm.le, exercise_6_5_11_b, exercise_6_5_11_c, exercise_6_5_11_d.1⟩

abbrev CantorFunctionFourConstructionChecks := p392_l07

theorem p391_l26 :
    ContinuousOn CantorFunction (Icc 0 1) ∧ MonotoneOn CantorFunction (Icc 0 1) ∧
    CantorFunction 0 = 0 ∧ CantorFunction 1 = 1 ∧
    ∀ w, EqOn CantorFunction (fun _ => CantorStepHeight w) (CantorGapInterval w) := by
  refine ⟨exercise_6_5_11_c, exercise_6_5_11_b, p392_l05.1, ?_, p391_l33⟩
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm : (1 : ℝ) ∈ CantorFunction '' cantorSet := exercise_6_5_11_d.1.symm ▸ h₁
  obtain ⟨x, hx, he⟩ := hm
  have h := cantorSet_subset_unitInterval hx
  exact le_antisymm (p392_l06 h₁).2 (he.ge.trans (exercise_6_5_11_b h h₁ h.2))

abbrev DevilsStaircaseProperties := p391_l26

/-- Every intermediate height of a strict rise is attained on the Cantor
set strictly between the two given arguments. -/
theorem p392_l13 {x y z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Ioo (CantorFunction x) (CantorFunction y)) :
    ∃ t ∈ cantorSet ∩ Ioo x y, CantorFunction t = z := by
  have hz' : z ∈ Icc (0 : ℝ) 1 :=
    ⟨(p392_l06 hx).1.trans hz.1.le, hz.2.le.trans (p392_l06 hy).2⟩
  rw [← exercise_6_5_11_d.1] at hz'
  obtain ⟨t, ht, rfl⟩ := hz'
  have ht' := cantorSet_subset_unitInterval ht
  exact ⟨t, ⟨ht, lt_of_not_ge fun h => hz.1.not_ge (exercise_6_5_11_b ht' hx h),
    lt_of_not_ge fun h => hz.2.not_ge (exercise_6_5_11_b hy ht' h)⟩, rfl⟩

abbrev EveryIntermediateRiseOccursOnCantorSet := @p392_l13

theorem p391_l30 :
    EqOn CantorFunction (fun _ => 1 / 2) (Ioo (1 / 3) (2 / 3)) ∧
    EqOn CantorFunction (fun _ => 1 / 4) (Ioo (1 / 9) (2 / 9)) ∧
    EqOn CantorFunction (fun _ => 3 / 4) (Ioo (7 / 9) (8 / 9)) := by
  have h := And.intro (p391_l33 []) (And.intro (p391_l33 [false]) (p391_l33 [true]))
  norm_num [CantorGapInterval, cantorGapInterval, cantorGapPoint, CantorStepHeight, p391_l31]
    at h ⊢ <;> exact h

abbrev CantorFirstThreePlateaus := p391_l30

theorem figure_6_2 :
    EqOn CantorFunction (fun _ => 1 / 2) (Icc (1 / 3) (2 / 3)) ∧
    EqOn CantorFunction (fun _ => 1 / 4) (Icc (1 / 9) (2 / 9)) ∧
    EqOn CantorFunction (fun _ => 3 / 4) (Icc (7 / 9) (8 / 9)) ∧
    EqOn CantorFunction (fun _ => 1 / 8) (Icc (1 / 27) (2 / 27)) ∧
    EqOn CantorFunction (fun _ => 3 / 8) (Icc (7 / 27) (8 / 27)) ∧
    EqOn CantorFunction (fun _ => 5 / 8) (Icc (19 / 27) (20 / 27)) ∧
    EqOn CantorFunction (fun _ => 7 / 8) (Icc (25 / 27) (26 / 27)) := by
  have h₀ := p392_l12 []
  have h₁ := p392_l12 [false]
  have h₂ := p392_l12 [true]
  have h₃ := And.intro (p392_l12 [false, false]) (And.intro (p392_l12 [false, true])
    (And.intro (p392_l12 [true, false]) (p392_l12 [true, true])))
  norm_num [cantorGapPoint, CantorStepHeight, p391_l31] at h₀ h₁ h₂ h₃ ⊢
  exact ⟨h₀, h₁, h₂, h₃⟩

abbrev CantorFunctionFirstThreeStageGraph := figure_6_2

end

end Bruckner.ElementaryRealAnalysis.Chapter06

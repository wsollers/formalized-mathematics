import Bartle.RealAnalysis.AppendixC.LocalGauge

namespace Bartle.RealAnalysis.AppendixC
noncomputable section
open Chapter05 Chapter07 Set MeasureTheory
open scoped Classical

variable {a b ε M : ℝ} {P : Panels} {f : ℝ → ℝ} {u v : ℕ → ℝ}

def partSum (C : Panel → Prop) (k : Panel → ℝ) (P : Panels) :=
  weighted (fun I => if C I then k I else 0) P

theorem p362_l11 (C : Panel → Prop) (k : Panel → ℝ) (P : Panels) :
    Disjoint {I : Panel | I ∈ P ∧ ¬ C I} {I : Panel | I ∈ P ∧ C I} ∧
    {I : Panel | I ∈ P ∧ ¬ C I} ∪ {I : Panel | I ∈ P ∧ C I} = {I | I ∈ P} ∧
    weighted k P = partSum (fun I => ¬ C I) k P + partSum C k P := by
  refine ⟨disjoint_left.mpr (fun _ h j => h.2 j.2), ?_, ?_⟩
  · ext I
    by_cases h : C I <;> simp [h]
  induction P with
  | nil => simp [weighted, partSum]
  | cons I P ih =>
    simp only [partSum, weighted, List.map_cons, List.sum_cons] at *
    rw [ih]
    by_cases h : C I <;> simp only [h, not_true_eq_false, not_false_eq_true,
      if_true, if_false, zero_mul] <;> ring

theorem partBound (p : Chain a b P) (C : Panel → Prop) (k : Panel → ℝ) (r : ℝ)
    (h : ∀ I ∈ P, C I → k I ≤ r) : partSum C k P ≤ r * lengths C P := by
  rw [partSum, lengths, ← weightedScale]
  apply weightedMono p
  intro I i
  by_cases j : C I
  · simpa [flag, j] using h I i j
  simp [flag, j]

def occupied (C : Panel → Prop) (P : Panels) :=
  {x | ∃ I ∈ P, C I ∧ x ∈ Ioc I.l I.r}

theorem occupiedIn (C : Panel → Prop) (p : Chain a b P) : occupied C P ⊆ Ioc a b := by
  rintro x ⟨I, i, _, h⟩
  have s := (panelIn p I i).2.2
  exact ⟨(s (left_mem_Icc.mpr (panelIn p I i).1.le)).1.trans_lt h.1,
    (s (Ioc_subset_Icc_self h)).2⟩

theorem occupiedVolume (C : Panel → Prop) (p : Chain a b P) :
    MeasurableSet (occupied C P) ∧ volume (occupied C P) = ENNReal.ofReal (lengths C P) := by
  induction p with
  | @single a b t _ _ =>
    by_cases h : C ⟨a, b, t⟩
    · have e : occupied C [⟨a, b, t⟩] = Ioc a b := by ext; simp [occupied, h]
      rw [e]
      exact ⟨measurableSet_Ioc, by simp [lengths, flag, h, Real.volume_Ioc]⟩
    have e : occupied C [⟨a, b, t⟩] = ∅ := by ext; simp [occupied, h]
    rw [e]
    simp [lengths, flag, h]
  | @join a b c P Q p q L R =>
    have e : occupied C (P ++ Q) = occupied C P ∪ occupied C Q := by
      ext x
      simp [occupied, or_and_right, exists_or]
    have d : Disjoint (occupied C P) (occupied C Q) :=
      disjoint_left.mpr fun _ i j => (occupiedIn C q j).1.not_ge (occupiedIn C p i).2
    rw [e, measure_union d R.1, L.2, R.2,
      show lengths C (P ++ Q) = lengths C P + lengths C Q from weightedAppend _ _ _,
      ENNReal.ofReal_add (lengthsNonneg C p) (lengthsNonneg C q)]
    exact ⟨L.1.union R.1, rfl⟩

theorem p362_l16 {D : Set ℝ} (p : Chain a b P) (s : strictCover D u v (ε / (2 * M)))
    (h : ∀ I ∈ P, I.tag ∈ D → I.span ⊆ ⋃ n, Ioo (u n) (v n)) :
    lengths (fun I => I.tag ∈ D) P < ε / (2 * M) := by
  let C := fun I : Panel => I.tag ∈ D
  have w : occupied C P ⊆ ⋃ n, Ioo (u n) (v n) := by
    rintro x ⟨I, i, j, hx⟩
    exact h I i j (Ioc_subset_Icc_self hx)
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (lengthsNonneg C p)).mp
  rw [← (occupiedVolume C p).2]
  refine (measure_mono w).trans_lt ((measure_iUnion_le _).trans_lt ?_)
  simpa only [Real.volume_Ioo] using s.2.2

theorem p362_l19 (p : Chain a b P) (C : Panel → Prop)
    (good : ∀ I ∈ P, ¬ C I → spread f I ≤ ε)
    (bad : ∀ I ∈ P, C I → spread f I ≤ 2 * M) :
    weighted (spread f) P ≤
      ε * lengths (fun I => ¬ C I) P + (2 * M) * lengths C P := by
  rw [(p362_l11 C (spread f) P).2.2]
  exact add_le_add (partBound p _ _ _ good) (partBound p _ _ _ bad)

theorem p362_l27 (N : Null (exceptions f a b)) (he : 0 < ε)
    (hM : 0 < M) (m : ∀ x ∈ Icc a b, |f x| ≤ M) :
    ∃ γ, Gauge γ a b ∧ ∀ P, Chain a b P → Fine γ P →
      weighted (spread f) P < ε * (b - a + 1) := by
  obtain ⟨u, v, s⟩ := p361_l53 N he hM
  obtain ⟨δ, g, H⟩ := p362_l08 he hM m s.2.1
  refine ⟨fun t => δ t / 2, fun t ht => half_pos (g t ht), fun P p q => ?_⟩
  let C := fun I : Panel => I.tag ∈ exceptions f a b
  have B : Bnd f a b := ⟨M, hM, m⟩
  have D (I) (i : I ∈ P) := p362_l15 B g H p q i
  have d : lengths C P < ε / (2 * M) := p362_l16 p s fun I i j => ((D I i).2 j).2
  have c : lengths (fun I => ¬ C I) P ≤ b - a := by
    have w := weightedMono p (g := flag (fun I => ¬ C I)) (h := fun _ => 1)
      (by intro I _; unfold flag; split <;> norm_num)
    rw [weightedConst p, one_mul] at w
    exact w
  refine (p362_l19 (f := f) (ε := ε) (M := M) p C (fun I i => (D I i).1)
    (fun I i j => ((D I i).2 j).1)).trans_lt ?_
  calc
    _ < ε * (b - a) + 2 * M * (ε / (2 * M)) :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left c he.le)
        (mul_lt_mul_of_pos_left d (by positivity))
    _ = _ := by rw [mul_div_cancel₀ _ (show 2 * M ≠ 0 by positivity)]; ring

theorem p362_l28 (l : a < b) (B : Bnd f a b) (N : Null (exceptions f a b)) : R f a b := by
  apply p360_l22 l B
  obtain ⟨M, hM, m⟩ := B
  intro ε he
  have w : 0 < b - a + 1 := by linarith
  obtain ⟨γ, g, H⟩ := p362_l27 N (div_pos he w) hM m
  obtain ⟨P, p, q⟩ := theorem_5_5_5 l g
  have t := H P p q
  rw [div_mul_cancel₀ _ w.ne'] at t
  exact ⟨P, p, by linarith⟩

abbrev ComplementaryTagClasses := @p362_l11
abbrev WidthOfCoveredCells := @p362_l16
abbrev TwoClassSpreadEstimate := @p362_l19
abbrev UniformGaugeSpreadBudget := @p362_l27
abbrev SufficiencyByGordonGauge := @p362_l28

end
end Bartle.RealAnalysis.AppendixC

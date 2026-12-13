import Bruckner.ElementaryRealAnalysis.Chapter06.CantorArithmeticIntervals
import Bruckner.ElementaryRealAnalysis.Chapter06.CantorClassification
import Bruckner.ElementaryRealAnalysis.Chapter07.CantorDerivativeWave
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! §7.4, Exercise 7.4.2(b–e), PDF 444–445 (printed 422–423).
The graph lies on the axis on `P` and at 0 and 1. Between successive gap
endpoints the waves cross the axis infinitely often at both ends, inside
the two quartic envelopes. The zero extension also treats the two possible
exterior gaps when `P` does not contain one or both ends of the unit interval. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set Chapter06 CantorDerivativeProof
open scoped Topology

noncomputable section

/-- Index `n` represents interval number `n + 1` in the book. -/
structure cantorGapListing (P : Set ℝ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  lt : ∀ n, a n < b n
  separate : ∀ i j, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))
  cover : Ioo (0 : ℝ) 1 \ P = ⋃ n, Ioo (a n) (b n)

abbrev CantorGapListing := cantorGapListing

variable {P : Set ℝ}

theorem cantorGapListing_exists (hP : IsRealCantorSet P) (hs : P ⊆ Icc 0 1) :
    Nonempty (CantorGapListing P) := by
  have hc := hP.2.2.1.closed
  have hu : ¬ (closure (Ioo (0 : ℝ) 1 \ P) \ (Ioo (0 : ℝ) 1 \ P)).Countable := by
    rw [CantorArithmeticProof.gapClosure hc hP.2.2.2]
    intro h
    exact exercise_6_5_5 P hP (h.mono (show P ⊆ Icc 0 1 \ (Ioo 0 1 \ P) from fun _ hx => ⟨hs hx, fun hy => hy.2 hx⟩))
  obtain ⟨a, b, hl, hd, he, _⟩ := CantorArithmeticProof.gapListing
    (isOpen_Ioo.sdiff hc) (sdiff_subset.trans Ioo_subset_Icc_self) hu
  exact ⟨⟨a, b, hl, hd, he⟩⟩

abbrev EveryRealCantorSubsetHasAGapListing := @cantorGapListing_exists

variable (D : CantorGapListing P)

def cantorPatch (D : CantorGapListing P) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ n, x ∈ Ioo (D.a n) (D.b n) then
    gapWave (D.a h.choose) (D.b h.choose) x else 0

abbrev CantorPatch := @cantorPatch

private theorem gap_iff {x : ℝ} :
    x ∈ Ioo (0 : ℝ) 1 \ P ↔ ∃ n, x ∈ Ioo (D.a n) (D.b n) := by
  rw [D.cover, mem_iUnion]

private theorem patch_on {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (D.a n) (D.b n)) :
    cantorPatch D x = gapWave (D.a n) (D.b n) x := by
  classical
  have h : ∃ i, x ∈ Ioo (D.a i) (D.b i) := ⟨n, hx⟩
  have he : h.choose = n := by
    by_contra hn
    exact disjoint_left.mp (D.separate _ _ hn) h.choose_spec hx
  rw [cantorPatch, dif_pos h, he]

private theorem patch_near {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (D.a n) (D.b n)) :
    cantorPatch D =ᶠ[𝓝 x] gapWave (D.a n) (D.b n) :=
  eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy => patch_on D hy

private theorem patch_off {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1 \ P) : cantorPatch D x = 0 := by
  classical
  rw [cantorPatch, dif_neg (mt (gap_iff D).mpr hx)]

private theorem outside_gap {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1 \ P) (n : ℕ) :
    x ≤ D.a n ∨ D.b n ≤ x := by
  rcases le_or_gt x (D.a n) with h | h
  · exact .inl h
  exact .inr (le_of_not_gt fun h' => hx ((gap_iff D).mpr ⟨n, h, h'⟩))

private theorem patch_trap {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1 \ P) (y : ℝ) :
    |cantorPatch D y| ≤ (y - x) ^ 2 := by
  by_cases hy : y ∈ Ioo (0 : ℝ) 1 \ P
  · obtain ⟨n, hn⟩ := (gap_iff D).mp hy
    have hs : Icc (D.a n) (D.b n) ⊆ Icc (0 : ℝ) 1 := by
      rw [← closure_Ioo (D.lt n).ne]
      exact closure_minimal (fun z hz => Ioo_subset_Icc_self
        ((gap_iff D).mpr ⟨n, hz⟩).1) isClosed_Icc
    have ha := (hs (left_mem_Icc.mpr (D.lt n).le)).1
    have hb := (hs (right_mem_Icc.mpr (D.lt n).le)).2
    have hu (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) : (y - w) ^ 2 ≤ 1 := by
      have h : (y - w) ^ 2 ≤ (1 : ℝ) ^ 2 := by
        apply sq_le_sq' <;> linarith [hy.1.1, hy.1.2, hw.1, hw.2]
      simpa using h
    rw [patch_on D hn]
    obtain ⟨_, _, _, _, _, _, _, hw⟩ := exercise_7_4_2_a (D.lt n)
    refine (hw y (Ioo_subset_Icc_self hn)).1.trans ?_
    rcases outside_gap D hx n with hl | hr
    · refine (mul_le_of_le_one_right (sq_nonneg _) (hu (D.b n) ⟨ha.trans (D.lt n).le, hb⟩)).trans ?_
      apply sq_le_sq' <;> linarith [hn.1]
    · refine (mul_le_of_le_one_left (sq_nonneg _) (hu (D.a n) ⟨ha, (D.lt n).le.trans hb⟩)).trans ?_
      rw [sq_le_sq, abs_of_neg (sub_neg.mpr hn.2),
        abs_of_neg (sub_neg.mpr (hn.2.trans_le hr))]
      linarith
  rw [patch_off D hy, abs_zero]
  exact sq_nonneg _

theorem exercise_7_4_2_b :
    (∀ x ∈ P ∪ {0, 1}, cantorPatch D x = 0 ∧ ∀ y, |cantorPatch D y| ≤ (y - x) ^ 2) ∧
    (∀ n, EqOn (cantorPatch D) (gapWave (D.a n) (D.b n)) (Ioo (D.a n) (D.b n)) ∧
      (∀ x ∈ Ioo (D.a n) (D.b n),
        |cantorPatch D x| ≤ (x - D.a n) ^ 2 * (x - D.b n) ^ 2) ∧
      ∀ l ∈ ({𝓝[>] (D.a n), 𝓝[<] (D.b n)} : Set (Filter ℝ)),
        (∃ᶠ x in l, 0 < cantorPatch D x) ∧ (∃ᶠ x in l, cantorPatch D x < 0) ∧
        (∃ᶠ x in l, cantorPatch D x = 0)) := by
  constructor
  · intro x hx
    have ho : x ∉ Ioo (0 : ℝ) 1 \ P := by
      intro h
      rcases hx with hp | he
      · exact h.2 hp
      simp only [mem_insert_iff, mem_singleton_iff] at he
      rcases he with rfl | rfl
      · exact (lt_irrefl _) h.1.1
      · exact (lt_irrefl _) h.1.2
    exact ⟨patch_off D ho, patch_trap D ho⟩
  intro n
  refine ⟨fun _ hx => patch_on D hx, ?_, ?_⟩
  · intro x hx
    rw [patch_on D hx]
    obtain ⟨_, _, _, _, _, _, _, hw⟩ := exercise_7_4_2_a (D.lt n)
    exact (hw x (Ioo_subset_Icc_self hx)).1
  intro l hl
  obtain ⟨hp, hn, hz⟩ := gapSigns (D.lt n) l hl
  have he : cantorPatch D =ᶠ[l] gapWave (D.a n) (D.b n) := by
    have hi : Ioo (D.a n) (D.b n) ∈ l := by
      simp only [mem_insert_iff, mem_singleton_iff] at hl
      rcases hl with rfl | rfl
      · exact Ioo_mem_nhdsGT (D.lt n)
      · exact Ioo_mem_nhdsLT (D.lt n)
    exact eventually_of_mem hi fun _ hx => patch_on D hx
  exact ⟨(hp.and_eventually he).mono fun _ h => h.2.symm ▸ h.1,
    (hn.and_eventually he).mono fun _ h => h.2.symm ▸ h.1,
    (hz.and_eventually he).mono fun _ h => h.2.trans h.1⟩

abbrev GraphOfThePatchedCantorWaves := @exercise_7_4_2_b

private theorem patch_flat {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1 \ P) :
    HasDerivAt (cantorPatch D) 0 x := by
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), |cantorPatch D (t + x)| ≤ t ^ 2 :=
    Eventually.of_forall fun t => by simpa using patch_trap D hx (t + x)
  have hd := (example_7_5 (f := fun t => cantorPatch D (t + x)) ht).2
  have hs := (hasDerivAt_id' x).sub_const x
  simpa only [Function.comp_def, sub_add_cancel, zero_mul] using
    hd.comp_of_eq x hs (sub_self x).symm

theorem exercise_7_4_2_c :
    DifferentiableOn ℝ (cantorPatch D) (Icc 0 1) ∧ Differentiable ℝ (cantorPatch D) := by
  suffices h : Differentiable ℝ (cantorPatch D) from ⟨h.differentiableOn, h⟩
  intro x
  by_cases hx : x ∈ Ioo (0 : ℝ) 1 \ P
  · obtain ⟨n, hn⟩ := (gap_iff D).mp hx
    have hd := (exercise_7_4_2_a (D.lt n)).1.differentiableAt (Icc_mem_nhds hn.1 hn.2)
    exact (hd.hasDerivAt.congr_of_eventuallyEq (patch_near D hn)).differentiableAt
  exact (patch_flat D hx).differentiableAt

abbrev PatchedCantorWavesAreDifferentiable := @exercise_7_4_2_c

theorem exercise_7_4_2_d (hs : P ⊆ Icc 0 1) :
    ∀ x ∈ P, HasDerivAt (cantorPatch D) 0 x ∧ deriv (cantorPatch D) x = 0 ∧
      derivWithin (cantorPatch D) (Icc 0 1) x = 0 := by
  intro x hx
  have hd := patch_flat D (x := x) (fun h => h.2 hx)
  exact ⟨hd, hd.deriv, hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x (hs hx))⟩

abbrev PatchedDerivativeVanishesOnTheCantorSet := @exercise_7_4_2_d

private theorem large_slope {l : Filter ℝ} {f : ℝ → ℝ}
    (h : limsup (fun y => (f y : EReal)) l = 1) : ∃ᶠ y in l, 1 / 2 < f y := by
  intro hn
  have hu : ∀ᶠ y in l, (f y : EReal) ≤ (↑((1 : ℝ) / 2) : EReal) :=
    hn.mono fun _ hy => EReal.coe_le_coe_iff.mpr (le_of_not_gt hy)
  have he : (1 : EReal) ≤ (↑((1 : ℝ) / 2) : EReal) := by
    rw [← h]
    exact limsup_le_of_le (h := hu)
  have : (1 : ℝ) ≤ 1 / 2 := EReal.coe_le_coe_iff.mp he
  norm_num at this

private theorem near_large_slope (hP : IsRealCantorSet P) (hs : P ⊆ Icc 0 1)
    {x : ℝ} (hx : x ∈ P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ Icc (0 : ℝ) 1, dist z x < δ ∧ 1 / 2 < deriv (cantorPatch D) z := by
  have hc : x ∈ closure (Ioo (0 : ℝ) 1 \ P) := by
    rw [CantorArithmeticProof.gapClosure hP.2.2.1.closed hP.2.2.2]
    exact hs hx
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hc δ hδ
  obtain ⟨n, hn⟩ := (gap_iff D).mp hy
  rw [Real.dist_eq, abs_lt] at hd
  obtain ⟨_, _, _, _, _, hl, hr, _⟩ := exercise_7_4_2_a (D.lt n)
  obtain ⟨z, hz, hz', hder⟩ : ∃ z ∈ Ioo (D.a n) (D.b n),
      dist z x < δ ∧ 1 / 2 < deriv (gapWave (D.a n) (D.b n)) z := by
    rcases outside_gap D (x := x) (fun h => h.2 hx) n with ha | hb
    · obtain ⟨z, hder, hz⟩ := ((large_slope hl.1).and_eventually
        (eventually_mem_set.mpr (Ioo_mem_nhdsGT hn.1))).exists
      refine ⟨z, ⟨hz.1, hz.2.trans hn.2⟩, ?_, hder⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2, hd.1]
    · obtain ⟨z, hder, hz⟩ := ((large_slope hr.1).and_eventually
        (eventually_mem_set.mpr (Ioo_mem_nhdsLT hn.2))).exists
      refine ⟨z, ⟨hn.1.trans hz.1, hz.2⟩, ?_, hder⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2, hd.2]
  refine ⟨z, Ioo_subset_Icc_self ((gap_iff D).mpr ⟨n, hz⟩).1, hz', ?_⟩
  rw [(patch_near D hz).deriv_eq]
  exact hder

theorem exercise_7_4_2_e (hP : IsRealCantorSet P) (hs : P ⊆ Icc 0 1) :
    ∀ x ∈ P, ¬ ContinuousWithinAt (derivWithin (cantorPatch D) (Icc 0 1)) (Icc 0 1) x ∧
      ¬ ContinuousWithinAt (deriv (cantorPatch D)) (Icc 0 1) x := by
  intro x hx
  have hn : ¬ ContinuousWithinAt (deriv (cantorPatch D)) (Icc 0 1) x := by
    intro hc
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp hc (1 / 2) (by norm_num)
    obtain ⟨z, hz, hd, hl⟩ := near_large_slope D hP hs hx hδ
    have h := hb hz hd
    rw [(exercise_7_4_2_d D hs x hx).2.1, Real.dist_eq, sub_zero] at h
    exact (not_lt_of_ge hl.le) ((le_abs_self _).trans_lt h)
  refine ⟨fun hc => hn (hc.congr_of_mem ?_ (hs hx)), hn⟩
  intro y hy
  exact (((exercise_7_4_2_c D).2 y).derivWithin (uniqueDiffOn_Icc_zero_one y hy)).symm

abbrev PatchedDerivativeIsDiscontinuousThroughoutTheCantorSet := @exercise_7_4_2_e

theorem cantorPatch_exists (hP : IsRealCantorSet P) (hs : P ⊆ Icc 0 1) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧
      ∀ x ∈ P, g x = 0 ∧ deriv g x = 0 ∧ ¬ ContinuousWithinAt (deriv g) (Icc 0 1) x := by
  obtain ⟨L⟩ := cantorGapListing_exists hP hs
  refine ⟨cantorPatch L, (exercise_7_4_2_c L).2, fun x hx => ?_⟩
  exact ⟨((exercise_7_4_2_b L).1 x (Or.inl hx)).1, (exercise_7_4_2_d L hs x hx).2.1,
    (exercise_7_4_2_e L hP hs x hx).2⟩

abbrev DifferentiableWitnessForEveryRealCantorSubset := @cantorPatch_exists

end

end Bruckner.ElementaryRealAnalysis.Chapter07

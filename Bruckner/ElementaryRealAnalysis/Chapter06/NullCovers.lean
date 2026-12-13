import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! ## §6.8 — Null sets by covers (PDF 408–409, 414)

Index `n` represents interval `n + 1`. The working form uses infinitely many
proper open intervals and a strict budget. The printed form is `p409_l27`.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set MeasureTheory
open scoped ENNReal

def definition_6_30 (E : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a b : ℕ → ℝ, (∀ n, a n < b n) ∧
    E ⊆ (⋃ n, Ioo (a n) (b n)) ∧ ∃ s : ℝ, HasSum (fun n => b n - a n) s ∧ s < ε

abbrev IsNullSet := definition_6_30

/-- Keep the prefix and append `(0, ε / 2^(p+1))` for `p = k + 1`. -/
theorem p408_l29 {E : Set ℝ} {N : ℕ} {a b : Fin N → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hab : ∀ i, a i < b i) (hE : E ⊆ (⋃ i, Ioo (a i) (b i)))
    (hlen : (∑ i, (b i - a i)) < ε / 2) :
    ∃ u v : ℕ → ℝ, (∀ i : Fin N, u i = a i ∧ v i = b i) ∧
      (∀ k : ℕ, u (k + N) = 0 ∧ v (k + N) = ε / 2 / 2 / 2 ^ k) ∧
      (∀ n, u n < v n) ∧ E ⊆ (⋃ n, Ioo (u n) (v n)) ∧
      HasSum (fun n => v n - u n) ((∑ i, (b i - a i)) + ε / 2) ∧
      (∑ i, (b i - a i)) + ε / 2 < ε := by
  let u (n : ℕ) := if h : n < N then a ⟨n, h⟩ else 0
  let v (n : ℕ) := if h : n < N then b ⟨n, h⟩ else ε / 2 / 2 / 2 ^ (n - N)
  have hpre (i : Fin N) : u i = a i ∧ v i = b i := by simp [u, v, i.isLt]
  have htail (k : ℕ) : u (k + N) = 0 ∧ v (k + N) = ε / 2 / 2 / 2 ^ k := by
    simp [u, v, not_lt_of_ge (Nat.le_add_left N k)]
  refine ⟨u, v, hpre, htail, ?_, ?_, ?_, by linarith⟩
  · intro n
    by_cases hn : n < N
    · simpa only [u, v, dif_pos hn] using hab ⟨n, hn⟩
    · simp only [u, v, dif_neg hn]
      positivity
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hE hx)
    exact mem_iUnion.mpr ⟨i.val, by rw [(hpre i).1, (hpre i).2]; exact hi⟩
  · have hp : (∑ i ∈ Finset.range N, (v i - u i)) = ∑ i, (b i - a i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => v i - u i) N]
      exact Finset.sum_congr rfl fun i _ => by rw [(hpre i).1, (hpre i).2]
    have ht : HasSum (fun k : ℕ => v (k + N) - u (k + N)) (ε / 2) := by
      simp only [fun k => (htail k).1, fun k => (htail k).2, sub_zero]
      exact hasSum_geometric_two' (ε / 2)
    rw [← hp, add_comm]
    exact (hasSum_nat_add_iff (f := fun i => v i - u i) N).mp ht

abbrev PadFiniteCoverWithGeometricTail := @p408_l29

theorem p409_l27 (E : Set ℝ) :
    IsNullSet E ↔ ∀ ε : ℝ, 0 < ε →
      (∃ (N : ℕ) (a b : Fin N → ℝ), (∀ i, a i < b i) ∧
        E ⊆ (⋃ i, Ioo (a i) (b i)) ∧ (∑ i, (b i - a i)) ≤ ε) ∨
      (∃ a b : ℕ → ℝ, (∀ n, a n < b n) ∧ E ⊆ (⋃ n, Ioo (a n) (b n)) ∧
        ∃ s : ℝ, HasSum (fun n => b n - a n) s ∧ s ≤ ε) := by
  constructor
  · intro h ε hε
    obtain ⟨a, b, hab, hE, s, hs, hlt⟩ := h ε hε
    exact Or.inr ⟨a, b, hab, hE, s, hs, hlt.le⟩
  · intro h ε hε
    rcases h (ε / 4) (by positivity) with
      ⟨N, a, b, hab, hE, hle⟩ | ⟨a, b, hab, hE, s, hs, hle⟩
    · obtain ⟨u, v, _, _, huv, hcov, hs, hlt⟩ := p408_l29 hε hab hE (by linarith)
      exact ⟨u, v, huv, hcov, _, hs, hlt⟩
    · exact ⟨a, b, hab, hE, s, hs, by linarith⟩

abbrev NullIffFiniteOrInfiniteOpenCovers := p409_l27

private theorem volume_zero_of_small_bounds {E : Set ℝ}
    (h : ∀ ε : ℝ, 0 < ε → volume E ≤ ENNReal.ofReal ε) : volume E = 0 := by
  apply nonpos_iff_eq_zero.mp
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  simpa only [zero_add, ENNReal.ofReal_coe_nnreal] using h ε (NNReal.coe_pos.mpr hε)

private theorem volume_le_closed_cover {E : Set ℝ} {a b : ℕ → ℝ} {s : ℝ}
    (hab : ∀ i, a i ≤ b i) (hE : E ⊆ (⋃ i, Icc (a i) (b i)))
    (hs : HasSum (fun i => b i - a i) s) : volume E ≤ ENNReal.ofReal s := by
  calc
    volume E ≤ volume (⋃ i, Icc (a i) (b i)) := measure_mono hE
    _ ≤ ∑' i, volume (Icc (a i) (b i)) := measure_iUnion_le _
    _ = ENNReal.ofReal s := by
      simp only [Real.volume_Icc]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sub_nonneg.mpr (hab i)) hs.summable,
        hs.tsum_eq]

/-- The defining infimum for Stieltjes length supplies a half-open interval.
The strict slack lets us enlarge it to an open one of exactly length `c`. -/
private theorem open_interval_of_length_lt {S : Set ℝ} {c : ℝ} (hc : 0 < c)
    (h : StieltjesFunction.id.length S < ENNReal.ofReal c) :
    ∃ a : ℝ, S ⊆ Ioo a (a + c) := by
  rw [StieltjesFunction.length_eq] at h
  simp only [iInf_lt_iff, exists_prop, StieltjesFunction.id_apply, id_eq,
    ENNReal.ofReal_lt_ofReal_iff hc] at h
  obtain ⟨a, b, hS, hlen⟩ := h
  refine ⟨a, fun x hx => ?_⟩
  have hx' := hS ⟨hx, notMem_botSet_of_lt (sub_lt_self x zero_lt_one)⟩
  exact ⟨hx'.1, hx'.2.trans_lt (by linarith)⟩

/-- No boundedness or measurability of `E` is needed. We first take a cheap
outer-measure cover; each of its sets then has finite Stieltjes length. -/
theorem definition_6_30_iff (E : Set ℝ) : IsNullSet E ↔ volume E = 0 := by
  constructor
  · intro h
    apply volume_zero_of_small_bounds
    intro ε hε
    obtain ⟨a, b, hab, hE, s, hs, hlt⟩ := h ε hε
    have hclosed : E ⊆ (⋃ i, Icc (a i) (b i)) :=
      hE.trans (iUnion_mono fun _ => Ioo_subset_Icc_self)
    exact (volume_le_closed_cover (fun i => (hab i).le) hclosed hs).trans
      (ENNReal.ofReal_le_ofReal hlt.le)
  · intro h ε hε
    have hsmall : volume E < ENNReal.ofReal (ε / 2) := by
      rw [h]
      exact ENNReal.ofReal_pos.mpr (half_pos hε)
    rw [Real.volume_val, StieltjesFunction.measure] at hsmall
    change StieltjesFunction.id.outer E < ENNReal.ofReal (ε / 2) at hsmall
    rw [StieltjesFunction.outer, OuterMeasure.ofFunction_apply] at hsmall
    obtain ⟨S, hS⟩ := iInf_lt_iff.mp hsmall
    obtain ⟨hcov, hcost⟩ := iInf_lt_iff.mp hS
    let L (n : ℕ) := StieltjesFunction.id.length (S n)
    have hfin : (∑' n, L n) ≠ ∞ := hcost.ne_top
    have hterm : ∀ n, L n ≠ ∞ := ENNReal.ne_top_of_tsum_ne_top hfin
    have htotal : (∑' n, (L n).toReal) < ε / 2 := by
      rw [← ENNReal.tsum_toReal_eq hterm]
      exact ENNReal.toReal_lt_of_lt_ofReal hcost
    let c (n : ℕ) := (L n).toReal + ε / 2 / 2 / 2 ^ n
    have hlt (n : ℕ) : (L n).toReal < c n := lt_add_of_pos_right _ (by positivity)
    have hc (n : ℕ) : 0 < c n := ENNReal.toReal_nonneg.trans_lt (hlt n)
    have hI (n : ℕ) : ∃ a : ℝ, S n ⊆ Ioo a (a + c n) := by
      apply open_interval_of_length_lt (hc n)
      exact (ENNReal.lt_ofReal_iff_toReal_lt (hterm n)).mpr (hlt n)
    choose a ha using hI
    refine ⟨a, fun n => a n + c n, fun n => lt_add_of_pos_right _ (hc n),
      hcov.trans (iUnion_mono ha), (∑' n, (L n).toReal) + ε / 2, ?_, by linarith⟩
    simpa only [add_sub_cancel_left, c] using
      (ENNReal.hasSum_toReal hfin).add (hasSum_geometric_two' (ε / 2))

abbrev IsNullSetIffVolumeZero := definition_6_30_iff

theorem p408_l15 (E : Set ℝ) : IsNullSet E ↔ volume E = 0 :=
  definition_6_30_iff E

abbrev NullIffZeroVolume := p408_l15

theorem p408_l17 (E : Set ℝ) :
    IsNullSet E ↔ ∀ ε : ℝ, 0 < ε → ∃ a b : ℕ → ℝ, (∀ n, a n ≤ b n) ∧
      E ⊆ (⋃ n, Icc (a n) (b n)) ∧ ∃ s : ℝ, HasSum (fun n => b n - a n) s ∧ s < ε := by
  constructor
  · intro h ε hε
    obtain ⟨a, b, hab, hE, s, hs, hlt⟩ := h ε hε
    exact ⟨a, b, fun n => (hab n).le, hE.trans (iUnion_mono fun _ => Ioo_subset_Icc_self),
      s, hs, hlt⟩
  · intro h
    apply (definition_6_30_iff E).mpr
    apply volume_zero_of_small_bounds
    intro ε hε
    obtain ⟨a, b, hab, hE, s, hs, hlt⟩ := h ε hε
    exact (volume_le_closed_cover hab hE hs).trans (ENNReal.ofReal_le_ofReal hlt.le)

abbrev NullIffClosedIntervalSeries := p408_l17

/-- Closed intervals may include singletons. Both alternatives and the weak
inequality from the printed definition are retained. -/
theorem exercise_6_8_13 (E : Set ℝ) :
    IsNullSet E ↔ ∀ ε : ℝ, 0 < ε →
      (∃ (N : ℕ) (a b : Fin N → ℝ), (∀ i, a i ≤ b i) ∧
        E ⊆ (⋃ i, Icc (a i) (b i)) ∧ (∑ i, (b i - a i)) ≤ ε) ∨
      (∃ a b : ℕ → ℝ, (∀ n, a n ≤ b n) ∧ E ⊆ (⋃ n, Icc (a n) (b n)) ∧
        ∃ s : ℝ, HasSum (fun n => b n - a n) s ∧ s ≤ ε) := by
  constructor
  · intro h ε hε
    obtain ⟨a, b, hab, hE, s, hs, hlt⟩ := (p408_l17 E).mp h ε hε
    exact Or.inr ⟨a, b, hab, hE, s, hs, hlt.le⟩
  · intro h
    apply (definition_6_30_iff E).mpr
    apply volume_zero_of_small_bounds
    intro ε hε
    rcases h ε hε with ⟨N, a, b, hab, hE, hle⟩ | ⟨a, b, hab, hE, s, hs, hle⟩
    · calc
        volume E ≤ volume (⋃ i, Icc (a i) (b i)) := measure_mono hE
        _ ≤ ∑ i, volume (Icc (a i) (b i)) := measure_iUnion_fintype_le volume _
        _ = ENNReal.ofReal (∑ i, (b i - a i)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hab i))]
          simp only [Real.volume_Icc]
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hle
    · exact (volume_le_closed_cover hab hE hs).trans (ENNReal.ofReal_le_ofReal hle)

abbrev NullIffFiniteOrInfiniteClosedCovers := exercise_6_8_13

/-- Unlike allowing finite covers, *requiring* them can change the property. -/
abbrev HasSmallFiniteCovers (E : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (a b : Fin N → ℝ), (∀ i, a i < b i) ∧
    E ⊆ (⋃ i, Ioo (a i) (b i)) ∧ (∑ i, (b i - a i)) < ε

theorem smallFiniteCovers_null {E : Set ℝ} (h : HasSmallFiniteCovers E) : IsNullSet E := by
  apply (p409_l27 E).mpr
  intro ε hε
  obtain ⟨N, a, b, hab, hE, hlt⟩ := h ε hε
  exact Or.inl ⟨N, a, b, hab, hE, hlt.le⟩

abbrev SmallFiniteCoversImplyNull := @smallFiniteCovers_null

theorem smallFiniteCovers_closure_null {E : Set ℝ} (h : HasSmallFiniteCovers E) :
    IsNullSet (closure E) := by
  apply (exercise_6_8_13 (closure E)).mpr
  intro ε hε
  obtain ⟨N, a, b, hab, hE, hlt⟩ := h ε hε
  have hsub : E ⊆ (⋃ i, Icc (a i) (b i)) :=
    hE.trans (iUnion_mono fun _ => Ioo_subset_Icc_self)
  exact Or.inl ⟨N, a, b, fun i => (hab i).le,
    closure_minimal hsub (isClosed_iUnion_of_finite fun _ => isClosed_Icc), hlt.le⟩

abbrev SmallFiniteCoversImplyNullClosure := @smallFiniteCovers_closure_null

theorem smallFiniteCovers_bddAbove {E : Set ℝ} (h : HasSmallFiniteCovers E) :
    BddAbove E := by
  obtain ⟨N, a, b, _, hE, _⟩ := h 1 zero_lt_one
  obtain ⟨B, hB⟩ := (finite_range b).bddAbove
  refine ⟨B, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hE hx)
  exact hi.2.le.trans (hB (mem_range_self i))

abbrev SmallFiniteCoversBoundAbove := @smallFiniteCovers_bddAbove

theorem smallFiniteCovers_bddBelow {E : Set ℝ} (h : HasSmallFiniteCovers E) :
    BddBelow E := by
  obtain ⟨N, a, b, _, hE, _⟩ := h 1 zero_lt_one
  obtain ⟨A, hA⟩ := (finite_range a).bddBelow
  refine ⟨A, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hE hx)
  exact (hA (mem_range_self i)).trans hi.1.le

abbrev SmallFiniteCoversBoundBelow := @smallFiniteCovers_bddBelow

theorem smallFiniteCovers_of_compact {E : Set ℝ} (hE : IsCompact E) (h : IsNullSet E) :
    HasSmallFiniteCovers E := by
  intro ε hε
  obtain ⟨a, b, hab, hcov, s, hs, hlt⟩ := h ε hε
  obtain ⟨T, hT⟩ := hE.elim_finite_subcover (fun n => Ioo (a n) (b n))
    (fun _ => isOpen_Ioo) hcov
  let N := T.sup id + 1
  refine ⟨N, fun i => a i, fun i => b i, fun i => hab i, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hT hx)
    obtain ⟨hnT, hi⟩ := mem_iUnion.mp hn
    have hnN : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hnT)
    exact mem_iUnion.mpr ⟨⟨n, hnN⟩, hi⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => b i - a i) N]
    exact (sum_le_hasSum (Finset.range N) (fun i _ => sub_nonneg.mpr (hab i).le) hs).trans_lt hlt

abbrev CompactNullSetsHaveSmallFiniteCovers := @smallFiniteCovers_of_compact

theorem p408_l18 : IsNullSet cantorSet ↔ HasSmallFiniteCovers cantorSet :=
  ⟨smallFiniteCovers_of_compact isCompact_cantorSet, smallFiniteCovers_null⟩

abbrev FiniteCoversSufficeForCantorSet := p408_l18

/-- The naturals and the rationals in `[0,1]` exhibit two different obstructions. -/
theorem p408_l20 :
    (∃ E : Set ℝ, IsNullSet E ∧ ¬ BddAbove E ∧ ¬ HasSmallFiniteCovers E) ∧
    (∃ F : Set ℝ, F ⊆ Icc 0 1 ∧ IsNullSet F ∧ ¬ IsClosed F ∧ ¬ HasSmallFiniteCovers F) := by
  constructor
  · let E := range (fun n : ℕ => (n : ℝ))
    have hE : IsNullSet E := (definition_6_30_iff E).mpr
      ((countable_range (fun n : ℕ => (n : ℝ))).measure_zero volume)
    have hu : ¬ BddAbove E := by
      rintro ⟨B, hB⟩
      obtain ⟨n, hn⟩ := exists_nat_gt B
      exact hn.not_ge (hB ⟨n, rfl⟩)
    exact ⟨E, hE, hu, fun h => hu (smallFiniteCovers_bddAbove h)⟩
  · let F := Icc (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)
    have hcount : F.Countable :=
      (countable_range ((↑) : ℚ → ℝ)).mono inter_subset_right
    have hF := (definition_6_30_iff F).mpr (hcount.measure_zero volume)
    have hnt : (Icc (0 : ℝ) 1).Nontrivial :=
      ⟨0, left_mem_Icc.mpr zero_le_one, 1, right_mem_Icc.mpr zero_le_one, zero_ne_one⟩
    have hc : closure F = Icc 0 1 :=
      (closure_ordConnected_inter_rat ordConnected_Icc hnt).trans isClosed_Icc.closure_eq
    have hn : ¬ IsNullSet (closure F) := by
      rw [hc, definition_6_30_iff]
      simp
    refine ⟨F, inter_subset_left, hF, fun h => hn ?_,
      fun h => hn (smallFiniteCovers_closure_null h)⟩
    rwa [h.closure_eq]

abbrev NullSetsCanRequireInfiniteCovers := p408_l20

end Bruckner.ElementaryRealAnalysis.Chapter06

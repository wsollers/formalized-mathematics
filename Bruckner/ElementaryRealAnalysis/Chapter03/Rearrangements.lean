import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-! §3.7. A permutation acts on positions, including the positions of zero terms. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

theorem p195_l04 {ι : Type*} [Fintype ι] (a : ι → ℝ) (σ : Equiv.Perm ι) :
    ∑ i, a (σ i) = ∑ i, a i := by
  exact Equiv.sum_comp σ a

abbrev PermuteFiniteAddends := @p195_l04

theorem p195_l55 {ι : Type*} (a : ι → ℝ) (σ : Equiv.Perm ι) (x : ℝ) :
    HasSum (a ∘ σ) x ↔ HasSum a x := by
  exact σ.hasSum_iff

abbrev PermuteUnorderedAddends := @p195_l55

/-- The display on p. 173 leaves `j` free on the left. Holding it fixed
instead of binding it to the summation index changes even a two-term sum. -/
theorem p195_l59_counterexample :
    ∃ (a : Bool → ℝ) (j : Bool) (σ : Equiv.Perm Bool), Summable a ∧
      (∑' _i : Bool, a j) ≠ ∑' i : Bool, a (σ i) := by
  refine ⟨fun i => if i then 1 else 0, false, Equiv.refl _, Summable.of_finite, ?_⟩
  norm_num [tsum_bool]

abbrev FixedFreeIndexChangesSum := p195_l59_counterexample

theorem p195_l59_corrected {ι : Type*} (a : ι → ℝ) (σ : Equiv.Perm ι) :
    (∑' i, a i) = ∑' i, a (σ i) := by
  exact (σ.tsum_eq a).symm

abbrev BindTheSummationIndex := @p195_l59_corrected

abbrev p196_l13 (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) : ℕ → ℝ := a ∘ σ

abbrev Rearrangement := p196_l13

def p196_l20 (a : ℕ → ℝ) : Prop :=
  ∃ x, ∀ σ : Equiv.Perm ℕ, OrderedSum (Rearrangement a σ) x

abbrev UnconditionallyConvergent := p196_l20

def p196_l21 (a : ℕ → ℝ) : Prop :=
  (∃ x, OrderedSum a x) ∧ ¬ UnconditionallyConvergent a

abbrev ConditionallyConvergent := p196_l21

namespace Rearrange

noncomputable abbrev sums (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, a k

abbrev null := @p149_l27

theorem sub {a b : ℕ → ℝ} {x y : ℝ} (ha : OrderedSum a x) (hb : OrderedSum b y) :
    OrderedSum (fun n => a n - b n) (x - y) := by
  unfold OrderedSum definition_3_6 at *
  simpa only [sum_sub_distrib] using ha.sub hb

theorem absolute (a : ℕ → ℝ) :
    (∃ t, OrderedSum (fun n => |a n|) t) ↔ Summable a := by
  exact definition_3_15_iff a

end Rearrange

theorem p200_l04 (a : ℕ → ℝ) :
    (∃ x, HasSum a x) ↔ ∃ t, OrderedSum (fun n => |a n|) t := by
  exact (Rearrange.absolute a).symm

abbrev UnorderedConvergenceIffAbsolute := p200_l04

theorem p196_l32 {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (x : ℝ) :
    (OrderedSum (fun n => |a n|) x ↔ OrderedSum a x) ∧
    (OrderedSum a x ↔ HasSum a x) := by
  exact ⟨by simp only [fun n => abs_of_nonneg (ha n)], (hasSum_iff_tendsto_nat_of_nonneg ha x).symm⟩

abbrev NonnegativeOrderedAndAbsolute := @p196_l32

theorem theorem_3_50 (a : ℕ → ℝ) (x : ℝ) :
    HasSum a x ↔ (∃ t, OrderedSum (fun n => |a n|) t) ∧ OrderedSum a x := by
  rw [Rearrange.absolute]
  exact ⟨fun h => ⟨h.summable, h.tendsto_sum_nat⟩, fun h => (hasSum_iff_tendsto_nat h.1).2 h.2⟩

abbrev UnorderedSumIffAbsoluteAndOrdered := theorem_3_50

theorem theorem_3_48 {a : ℕ → ℝ} (h : ∃ t, OrderedSum (fun n => |a n|) t) :
    UnconditionallyConvergent a := by
  obtain ⟨x, hx⟩ := (Rearrange.absolute a).1 h
  exact ⟨x, fun σ => ((p195_l55 a σ x).2 hx).tendsto_sum_nat⟩

abbrev DirichletRearrangement := @theorem_3_48

theorem p200_l50 {a : ℕ → ℝ} {x : ℝ} (ha : ∀ n, 0 ≤ a n) (h : OrderedSum a x)
    (I : Finset ℕ) : (∑ i ∈ I, a i) ≤ x := by
  have hs := ((p196_l32 ha x).2.mp h)
  exact sum_le_hasSum I (fun i _ => ha i) hs

abbrev FiniteSubsumBoundedByOrderedSum := @p200_l50

theorem p201_l04 {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (x : ℝ) :
    (OrderedSum a x → ∃ y, HasSum a y ∧ y ≤ x) ∧
    (HasSum a x → ∃ y, OrderedSum a y ∧ y ≤ x) := by
  have h := (p196_l32 ha x).2
  exact ⟨fun hx => ⟨x, h.mp hx, le_rfl⟩, fun hx => ⟨x, h.mpr hx, le_rfl⟩⟩

abbrev CompareNonnegativeSummationOrders := @p201_l04

theorem p197_l04 {a : ℕ → ℝ} {x : ℝ} (ha : ∀ n, 0 ≤ a n) (h : OrderedSum a x)
    (σ : Equiv.Perm ℕ) (m : ℕ) :
    (∃ n, (∑ i ∈ range m, a (σ i)) ≤ ∑ i ∈ range n, a i ∧
      (∑ i ∈ range n, a i) ≤ x) ∧ OrderedSum (a ∘ σ) x := by
  obtain ⟨n, hn⟩ := exists_nat_subset_range ((range m).image σ)
  refine ⟨⟨n, ?_, p200_l50 ha h _⟩, ((σ.hasSum_iff).2 ((p196_l32 ha x).2.mp h)).tendsto_sum_nat⟩
  rw [← sum_image (f := a) (s := range m) σ.injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg hn (fun i _ _ => ha i)

abbrev NonnegativePermutedPrefixBound := @p197_l04

theorem p197_l42 (x : ℝ) :
    x = max x 0 - max (-x) 0 ∧ |x| = max x 0 + max (-x) 0 := by
  rcases le_total 0 x with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]

abbrev SignedPartIdentities := p197_l42

namespace Rearrange

noncomputable abbrev pos (a : ℕ → ℝ) (n : ℕ) : ℝ := max (a n) 0
noncomputable abbrev neg (a : ℕ → ℝ) (n : ℕ) : ℝ := max (-a n) 0

theorem diff (a : ℕ → ℝ) : (fun n => pos a n - neg a n) = a := by
  exact funext fun n => (p197_l42 (a n)).1.symm

theorem splitSums (a : ℕ → ℝ) (n : ℕ) : sums a n = sums (pos a) n - sums (neg a) n := by
  unfold sums
  rw [← sum_sub_distrib, diff]

theorem of_parts {a : ℕ → ℝ} (hp : Summable (pos a)) (hq : Summable (neg a)) :
    Summable a := by
  simpa only [diff] using hp.sub hq

end Rearrange

open Rearrange

theorem p197_l27 {a : ℕ → ℝ} (h : ∃ t, OrderedSum (fun n => |a n|) t) :
    ∃ p q, HasSum (pos a) p ∧ HasSum (neg a) q ∧ HasSum a (p - q) ∧
      ∀ σ : Equiv.Perm ℕ, OrderedSum (pos (a ∘ σ)) p ∧ OrderedSum (neg (a ∘ σ)) q ∧
        OrderedSum (a ∘ σ) (p - q) := by
  have hs := ((absolute a).mp h).abs
  obtain ⟨p, hp⟩ : Summable (pos a) :=
    Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun i => max_le (le_abs_self _) (abs_nonneg _)) hs
  obtain ⟨q, hq⟩ : Summable (neg a) :=
    Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun i => max_le (neg_le_abs _) (abs_nonneg _)) hs
  have ht : HasSum a (p - q) := by simpa only [Rearrange.diff] using hp.sub hq
  exact ⟨p, q, hp, hq, ht, fun σ => ⟨((p195_l55 _ σ _).2 hp).tendsto_sum_nat,
    ((p195_l55 _ σ _).2 hq).tendsto_sum_nat, ((p195_l55 _ σ _).2 ht).tendsto_sum_nat⟩⟩

abbrev PermuteSignedPartsSeparately := @p197_l27

theorem p198_l27 {a : ℕ → ℝ} {x : ℝ} (h : OrderedSum a x)
    (hn : ¬ ∃ t, OrderedSum (fun n => |a n|) t) :
    (¬ Summable (pos a)) ∧ (¬ Summable (neg a)) ∧ Tendsto a atTop (𝓝 0) := by
  rw [absolute] at hn
  refine ⟨fun hp => hn (of_parts hp ?_), fun hq => hn (of_parts ?_ hq), null h⟩
  · have hs := Rearrange.sub hp.hasSum.tendsto_sum_nat h
    have he : (fun n => pos a n - a n) = neg a := by
      funext n
      rw [sub_eq_iff_eq_add, add_comm]
      exact (eq_sub_iff_add_eq.mp (p197_l42 (a n)).1).symm
    rw [he] at hs
    exact ((p196_l32 (a := neg a) (fun _ => le_max_right _ _) _).2.mp hs).summable
  · have hs := theorem_3_8 h hq.hasSum.tendsto_sum_nat
    have he : (fun n => a n + neg a n) = pos a :=
      funext fun n => eq_sub_iff_add_eq.mp (p197_l42 (a n)).1
    rw [he] at hs
    exact ((p196_l32 (a := pos a) (fun _ => le_max_right _ _) _).2.mp hs).summable

abbrev BothSignedPartsDiverge := @p198_l27

end Bruckner.ElementaryRealAnalysis.Chapter03

import Tao.Analysis2.Chapter07.LebesgueMeasure
import Tao.Analysis2.Chapter07.OuterOnLine

/-! PDF 161. Any other assignment satisfying the thirteen properties
agrees with Lebesgue measure on every set measurable in both senses.
For a set inside a box use the upper bound on the complementary
piece. Exhaust the whole space by expanding boxes. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Filter Topology
open scoped ENNReal

variable {n : ℕ} [NeZero n] {H : Set (Coordinates n) → Prop} {m : Set (Coordinates n) → ℝ≥0∞}

theorem sharedBounded (g : MeasureGoal H m) {E : Set (Coordinates n)}
    (h : H E) (hl : Lebesgue E) {B : BoxData n} (hs : E ⊆ inside B) : m E = outer E := by
  refine le_antisymm (p162_l26 g (exercise_7_2_5 g) h) ?_
  have hd := differenceClosed g.complement g.boolean (g.inside B) h
  have hc := p162_l26 g (exercise_7_2_5 g) hd
  have hf : outer (inside B \ E) ≠ ∞ :=
    ne_top_of_le_ne_top (show cost B ≠ ∞ from ENNReal.ofReal_ne_top)
      ((lemma_7_2_5_vii sdiff_subset).trans_eq (corollary_7_2_7 B))
  apply (ENNReal.add_le_add_iff_right hf).mp
  calc
    _ = outer (inside B) := ((p175_l42 (n := n)).split hl (lemma_7_4_4_e B).1 hs).symm
    _ = m (inside B) := (corollary_7_2_7 B).trans (exercise_7_2_5 g B).symm
    _ = _ := g.split h (g.inside B) hs
    _ ≤ _ := add_le_add le_rfl hc

def expanding (n j : ℕ) : BoxData n :=
  ⟨fun _ => -(j:ℝ),fun _ => j,fun _ => neg_le_self (Nat.cast_nonneg _)⟩

omit [NeZero n] in
theorem boundedExhaustion (E : Set (Coordinates n)) :
    Monotone (fun j => E ∩ inside (expanding n j)) ∧
      (⋃ j, E ∩ inside (expanding n j)) = E := by
  constructor
  · intro j k hjk x hx
    have he : (j : ℝ) ≤ k := by exact_mod_cast hjk
    exact ⟨hx.1,fun i => ⟨(neg_le_neg he).trans_lt (hx.2 i).1,(hx.2 i).2.trans_le he⟩⟩
  · refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    obtain ⟨R,hR⟩ := (finite_range (fun i => |x i|)).bddAbove
    obtain ⟨j,hj⟩ := exists_nat_gt R
    exact mem_iUnion.mpr ⟨j,hx,fun i => abs_lt.mp ((hR ⟨i,rfl⟩).trans_lt hj)⟩

theorem p161_l07 (g : MeasureGoal H m) {E : Set (Coordinates n)} (h : H E)
    (hl : Lebesgue E) : m E = outer E := by
  let F (j : ℕ) := E ∩ inside (expanding n j)
  have hm (j) : H (F j) := by
    unfold F
    rw [inter_eq_iInter]
    exact (g.boolean _ fun b => Bool.casesOn b (g.inside _) h).2
  have hn (j) : Lebesgue (F j) :=
    (lemma_7_4_4_c hl (lemma_7_4_4_e (expanding n j)).1).1
  obtain ⟨hmono,hunion⟩ := boundedExhaustion E
  have t := exercise_7_2_3_a g hm hmono
  have u := exercise_7_2_3_a p175_l42 hn hmono
  have eq (j) : m (F j) = outer (F j) := sharedBounded g (hm j) (hn j)
    (B := expanding n j) inter_subset_right
  have he : (⋃ j, F j) = E := hunion
  rw [he] at t u
  exact tendsto_nhds_unique (t.congr' (.of_forall eq)) u

abbrev AgreementOnSharedMeasurableSets := @p161_l07

theorem p159_l19 (x : Coordinates n) :
    Lebesgue {x} ∧ outer {x} = 0 ∧ Lebesgue (∅ : Set (Coordinates n)) ∧
    outer (∅ : Set (Coordinates n)) = 0 :=
  ⟨lemma_7_4_4_f (p167_l23 x),p167_l23 x,p171_l33.1,lemma_7_2_5_v⟩

abbrev EmptyAndPointVolumes := @p159_l19

theorem p159_l20 : outer (univ : Set (Coordinates n)) = ∞ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt (show (r : ℝ≥0∞) ≠ ∞ by simp)
  let w (i : Fin n) := if i = 0 then k else 1
  let B := grid w (reciprocalPositive (q := 1) zero_lt_one)
  have he : outer (inside B) = (k : ℝ≥0∞) := by
    rw [corollary_7_2_7,gridPrice (q := 1) zero_lt_one]
    simp [w,GridIndex]
  exact hk.le.trans (he.symm.trans_le (lemma_7_2_5_vii (subset_univ _)))

abbrev InfiniteWholeVolume := @p159_l20

end

end Tao.Analysis2.Chapter07

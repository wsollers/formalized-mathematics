import Bruckner.ElementaryRealAnalysis.Chapter04.CantorGaps
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Order.IntermediateValue

/-! ## §4.4 — Exercise 4.4.9

`preCantorSet 0` is the original interval. The first removal gives
`preCantorSet 1`. A word records left and right choices from the outside in.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set

noncomputable section

abbrev p261_l05 := cantorSet

abbrev CantorTernarySet := p261_l05

abbrev p261_l07 := preCantorSet

abbrev CantorRemainderStage := p261_l07

/-- The union of successive losses in Exercise 4.3.23. -/
def middleThirdLosses : Set ℝ := ⋃ n : ℕ, preCantorSet n \ preCantorSet (n + 1)

abbrev MiddleThirdLosses := middleThirdLosses

private lemma oneInCantor : (1 : ℝ) ∈ cantorSet := by
  apply mem_iInter.mpr
  intro n
  induction n with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

theorem exercise_4_4_9 :
    IsOpen MiddleThirdLosses ∧ cantorSet = Icc 0 1 \ MiddleThirdLosses := by
  have h : CantorGapOpenSet = MiddleThirdLosses := (p257_l15 0).2.2.1
  rw [← h]
  refine ⟨(p257_l15 0).1, ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨cantorSet_subset_unitInterval hx, fun hG => hG.2 hx⟩
  · rintro ⟨⟨hl, hr⟩, hG⟩
    rcases hl.eq_or_lt with rfl | hl
    · exact zero_mem_cantorSet
    rcases hr.eq_or_lt with rfl | hr
    · exact oneInCantor
    by_contra hn
    exact hG ⟨⟨hl, hr⟩, hn⟩

abbrev CantorSetComplementsOpenLosses := exercise_4_4_9

private def thirdMap (b : Bool) (x : ℝ) : ℝ := ((if b then 2 else 0) + x) / 3

private lemma nextStage (n : ℕ) :
    preCantorSet (n + 1) =
      thirdMap false '' preCantorSet n ∪ thirdMap true '' preCantorSet n := by
  have h₀ : thirdMap false = fun x : ℝ => x / 3 := by
    funext x
    simp [thirdMap]
  have h₁ : thirdMap true = fun x : ℝ => (2 + x) / 3 := by
    funext x
    simp [thirdMap]
  rw [preCantorSet_succ, h₀, h₁]

private lemma imageThird (b : Bool) (a c : ℝ) :
    thirdMap b '' Icc a c = Icc (thirdMap b a) (thirdMap b c) := by
  ext x
  unfold thirdMap
  constructor
  · rintro ⟨y, ⟨hl, hr⟩, rfl⟩
    exact ⟨by linarith only [hl], by linarith only [hr]⟩
  · rintro ⟨hl, hr⟩
    exact ⟨3 * x - (if b then 2 else 0),
      ⟨by linarith only [hl], by linarith only [hr]⟩, by ring⟩

/-- Applying the address to 0 and 1 gives the two ends of its closed block. -/
def cantorBlockEndpoint : (n : ℕ) → (Fin n → Bool) → ℝ → ℝ
  | 0, _, t => t
  | n + 1, w, t => thirdMap (w 0) (cantorBlockEndpoint n (Fin.tail w) t)

abbrev CantorBlockEndpoint := cantorBlockEndpoint

private def block (n : ℕ) (w : Fin n → Bool) : Set ℝ :=
  Icc (cantorBlockEndpoint n w 0) (cantorBlockEndpoint n w 1)

private lemma nextBlock (n : ℕ) (w : Fin (n + 1) → Bool) :
    block (n + 1) w = thirdMap (w 0) '' block n (Fin.tail w) := by
  exact (imageThird (w 0) (cantorBlockEndpoint n (Fin.tail w) 0)
    (cantorBlockEndpoint n (Fin.tail w) 1)).symm

private lemma blockCover (n : ℕ) : preCantorSet n = ⋃ w, block n w := by
  induction n with
  | zero =>
    ext x
    rw [mem_iUnion]
    exact ⟨fun hx => ⟨fun _ => false, hx⟩, fun ⟨_, hw⟩ => hw⟩
  | succ n ih =>
    rw [nextStage, ih, image_iUnion, image_iUnion]
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
      · refine ⟨Fin.cons (α := fun _ => Bool) false w, ?_⟩
        rw [nextBlock, Fin.cons_zero, Fin.tail_cons]
        exact hw
      · refine ⟨Fin.cons (α := fun _ => Bool) true w, ?_⟩
        rw [nextBlock, Fin.cons_zero, Fin.tail_cons]
        exact hw
    · rintro ⟨w, hw⟩
      rw [nextBlock] at hw
      cases hb : w 0 with
      | false => exact Or.inl ⟨Fin.tail w, by rw [hb] at hw; exact hw⟩
      | true => exact Or.inr ⟨Fin.tail w, by rw [hb] at hw; exact hw⟩

private lemma blockLength (n : ℕ) (w : Fin n → Bool) :
    cantorBlockEndpoint n w 1 - cantorBlockEndpoint n w 0 = (1 / 3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [cantorBlockEndpoint]
  | succ n ih =>
    simp only [cantorBlockEndpoint, thirdMap, pow_succ]
    linarith only [ih (Fin.tail w)]

private lemma blockWithinUnit {n : ℕ} {w : Fin n → Bool} {x : ℝ}
    (hx : x ∈ block n w) : x ∈ Icc (0 : ℝ) 1 := by
  apply preCantorSet_subset_unitInterval (n := n)
  rw [blockCover]
  exact mem_iUnion.mpr ⟨w, hx⟩

private lemma blockUnique (n : ℕ) :
    ∀ (u v : Fin n → Bool) (x : ℝ), x ∈ block n u → x ∈ block n v → u = v := by
  induction n with
  | zero => exact fun _ _ _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro u v x hu hv
    rw [nextBlock] at hu hv
    obtain ⟨y, hy, ey⟩ := hu
    obtain ⟨z, hz, ez⟩ := hv
    have he := ey.trans ez.symm
    obtain ⟨hy₀, hy₁⟩ := blockWithinUnit hy
    obtain ⟨hz₀, hz₁⟩ := blockWithinUnit hz
    have hb : u 0 = v 0 := by
      cases h₁ : u 0 <;> cases h₂ : v 0
      · rfl
      · simp [thirdMap, h₁, h₂] at he
        linarith only [he, hy₁, hz₀]
      · simp [thirdMap, h₁, h₂] at he
        linarith only [he, hz₁, hy₀]
      · rfl
    rw [hb] at he
    have hyz : y = z := by unfold thirdMap at he; linarith only [he]
    subst z
    have ht := ih (Fin.tail u) (Fin.tail v) y hy hz
    calc
      u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
      _ = Fin.cons (v 0) (Fin.tail v) := by rw [hb, ht]
      _ = v := Fin.cons_self_tail v

/-- There is one nondegenerate block for every binary address, with no overlaps. -/
theorem exercise_4_4_9_a (n : ℕ) :
    IsClosed (preCantorSet n) ∧ Fintype.card (Fin n → Bool) = 2 ^ n ∧
    preCantorSet n = (⋃ w, Icc (CantorBlockEndpoint n w 0) (CantorBlockEndpoint n w 1)) ∧
    (∀ w, CantorBlockEndpoint n w 0 < CantorBlockEndpoint n w 1) ∧
    ∀ u v, u ≠ v → Disjoint (Icc (CantorBlockEndpoint n u 0) (CantorBlockEndpoint n u 1))
      (Icc (CantorBlockEndpoint n v 0) (CantorBlockEndpoint n v 1)) := by
  refine ⟨isClosed_preCantorSet n, ?_, blockCover n, ?_, ?_⟩
  · rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · intro w
    apply sub_pos.mp
    change 0 < cantorBlockEndpoint n w 1 - cantorBlockEndpoint n w 0
    rw [blockLength]
    positivity
  · intro u v huv
    exact disjoint_left.mpr fun x hx hy => huv (blockUnique n u v x hx hy)

abbrev CantorStageDisjointIntervalCount := exercise_4_4_9_a

theorem exercise_4_4_9_b (n : ℕ) :
    (∑ w : Fin n → Bool, (CantorBlockEndpoint n w 1 - CantorBlockEndpoint n w 0)) =
      (2 / 3 : ℝ) ^ n := by
  simp only [CantorBlockEndpoint, blockLength, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [← mul_pow]
  norm_num

abbrev CantorStageTotalLength := exercise_4_4_9_b

theorem exercise_4_4_9_c : cantorSet = ⋂ n : ℕ, preCantorSet (n + 1) := by
  exact (preCantorSet_antitone.iInter_nat_add 1).symm

abbrev CantorSetIntersectionFromFirstStage := exercise_4_4_9_c

/-- Each row is on the same 27-cell grid, with both endpoints retained on
every solid segment. The equalities give the exact coordinates.
```
K₁ █████████·········█████████
K₂ ███···███·········███···███
K₃ █·█···█·█·········█·█···█·█
```
-/
theorem exercise_4_4_9_d :
    preCantorSet 1 = Icc 0 (1 / 3) ∪ Icc (2 / 3) 1 ∧
    preCantorSet 2 = (Icc 0 (1 / 9) ∪ Icc (2 / 9) (1 / 3)) ∪
      (Icc (2 / 3) (7 / 9) ∪ Icc (8 / 9) 1) ∧
    preCantorSet 3 =
      ((Icc 0 (1 / 27) ∪ Icc (2 / 27) (1 / 9)) ∪
        (Icc (2 / 9) (7 / 27) ∪ Icc (8 / 27) (1 / 3))) ∪
      ((Icc (2 / 3) (19 / 27) ∪ Icc (20 / 27) (7 / 9)) ∪
        (Icc (8 / 9) (25 / 27) ∪ Icc (26 / 27) 1)) := by
  have h₁ : preCantorSet 1 = Icc 0 (1 / 3) ∪ Icc (2 / 3) 1 := by
    rw [nextStage 0, preCantorSet_zero, imageThird, imageThird]
    norm_num [thirdMap]
  have h₂ : preCantorSet 2 = (Icc 0 (1 / 9) ∪ Icc (2 / 9) (1 / 3)) ∪
      (Icc (2 / 3) (7 / 9) ∪ Icc (8 / 9) 1) := by
    rw [nextStage 1, h₁]
    simp only [image_union, imageThird]
    norm_num [thirdMap]
  refine ⟨h₁, h₂, ?_⟩
  rw [nextStage 2, h₂]
  simp only [image_union, imageThird]
  norm_num [thirdMap]

abbrev FirstThreeCantorStageDiagrams := exercise_4_4_9_d

theorem exercise_4_4_9_e (x y : ℝ) (hx : x ∈ cantorSet) (hy : y ∈ cantorSet) (hxy : x < y) :
    ∃ a b : ℝ, x < a ∧ a < b ∧ b < y ∧ Disjoint (Ioo a b) cantorSet := by
  have htd : IsTotallyDisconnected cantorSet := by
    apply totallyDisconnectedSpace_subtype_iff.mp
    apply cantorSetHomeomorphNatToBool.isEmbedding.isTotallyDisconnected_range.mp
    exact isTotallyDisconnected_of_totallyDisconnectedSpace _
  have hgap : ¬ Icc x y ⊆ cantorSet := by
    intro h
    exact hxy.ne (htd _ h isPreconnected_Icc ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩)
  obtain ⟨z, ⟨hl, hr⟩, hz⟩ := not_subset.mp hgap
  have hleft : x < z := hl.lt_of_ne (fun e => hz (e ▸ hx))
  have hright : z < y := hr.lt_of_ne (fun e => hz (e.symm ▸ hy))
  obtain ⟨l, r, ⟨hlz, hzr⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (isClosed_cantorSet.isOpen_compl.mem_nhds hz)
  obtain ⟨a, ha, haz⟩ := exists_between (max_lt hleft hlz)
  obtain ⟨b, hzb, hb⟩ := exists_between (lt_min hright hzr)
  refine ⟨a, b, (le_max_left _ _).trans_lt ha, haz.trans hzb,
    hb.trans_le (min_le_left _ _), disjoint_left.mpr ?_⟩
  intro t ht
  exact hsub ⟨(le_max_right _ _).trans_lt (ha.trans ht.1),
    (ht.2.trans hb).trans_le (min_le_right _ _)⟩

abbrev CantorPointsEncloseOpenGap := exercise_4_4_9_e

/-- Two successive branch choices contract towards 1/4 from either side. -/
private lemma contractToQuarter (t : ℝ) (ht : t ∈ cantorSet) : (2 + t) / 9 ∈ cantorSet := by
  have hu : (2 + t) / 3 ∈ cantorSet := by
    rw [cantorSet_eq_union_halves]
    exact Or.inr ⟨t, ht, rfl⟩
  rw [cantorSet_eq_union_halves]
  exact Or.inl ⟨(2 + t) / 3, hu, by ring⟩

private lemma quarterBrackets (n : ℕ) :
    ∃ u ∈ cantorSet, ∃ v ∈ cantorSet, u < 1 / 4 ∧ 1 / 4 < v ∧
      v - u = (1 / 9 : ℝ) ^ n := by
  induction n with
  | zero => exact ⟨0, zero_mem_cantorSet, 1, oneInCantor, by norm_num, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨u, hu, v, hv, hl, hr, he⟩ := ih
    refine ⟨_, contractToQuarter u hu, _, contractToQuarter v hv,
      by linarith only [hl], by linarith only [hr], ?_⟩
    rw [pow_succ, ← he]
    ring

/-- In fact 1/4 cannot bound *any* nonempty open interval contained in the
removed set, hence in particular cannot bound a component interval. -/
theorem exercise_4_4_9_f :
    (1 / 4 : ℝ) ∈ cantorSet ∩ Ioo 0 1 ∧
    ∀ a b : ℝ, a < b → Ioo a b ⊆ MiddleThirdLosses → 1 / 4 ≠ a ∧ 1 / 4 ≠ b := by
  refine ⟨⟨quarter_mem_cantorSet, by constructor <;> norm_num⟩, ?_⟩
  intro a b hab hG
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hab) (show (1 / 9 : ℝ) < 1 by norm_num)
  obtain ⟨u, hu, v, hv, hl, hr, he⟩ := quarterBrackets n
  rw [← he] at hn
  rw [exercise_4_4_9.2] at hu hv
  constructor
  · intro h
    exact hv.2 (hG ⟨by linarith only [h, hr], by linarith only [hl, hn, h]⟩)
  · intro h
    exact hu.2 (hG ⟨by linarith only [hr, hn, h], by linarith only [h, hl]⟩)

abbrev QuarterNotACantorGapEndpoint := exercise_4_4_9_f

end

end Bruckner.ElementaryRealAnalysis.Chapter04

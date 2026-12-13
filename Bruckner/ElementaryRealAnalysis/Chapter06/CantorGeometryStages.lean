import Bruckner.ElementaryRealAnalysis.Chapter04.Components
import Bruckner.ElementaryRealAnalysis.Chapter05.CantorIVP
import Mathlib.Data.Vector.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Connected.Clopen

/-! ## §6.5.1 — Middle thirds and the sizes of the component intervals

`CantorRemoval n` is the book's `G_{n+1}`; `preCantorSet n` is `K_n`, with
`K₀ = [0,1]`. Exercises 4.3.23 and 4.4.9 use lists and finite functions,
respectively, for the same left/right choices. `List.ofFn` identifies them.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Chapter04
open Chapter05 (cantorLeft cantorRight)

noncomputable section

abbrev p385_l69 (n : ℕ) : Set ℝ := ⋃₀ CantorGapStage n

abbrev CantorRemoval := p385_l69

namespace CantorGeometryProof

theorem loss (n : ℕ) : CantorRemoval n = preCantorSet n \ preCantorSet (n + 1) := by
  exact (p257_l15 n).2.2.2.2

theorem next_remainder (n : ℕ) :
    preCantorSet (n + 1) = preCantorSet n \ CantorRemoval n := by
  rw [loss]
  ext x
  constructor
  · intro hx
    exact ⟨preCantorSet_antitone (Nat.le_succ n) hx, fun h => h.2 hx⟩
  · rintro ⟨hx, hn⟩
    by_contra h
    exact hn ⟨hx, h⟩

theorem gap_component (w : List Bool) : CantorGapInterval w ∈ ComponentIntervals CantorGapOpenSet := by
  rw [ComponentIntervals, p253_l23, exercise_4_3_23_a.2]
  exact mem_range_self _

theorem gap_bounds (w : List Bool) :
    cantorLeft w < cantorRight w ∧ CantorGapInterval w ⊆ CantorGapOpenSet := by
  obtain ⟨x, hx, he⟩ := gap_component w
  have hm := mem_connectedComponentIn hx
  have hs := connectedComponentIn_subset CantorGapOpenSet x
  rw [he] at hm hs
  exact ⟨hm.1.trans hm.2, hs⟩

theorem closed_components {S : Set (Set ℝ)} (hf : S.Finite)
    (hp : ∀ I ∈ S, I.Nonempty ∧ IsClosed I ∧ IsPreconnected I)
    (hd : S.Pairwise Disjoint) : ComponentIntervals (⋃₀ S) = S := by
  have he : ∀ I ∈ S, ∀ x ∈ I, connectedComponentIn (⋃₀ S) x = I := by
    intro I hI x hx
    let T := ⋃₀ (S \ {I})
    have ht : IsClosed T := by
      unfold T
      rw [sUnion_eq_biUnion]
      have hf' : (S \ {I}).Finite := hf.sdiff
      exact hf'.isClosed_biUnion fun J hJ => (hp J hJ.1).2.1
    have hdT : Disjoint I T := by
      refine disjoint_left.mpr ?_
      rintro y hy ⟨J, hJ, hj⟩
      exact disjoint_left.mp (hd hJ.1 hI (fun e => hJ.2 e)) hj hy
    have hsub : connectedComponentIn (⋃₀ S) x ⊆ I ∪ T := by
      intro y hy
      obtain ⟨J, hJ, hj⟩ := connectedComponentIn_subset (⋃₀ S) x hy
      by_cases h : J = I
      · exact Or.inl (h ▸ hj)
      · exact Or.inr ⟨J, ⟨hJ, h⟩, hj⟩
    have hsplit := isPreconnected_iff_subset_of_disjoint_closed.mp
      isPreconnected_connectedComponentIn I T (hp I hI).2.1 ht hsub
      (by rw [disjoint_iff_inter_eq_empty.mp hdT, inter_empty])
    refine Subset.antisymm (hsplit.resolve_right ?_)
      ((hp I hI).2.2.subset_connectedComponentIn hx (subset_sUnion_of_mem hI))
    exact fun h => disjoint_left.mp hdT hx (h (mem_connectedComponentIn (mem_sUnion_of_mem hx hI)))
  ext I
  constructor
  · rintro ⟨x, ⟨J, hJ, hx⟩, rfl⟩
    rw [he J hJ x hx]
    exact hJ
  · intro hI
    obtain ⟨x, hx⟩ := (hp I hI).1
    exact ⟨x, mem_sUnion_of_mem hx hI, he I hI x hx⟩

abbrev Block (n : ℕ) (w : Fin n → Bool) :=
  Icc (CantorBlockEndpoint n w 0) (CantorBlockEndpoint n w 1)

private theorem word_point (n : ℕ) (w : Fin n → Bool) (t : ℝ) :
    cantorGapPoint (List.ofFn w) t = CantorBlockEndpoint n w t := by
  induction n with
  | zero => rw [List.ofFn_zero] <;> rfl
  | succ n ih =>
    rw [List.ofFn_succ, cantorGapPoint]
    change ((if w 0 then (2 : ℝ) else 0) + cantorGapPoint (List.ofFn (Fin.tail w)) t) / 3 = _
    rw [ih (Fin.tail w)] <;> rfl

private theorem affine (w : List Bool) (t : ℝ) :
    cantorGapPoint w t = cantorGapPoint w 0 + (1 / 3 : ℝ) ^ w.length * t := by
  induction w with
  | nil => simp [cantorGapPoint]
  | cons b w ih =>
    simp only [cantorGapPoint, List.length_cons, pow_succ]
    rw [ih]
    ring

theorem coordinates (n : ℕ) (w : Fin n → Bool) :
    let a := CantorBlockEndpoint n w 0
    let b := CantorBlockEndpoint n w 1
    b - a = (1 / 3 : ℝ) ^ n ∧
      cantorLeft (List.ofFn w) = a + (b - a) / 3 ∧
      cantorRight (List.ofFn w) = a + 2 * (b - a) / 3 := by
  have h (t : ℝ) := affine (List.ofFn w) t
  simp only [List.length_ofFn, word_point] at h
  simp only [cantorLeft, cantorRight, word_point]
  rw [h 1, h (1 / 3), h (2 / 3)]
  refine ⟨by ring, by ring, by ring⟩

theorem stage_words (n : ℕ) :
    CantorGapStage n = range (fun w : Fin n → Bool => CantorGapInterval (List.ofFn w)) := by
  ext J
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v.get, ?_⟩
    dsimp only
    rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get] <;> rfl
  · rintro ⟨w, rfl⟩
    exact ⟨⟨List.ofFn w, List.length_ofFn⟩, rfl⟩

theorem gap_inside (n : ℕ) (w : Fin n → Bool) :
    CantorBlockEndpoint n w 0 < cantorLeft (List.ofFn w) ∧
    cantorRight (List.ofFn w) < CantorBlockEndpoint n w 1 := by
  obtain ⟨_, hl, hr⟩ := coordinates n w
  have h := (exercise_4_4_9_a n).2.2.2.1 w
  rw [hl, hr]
  constructor <;> linarith

end CantorGeometryProof

open CantorGeometryProof

theorem p386_l22 (n : ℕ) :
    preCantorSet n = Icc 0 1 \ ⋃ k < n, CantorRemoval k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [next_remainder, ih, biUnion_lt_succ]
    ext x
    simp only [mem_sdiff, mem_union, not_or, and_assoc]

abbrev CantorRemainderAfterFiniteDeletions := p386_l22

theorem p385_l19 :
    CantorRemoval 0 = Ioo (1 / 3) (2 / 3) ∧
    preCantorSet 1 = Icc 0 1 \ CantorRemoval 0 ∧
    preCantorSet 1 = Icc 0 (1 / 3) ∪ Icc (2 / 3) 1 := by
  refine ⟨?_, next_remainder 0, exercise_4_4_9_d.1⟩
  rw [CantorRemoval, p385_l69, exercise_4_3_23_d.1, sUnion_singleton]

abbrev FirstMiddleThirdAndRemainder := p385_l19

theorem p385_l36 :
    CantorRemoval 1 = Ioo (1 / 9) (2 / 9) ∪ Ioo (7 / 9) (8 / 9) ∧
    preCantorSet 2 = Icc 0 1 \ (CantorRemoval 0 ∪ CantorRemoval 1) ∧
    preCantorSet 2 = (Icc 0 (1 / 9) ∪ Icc (2 / 9) (1 / 3)) ∪
      (Icc (2 / 3) (7 / 9) ∪ Icc (8 / 9) 1) := by
  refine ⟨?_, ?_, exercise_4_4_9_d.2.1⟩
  · rw [CantorRemoval, p385_l69, exercise_4_3_23_d.2.1, sUnion_insert, sUnion_singleton]
  · rw [next_remainder 1, p385_l19.2.1]
    ext x
    simp only [mem_sdiff, mem_union, not_or, and_assoc]

abbrev SecondMiddleThirdsAndRemainder := p385_l36

theorem p385_l71 (n : ℕ) :
    ComponentIntervals (CantorRemoval n) = CantorGapStage n ∧
    (CantorGapStage n).ncard = 2 ^ n ∧ (CantorGapStage n).Pairwise Disjoint ∧
    ∀ I ∈ CantorGapStage n, ∃ a b : ℝ, a < b ∧ I = Ioo a b := by
  have hd : (CantorGapStage n).Pairwise Disjoint := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
    obtain ⟨x, hx, ex⟩ := gap_component u.val
    obtain ⟨y, hy, ey⟩ := gap_component v.val
    dsimp only at hne ⊢
    rw [← ex, ← ey] at hne ⊢
    exact (p253_l19 hx hy).resolve_left hne
  refine ⟨p254_l16 ?_ hd rfl, (p257_l15 n).2.2.2.1, hd, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨nonempty_Ioo.mpr (gap_bounds v.val).1, isOpen_Ioo, ordConnected_Ioo⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, _, (gap_bounds v.val).1, rfl⟩

abbrev CantorRemovalComponentCount := p385_l71

theorem p385_l72 (n : ℕ) :
    preCantorSet n = (⋃ w, Block n w) ∧
    ComponentIntervals (preCantorSet n) = range (Block n) ∧
    (range (Block n)).ncard = 2 ^ n ∧ (range (Block n)).Pairwise Disjoint ∧
    ∀ w, CantorBlockEndpoint n w 0 < CantorBlockEndpoint n w 1 := by
  obtain ⟨_, hcard, hcover, hlt, hd⟩ := exercise_4_4_9_a n
  have hdis : (range (Block n)).Pairwise Disjoint := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
    exact hd u v (fun e => hne (congrArg (Block n) e))
  have hinj : Function.Injective (Block n) := by
    intro u v he
    by_contra hne
    have hx : CantorBlockEndpoint n u 0 ∈ Block n u := left_mem_Icc.mpr (hlt u).le
    exact disjoint_left.mp (hd u v hne) hx (show _ ∈ Block n v by rw [← he]; exact hx)
  refine ⟨hcover, ?_, ?_, hdis, hlt⟩
  · have hs : preCantorSet n = ⋃₀ range (Block n) := by rw [sUnion_range]; exact hcover
    rw [hs]
    refine closed_components (finite_range _) ?_ hdis
    rintro _ ⟨w, rfl⟩
    exact ⟨nonempty_Icc.mpr (hlt w).le, isClosed_Icc, isPreconnected_Icc⟩
  · rw [ncard_range_of_injective hinj, Nat.card_eq_fintype_card, hcard]

abbrev CantorRemainderComponentCount := p385_l72

abbrev figure_6_1 := exercise_4_4_9_d

abbrev CantorRemaindersOnTwentySevenCellGrid := figure_6_1

theorem p386_l23 (n : ℕ) (J : Set ℝ) (hJ : J ∈ ComponentIntervals (CantorRemoval n)) :
    ∃ a b : ℝ, a < b ∧ Icc a b ∈ ComponentIntervals (preCantorSet n) ∧
      J = Ioo (a + (b - a) / 3) (a + 2 * (b - a) / 3) := by
  rw [(p385_l71 n).1, stage_words] at hJ
  obtain ⟨w, rfl⟩ := hJ
  have hm : Block n w ∈ ComponentIntervals (preCantorSet n) := by
    rw [(p385_l72 n).2.1]
    exact mem_range_self _
  refine ⟨_, _, (exercise_4_4_9_a n).2.2.2.1 w, hm, ?_⟩
  obtain ⟨_, hl, hr⟩ := coordinates n w
  rw [← hl, ← hr] <;> rfl

abbrev RemovedComponentsAreMiddleThirds := p386_l23

theorem p386_l24 (n : ℕ) (I : Set ℝ) (hI : I ∈ ComponentIntervals (preCantorSet n)) :
    ∃ a b : ℝ, I = Icc a b ∧ b - a = (1 / 3 : ℝ) ^ n := by
  rw [(p385_l72 n).2.1] at hI
  obtain ⟨w, rfl⟩ := hI
  exact ⟨_, _, rfl, (coordinates n w).1⟩

abbrev CantorRemainderComponentLength := p386_l24

theorem p386_l26 : CantorGapOpenSet = ⋃ n, CantorRemoval n := by
  simp_rw [loss]
  exact (p257_l15 0).2.2.1

abbrev AllCantorRemovals := p386_l26

theorem p386_l32 :
    cantorSet = Icc 0 1 \ CantorGapOpenSet ∧
    cantorSet = (⋂ n, preCantorSet (n + 1)) ∧ IsOpen CantorGapOpenSet ∧ IsClosed cantorSet := by
  refine ⟨?_, exercise_4_4_9_c, (p257_l15 0).1, isClosed_cantorSet⟩
  rw [(p257_l15 0).2.2.1]
  exact exercise_4_4_9.2

abbrev CantorComplementIntersectionAndClosedness := p386_l32

theorem p386_l39 {a b : ℝ} (hab : a < b) :
    (∃ n : ℕ, (1 / 3 : ℝ) ^ (n + 1) < b - a ∧ ¬ Ioo a b ⊆ preCantorSet (n + 1)) ∧
    ¬ Ioo a b ⊆ cantorSet := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hab) (show (1 / 3 : ℝ) < 1 by norm_num)
  have hlt : (1 / 3 : ℝ) ^ (n + 1) < b - a := by rw [pow_succ]; linarith
  have hnsub : ¬ Ioo a b ⊆ preCantorSet (n + 1) := by
    intro hs
    obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hab
    obtain ⟨c, d, he, hlen⟩ := p386_l24 (n + 1) _ ⟨x, hs hx, rfl⟩
    have hi := isPreconnected_Ioo.subset_connectedComponentIn hx hs
    rw [he] at hi
    have hu := closure_minimal hi isClosed_Icc
    rw [closure_Ioo hab.ne, Icc_subset_Icc_iff hab.le] at hu
    linarith [hu.1, hu.2]
  exact ⟨⟨n, hlt, hnsub⟩, fun h => hnsub (fun _ hx => mem_iInter.mp (h hx) _)⟩

abbrev ShortCantorBlocksExcludeEveryOpenInterval := @p386_l39

theorem p387_l27 (n : ℕ) :
    (∀ J ∈ ComponentIntervals (CantorRemoval n),
      sSup J - sInf J = (1 / 3 : ℝ) ^ (n + 1)) ∧
    (∑ v : List.Vector Bool n, (sSup (CantorGapInterval v.val) - sInf (CantorGapInterval v.val))) =
      (2 : ℝ) ^ n / 3 ^ (n + 1) ∧
    (2 : ℝ) ^ n / 3 ^ (n + 1) = 1 / 2 * (2 / 3) ^ (n + 1) := by
  have hlen : ∀ J ∈ CantorGapStage n, sSup J - sInf J = (1 / 3 : ℝ) ^ (n + 1) := by
    intro J hJ
    rw [stage_words] at hJ
    obtain ⟨w, rfl⟩ := hJ
    have h := (gap_bounds (List.ofFn w)).1
    change sSup (Ioo (cantorLeft (List.ofFn w)) (cantorRight (List.ofFn w))) -
      sInf (Ioo (cantorLeft (List.ofFn w)) (cantorRight (List.ofFn w))) = _
    obtain ⟨hl, ha, hb⟩ := coordinates n w
    rw [csSup_Ioo h, csInf_Ioo h, ha, hb, pow_succ, ← hl]
    ring
  rw [(p385_l71 n).1]
  refine ⟨hlen, ?_, ?_⟩
  · have hv (v : List.Vector Bool n) := hlen _ (show CantorGapInterval v.val ∈ CantorGapStage n
        from ⟨v, rfl⟩)
    simp only [hv, Finset.sum_const, Finset.card_univ, card_vector, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, mul_one_div]
  · rw [div_pow, pow_succ (2 : ℝ)]
    ring

abbrev ComponentAndTotalCantorRemovalLengths := p387_l27

theorem p388_l04 :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) * (2 / 3) ^ (n + 1)) 1 ∧
    HasSum (fun J : ↥(ComponentIntervals CantorGapOpenSet) =>
      sSup (J : Set ℝ) - sInf (J : Set ℝ)) 1 := by
  refine ⟨?_, exercise_4_3_23_c⟩
  have h := (hasSum_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
    (by norm_num)).mul_right (2 / 3) |>.mul_left (1 / 2)
  rw [show (1 / 2 : ℝ) * ((1 - 2 / 3)⁻¹ * (2 / 3)) = 1 by norm_num] at h
  simp_rw [pow_succ]
  exact h

abbrev AllCantorGapLengthsAndTheirStageSeries := p388_l04

end

end Bruckner.ElementaryRealAnalysis.Chapter06

import Laures.ABasicCourseInTopology.Chapter11.Faces
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplexOne
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Count
import Mathlib.Tactic.FinCases

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial MonoidalCategory SSet.prodStdSimplex
universe u
variable {m n k : ℕ}

abbrev Grid (m n : ℕ) : SSet.{u} := Δ[m] ⊗ Δ[n]
abbrev Maximal (m n : ℕ) := (Grid.{u} m n).nonDegenerate (m + n)

abbrev p233_l20 (m n k : ℕ) :
    Grid.{u} m n _⦋k⦌ ≃ (Fin (k + 1) →o Fin (m + 1) × Fin (n + 1)) := objEquiv
abbrev GridCoordinates := p233_l20

theorem p233_l22 (simplex : Grid.{u} m n _⦋k⦌) :
    simplex ∈ (Grid m n).nonDegenerate k ↔ StrictMono (objEquiv simplex) :=
  nonDegenerate_iff_strictMono_objEquiv simplex
abbrev StrictGridChains := @p233_l22

theorem p233_l23 (m n : ℕ) : (Grid.{u} m n).Finite ∧
    (Grid.{u} m n).HasDimensionLE (m + n) ∧ CompactSpace (Glued (Grid.{u} m n)) :=
  ⟨inferInstance, inferInstance, compactGlued _⟩
abbrev FiniteGridDimension := p233_l23

theorem p233_l26 (simplex : Grid.{u} m n _⦋m + n⦌) :
    simplex ∈ (Grid m n).nonDegenerate (m + n) ↔
      ∀ index, (simplex.1 index).val + (simplex.2 index).val = index.val := by
  rw [nonDegenerate_max_dim_iff simplex rfl]
  exact ⟨fun equal index => congrArg Fin.val (DFunLike.congr_fun equal index),
    fun rank => DFunLike.ext _ _ (fun index => Fin.ext (rank index))⟩
abbrev RankAlongMaximalChain := @p233_l26

private def fromRanks (horizontal : Fin (m + n + 1) → ℕ)
    (bounded : ∀ t, horizontal t ≤ m ∧ horizontal t ≤ t.val ∧ t.val ≤ horizontal t + n)
    (step : ∀ a b, a ≤ b → horizontal a ≤ horizontal b ∧
      horizontal b + a.val ≤ horizontal a + b.val) : Maximal.{u} m n := by
  let chain : Fin (m + n + 1) →o Fin (m + 1) × Fin (n + 1) :=
    ⟨fun index => (⟨horizontal index, Nat.lt_succ_of_le (bounded index).1⟩,
      ⟨index.val - horizontal index, by have := bounded index; omega⟩), by
        intro a b ordered
        exact ⟨(step a b ordered).1, show a.val - horizontal a ≤ b.val - horizontal b by
          have := step a b ordered; omega⟩⟩
  refine ⟨objEquiv.symm chain, (RankAlongMaximalChain _).mpr ?_⟩
  intro index
  exact Nat.add_sub_of_le (bounded index).2.1

-- A staircase interpolating the prescribed ranks. Each vertex contributes
-- the lower bound on the horizontal coordinate imposed by reaching it.
-- `chain` is non-degenerate and is a face, not the boundary, because of Errata Laures-039.
theorem p233_l27 (chain : (Grid.{u} m n).nonDegenerate k) :
    ∃ (maximal : Maximal.{u} m n) (inclusion : Fin (k + 1) ↪o Fin (m + n + 1)),
      ∀ index, objEquiv maximal.val (inclusion index) = objEquiv chain.val index := by
  let horizontal (index : Fin (k + 1)) := (chain.val.1 index).val
  let vertical (index : Fin (k + 1)) := (chain.val.2 index).val
  let lower (t : Fin (m + n + 1)) (index : Fin (k + 1)) :=
    min (horizontal index) (t.val - vertical index)
  let walk (t : Fin (m + n + 1)) := max (t.val - n) (Finset.univ.sup (lower t))
  have bounds (t) : walk t ≤ m ∧ walk t ≤ t.val ∧ t.val ≤ walk t + n := by
    have ceiling : Finset.univ.sup (lower t) ≤ min m t.val := by
      apply Finset.sup_le_iff.mpr
      intro index _
      have bound := (chain.val.1 index).isLt
      unfold lower horizontal
      omega
    unfold walk
    omega
  have steps (a b) (ordered : a ≤ b) : walk a ≤ walk b ∧ walk b + a.val ≤ walk a + b.val := by
    have forward : Finset.univ.sup (lower a) ≤ Finset.univ.sup (lower b) := by
      apply Finset.sup_le_iff.mpr
      intro index member
      exact Finset.le_sup_of_le member (min_le_min_left _ (Nat.sub_le_sub_right ordered _))
    have backward : Finset.univ.sup (lower b) ≤ Finset.univ.sup (lower a) + (b.val - a.val) := by
      apply Finset.sup_le_iff.mpr
      intro index member
      have bound : lower a index ≤ Finset.univ.sup (lower a) := Finset.le_sup member
      unfold lower at *
      omega
    unfold walk
    omega
  let rank := OrderEmbedding.ofStrictMono _ (strictMono_orderHomOfSimplex chain rfl)
  refine ⟨fromRanks walk bounds steps, rank, fun index => ?_⟩
  have rankEq : (rank index).val = horizontal index + vertical index := rfl
  have ceiling : Finset.univ.sup (lower (rank index)) ≤ horizontal index := by
    apply Finset.sup_le_iff.mpr
    intro other _
    rcases le_total other index with before | after
    · exact (min_le_left _ _).trans (SSet.stdSimplex.monotone_apply chain.val.1 before)
    · have increasing : vertical index ≤ vertical other :=
        SSet.stdSimplex.monotone_apply chain.val.2 after
      unfold lower; omega
  have floor : lower (rank index) index ≤ Finset.univ.sup (lower (rank index)) :=
    Finset.le_sup (Finset.mem_univ index)
  have verticalBound : vertical index ≤ n := Nat.le_of_lt_succ (chain.val.2 index).isLt
  have through : walk (rank index) = horizontal index := by
    have leftBound : (rank index).val - n ≤ horizontal index := by omega
    have lowerBound : horizontal index ≤ lower (rank index) index := by
      unfold lower
      exact le_min le_rfl (by omega)
    exact le_antisymm (max_le leftBound ceiling)
      ((lowerBound.trans floor).trans (le_max_right _ _))
  exact Prod.ext (Fin.ext through) (Fin.ext (show
    (rank index).val - walk (rank index) = vertical index by omega))
abbrev ExtendGridChain := @p233_l27

private def horizontalSteps (chain : Maximal.{u} m n) :=
  Finset.univ.filter fun index : Fin (m + n) =>
    chain.val.1 index.castSucc < chain.val.1 index.succ

private def movesBefore {length : ℕ} (steps : Finset (Fin length)) (time : ℕ) :=
  Nat.count (fun position => position ∈ steps.image Fin.val) time

private lemma moveStep {length : ℕ} (steps : Finset (Fin length)) (index : Fin length) :
    movesBefore steps (index.val + 1) =
      movesBefore steps index.val + if index ∈ steps then 1 else 0 := by
  have member : index.val ∈ steps.image Fin.val ↔ index ∈ steps := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨other, belongs, same⟩ => Fin.ext same ▸ belongs,
      fun belongs => ⟨index, belongs, rfl⟩⟩
  simp only [movesBefore, Nat.count_succ, member]

private lemma moveTotal {length : ℕ} (steps : Finset (Fin length)) :
    movesBefore steps length = steps.card := by
  rw [movesBefore, Nat.count_eq_card_filter_range]
  have same : ((Finset.range length).filter fun index => index ∈ steps.image Fin.val) =
      steps.image Fin.val := by
    ext position
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨And.right, fun member => ⟨?_, member⟩⟩
    obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp member
    exact index.isLt
  rw [same, Finset.card_image_of_injective _ Fin.val_injective]

private lemma prefixRank (chain : Maximal.{u} m n) (time : Fin (m + n + 1)) :
    movesBefore (horizontalSteps chain) time.val = (chain.val.1 time).val := by
  have ranks := (RankAlongMaximalChain chain.val).mp chain.property
  induction time using Fin.induction with
  | zero =>
    have start := ranks 0
    rw [Fin.val_zero] at start
    exact (Nat.count_zero _).trans (Nat.eq_zero_of_add_eq_zero_right start).symm
  | succ index previous =>
    have left := ranks index.castSucc
    have right := ranks index.succ
    have increasing : (chain.val.1 index.castSucc).val ≤ (chain.val.1 index.succ).val :=
      SSet.stdSimplex.monotone_apply chain.val.1 index.castSucc_le_succ
    have other : (chain.val.2 index.castSucc).val ≤ (chain.val.2 index.succ).val :=
      SSet.stdSimplex.monotone_apply chain.val.2 index.castSucc_le_succ
    rw [Fin.val_castSucc] at left previous
    rw [Fin.val_succ] at right
    rw [Fin.val_succ, moveStep, previous]
    simp only [horizontalSteps, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    split <;> omega

def p233_l32 (m n : ℕ) :
    Maximal.{u} m n ≃ {steps : Finset (Fin (m + n)) // steps.card = m} where
  toFun chain := ⟨horizontalSteps chain, by
    have count := prefixRank chain (Fin.last _)
    rw [Fin.val_last, moveTotal] at count
    have rank := (RankAlongMaximalChain chain.val).mp chain.property (Fin.last _)
    simp only [Fin.val_last] at rank
    omega⟩
  invFun steps := by
    let walk (time : Fin (m + n + 1)) := movesBefore steps.val time.val
    have progress (a b : Fin (m + n + 1)) (ordered : a ≤ b) :
        walk a ≤ walk b ∧ walk b + a.val ≤ walk a + b.val := by
      let moved := fun position => position ∈ steps.val.image Fin.val
      have orderedValues : a.val ≤ b.val := ordered
      refine ⟨Nat.count_monotone moved orderedValues, ?_⟩
      have decompose : walk b = walk a +
          Nat.count (fun position => moved (a.val + position)) (b.val - a.val) := by
        simpa only [walk, movesBefore, moved, Nat.add_sub_of_le orderedValues] using
          Nat.count_add moved a.val (b.val - a.val)
      have bound := Nat.count_le (fun position => moved (a.val + position)) (n := b.val - a.val)
      omega
    refine fromRanks walk (fun time => ?_) progress
    have first : walk 0 = 0 := Nat.count_zero _
    have last : walk (Fin.last _) = m := (moveTotal _).trans steps.property
    have start := progress 0 time (Fin.zero_le _)
    have finish := progress time (Fin.last _) (Fin.le_last _)
    simp only [Fin.val_last] at finish
    omega
  left_inv chain := by
    refine nonDegenerate_ext₁ ?_ rfl
    apply SSet.stdSimplex.ext
    exact fun index => Fin.ext (prefixRank chain index)
  right_inv steps := by
    apply Subtype.ext
    ext index
    change index ∈ Finset.univ.filter (fun position : Fin (m + n) =>
      movesBefore steps.val position.val < movesBefore steps.val (position.val + 1)) ↔ index ∈ steps.val
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [moveStep]
    split <;> simp_all
abbrev StaircaseEncoding := p233_l32

theorem figure_11_2 :
    ∃ chain : Maximal.{u} 3 3, (StaircaseEncoding 3 3 chain).val = {0,3,5} ∧
      objEquiv chain.val 0 = (0,0) ∧ objEquiv chain.val 1 = (1,0) ∧
      objEquiv chain.val 3 = (1,2) ∧ objEquiv chain.val 5 = (2,3) := by
  let positions : {steps : Finset (Fin 6) // steps.card = 3} := ⟨{0,3,5}, by decide⟩
  let chain := (StaircaseEncoding.{u} 3 3).symm positions
  have steps : horizontalSteps chain = positions.val :=
    congrArg Subtype.val ((StaircaseEncoding.{u} 3 3).apply_symm_apply positions)
  have point (index : Fin 7) (horizontal vertical : Fin 4)
      (count : movesBefore positions.val index.val = horizontal.val)
      (rank : horizontal.val + vertical.val = index.val) :
      objEquiv chain.val index = (horizontal, vertical) := by
    have horizontalRank := prefixRank chain index
    rw [steps, count] at horizontalRank
    have total := (RankAlongMaximalChain chain.val).mp chain.property index
    exact Prod.ext (Fin.ext horizontalRank.symm)
      (Fin.ext (show (chain.val.2 index).val = vertical.val by omega))
  exact ⟨chain, steps, point 0 0 0 (by decide) rfl, point 1 1 0 (by decide) rfl,
    point 3 1 2 (by decide) rfl, point 5 2 3 (by decide) rfl⟩
abbrev IllustratedStaircase := figure_11_2

theorem p233_l35 (m n : ℕ) : Nat.card (Maximal.{u} m n) = (m + n).choose m := by
  rw [Nat.card_congr (StaircaseEncoding m n)]
  simp [Nat.card_eq_fintype_card, Fintype.card_finset_len]
abbrev NumberOfMaximalChains := p233_l35

theorem p233_l41 :
    Nat.card (Maximal.{u} 1 1) = 2 ∧
    ∀ chain : Maximal.{u} 1 1, objEquiv chain.val 0 = (0,0) ∧
      objEquiv chain.val 2 = (1,1) ∧
      (objEquiv chain.val 1 = (1,0) ∨ objEquiv chain.val 1 = (0,1)) := by
  refine ⟨NumberOfMaximalChains 1 1, fun chain => ?_⟩
  have rank := (RankAlongMaximalChain chain.val).mp chain.property
  have start : ∀ a b : Fin 2, a.val + b.val = 0 → (a,b) = (0,0) := by decide
  have middle : ∀ a b : Fin 2, a.val + b.val = 1 → (a,b) = (1,0) ∨ (a,b) = (0,1) := by decide
  have finish : ∀ a b : Fin 2, a.val + b.val = 2 → (a,b) = (1,1) := by decide
  exact ⟨start (chain.val.1 0) (chain.val.2 0) (rank 0),
    finish (chain.val.1 2) (chain.val.2 2) (rank 2),
    middle (chain.val.1 1) (chain.val.2 1) (rank 1)⟩
abbrev SquareTriangulation := p233_l41

theorem p233_l28_counterexample :
    ¬ ∃ (maximal : Maximal.{u} 1 1) (face : Fin 2 ↪o Fin 3),
      ∀ index, objEquiv maximal.val (face index) = (0,0) := by
  rintro ⟨maximal, face, constant⟩
  have strict := (StrictGridChains maximal.val).mp maximal.property
  exact (strict (face.strictMono (show (0 : Fin 2) < 1 by decide))).ne
    ((constant 0).trans (constant 1).symm)
abbrev RepeatedVertexIsNotASubchain := p233_l28_counterexample

theorem p233_l30_counterexample :
    Nat.card {chain : Maximal.{u} 1 1 // objEquiv chain.val 1 = (1,0)} ≤ 1 := by
  letI : Subsingleton {chain : Maximal.{u} 1 1 // objEquiv chain.val 1 = (1,0)} := by
    constructor
    intro first second
    apply Subtype.ext
    apply Subtype.ext
    apply objEquiv.injective
    apply DFunLike.ext
    intro index
    fin_cases index
    · exact (SquareTriangulation.2 first.val).1.trans (SquareTriangulation.2 second.val).1.symm
    · exact first.property.trans second.property.symm
    · exact (SquareTriangulation.2 first.val).2.1.trans (SquareTriangulation.2 second.val).2.1.symm
  let completions := {chain : Maximal.{u} 1 1 // objEquiv chain.val 1 = (1,0)}
  by_cases existsChain : Nonempty completions
  · exact (Nat.card_of_subsingleton (Classical.choice existsChain)).le
  · letI : IsEmpty completions := not_nonempty_iff.mp existsChain
    change Nat.card completions ≤ 1
    rw [Nat.card_of_isEmpty]
    exact zero_le_one
abbrev ExteriorSideHasAtMostOneCompletion := p233_l30_counterexample

-- `turnsRight` and `turnsUp` say that the missing point is a corner because of Errata Laures-040.
theorem p233_l30_corrected (chain : Maximal.{u} m n) (before corner after : Fin (m + n + 1))
    (enter : before.val + 1 = corner.val) (leave : corner.val + 1 = after.val)
    (turnsRight : chain.val.1 before < chain.val.1 after)
    (turnsUp : chain.val.2 before < chain.val.2 after) :
    Nat.card {other : Maximal.{u} m n //
      ∀ index, index ≠ corner → objEquiv other.val index = objEquiv chain.val index} = 2 := by
  have grows (path : Maximal.{u} m n) (a b : Fin (m + n + 1)) (ordered : a ≤ b) :
      (path.val.1 a).val ≤ (path.val.1 b).val ∧ (path.val.2 a).val ≤ (path.val.2 b).val :=
    ⟨SSet.stdSimplex.monotone_apply path.val.1 ordered,SSet.stdSimplex.monotone_apply path.val.2 ordered⟩
  have rank (path : Maximal.{u} m n) := (RankAlongMaximalChain path.val).mp path.property
  have rightValue : (chain.val.1 before).val < (chain.val.1 after).val := turnsRight
  have upValue : (chain.val.2 before).val < (chain.val.2 after).val := turnsUp
  have rankBefore := rank chain before
  have rankAfter := rank chain after
  let walk (height : ℕ) (t : Fin (m + n + 1)) := if t = corner then height else (chain.val.1 t).val
  have make (height : ℕ) (low : (chain.val.1 before).val ≤ height)
      (high : height ≤ (chain.val.1 before).val + 1) : ∃ path : Maximal.{u} m n,
      (path.val.1 corner).val = height ∧
      ∀ index, index ≠ corner → objEquiv path.val index = objEquiv chain.val index := by
    have bounded (t) : walk height t ≤ m ∧ walk height t ≤ t.val ∧ t.val ≤ walk height t + n := by
      have horizontal := (chain.val.1 t).isLt
      have vertical := (chain.val.2 t).isLt
      have horizontalAfter := (chain.val.1 after).isLt
      have verticalAfter := (chain.val.2 after).isLt
      have total := rank chain t
      dsimp only [walk]
      split
      · subst t; omega
      · omega
    have steps (a b) (ordered : a ≤ b) : walk height a ≤ walk height b ∧
        walk height b + a.val ≤ walk height a + b.val := by
      have values : a.val ≤ b.val := ordered
      have both := grows chain a b ordered
      have rankA := rank chain a
      have rankB := rank chain b
      dsimp only [walk]
      split <;> split
      · omega
      · subst a
        have different : corner.val ≠ b.val := fun same => ‹¬b = corner› (Fin.ext same.symm)
        have later := grows chain after b (show after.val ≤ b.val by omega)
        omega
      · subst b
        have different : corner.val ≠ a.val := fun same => ‹¬a = corner› (Fin.ext same.symm)
        have earlier := grows chain a before (show a.val ≤ before.val by omega)
        omega
      · omega
    refine ⟨fromRanks (walk height) bounded steps,if_pos rfl,fun index away => ?_⟩
    have same : walk height index = (chain.val.1 index).val := if_neg away
    have total := rank chain index
    exact Prod.ext (Fin.ext same) (Fin.ext (show
      index.val - walk height index = (chain.val.2 index).val by omega))
  obtain ⟨low,lowValue,lowAgrees⟩ := make _ le_rfl (Nat.le_succ _)
  obtain ⟨high,highValue,highAgrees⟩ := make _ (Nat.le_succ _) le_rfl
  have determined (first second : {other : Maximal.{u} m n //
      ∀ index, index ≠ corner → objEquiv other.val index = objEquiv chain.val index})
      (same : (first.val.val.1 corner).val = (second.val.val.1 corner).val) : first = second := by
    apply Subtype.ext
    refine nonDegenerate_ext₁ ?_ rfl
    apply SSet.stdSimplex.ext
    intro index
    by_cases atCorner : index = corner
    · rw [atCorner]; exact Fin.ext same
    · exact congrArg Prod.fst ((first.property index atCorner).trans (second.property index atCorner).symm)
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨low,lowAgrees⟩,⟨high,highAgrees⟩,fun same => ?_,Set.eq_univ_of_forall fun other => ?_⟩
  · have value := congrArg (fun path => (path.val.val.1 corner).val) same
    have := lowValue.symm.trans (value.trans highValue)
    omega
  · have start : (other.val.val.1 before).val = (chain.val.1 before).val :=
      congrArg (fun pair => pair.1.val) (other.property before (fun same => by rw [same] at enter; omega))
    have finish : (other.val.val.1 after).val = (chain.val.1 after).val :=
      congrArg (fun pair => pair.1.val) (other.property after (fun same => by rw [same] at leave; omega))
    have first := (grows other.val before corner (show before.val ≤ corner.val by omega)).1
    have second := (grows other.val corner after (show corner.val ≤ after.val by omega)).1
    rcases (show (other.val.val.1 corner).val = (chain.val.1 before).val ∨
        (other.val.val.1 corner).val = (chain.val.1 before).val + 1 by omega) with equal | equal
    · exact Or.inl (determined _ _ (equal.trans lowValue.symm))
    · exact Or.inr (determined _ _ (equal.trans highValue.symm))
abbrev InteriorCornerHasTwoCompletions := @p233_l30_corrected

def p234_l06 (chain : Maximal.{u} m n) :
    C(GeometricSimplex (m + n), GeometricSimplex m × GeometricSimplex n) :=
  ⟨fun weights => (stdSimplex.map chain.val.1 weights, stdSimplex.map chain.val.2 weights),
    (stdSimplex.continuous_map _).prodMk (stdSimplex.continuous_map _)⟩
abbrev StaircaseProjection := @p234_l06

theorem p234_l10 (chain : Maximal.{u} m n) (weights : GeometricSimplex (m + n)) :
    (∀ row, (StaircaseProjection chain weights).1 row =
      ∑ index with chain.val.1 index = row, weights index) ∧
    (∀ column, (StaircaseProjection chain weights).2 column =
      ∑ index with chain.val.2 index = column, weights index) :=
  ⟨weightAt _ _, weightAt _ _⟩
abbrev CoordinateBlockSums := @p234_l10

end Laures.ABasicCourseInTopology.Chapter11

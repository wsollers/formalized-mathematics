import Trench.IntroductionToRealAnalysis.Chapter04.Subsequences
import Trench.IntroductionToRealAnalysis.Chapter04.Endpoints

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open scoped Topology

def blockStart : ℕ → ℕ
  | 0 => 0
  | n+1 => blockStart n + (n+2)

lemma blockStartStrict : StrictMono blockStart :=
  strictMono_nat_of_lt_succ (by intro n; rw [blockStart]; omega)

lemma nextBlock (n : ℕ) : ∃ j, n < blockStart (j+1) :=
  ⟨n,lt_of_lt_of_le (Nat.lt_succ_self _) (blockStartStrict.id_le _)⟩

def staircase (n : ℕ) := ((n-blockStart (Nat.find (nextBlock n)):ℕ):ℝ)+1

-- @565:24-24 GrowingRowsExhibitEveryPositiveInteger
theorem answer_4_2_3 :
    (∀ j i : ℕ, i < j+2 → staircase (blockStart j+i) = i+1) ∧
    ∀ k : ℕ, 0 < k → sublimit staircase k := by
  have e (j i : ℕ) (h : i < j+2) : staircase (blockStart j+i) = i+1 := by
    have w : Nat.find (nextBlock (blockStart j+i)) = j := by
      apply le_antisymm
      · exact Nat.find_min' _ (by rw [blockStart]; omega)
      apply le_of_not_gt
      intro k
      have d := blockStartStrict.monotone (Nat.succ_le_of_lt k)
      have a := Nat.find_spec (nextBlock (blockStart j+i))
      exact a.not_ge (d.trans (Nat.le_add_right _ _))
    simp [staircase,w]
  refine ⟨e,fun k p => ⟨fun n => blockStart (n+k)+(k-1),
    fun _ _ h => Nat.add_lt_add_right (blockStartStrict (Nat.add_lt_add_right h _)) _,?_⟩⟩
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  rw [Function.comp_apply,e _ _ (by omega)]
  exact_mod_cast (show k = k-1+1 by omega)

-- @567:24-25 GeometricCancellationIsEntireAsAProductSeries
theorem answer_4_5_23 (x : ℝ) :
    OrderedSum (Power (Convolution
      (fun n => if n = 0 then 1 else if n = 1 then -1 else 0) (fun _ => 1)) x) 1 := by
  let f := fun n : ℕ => if n = 0 then (1:ℝ) else if n = 1 then -1 else 0
  have e (n) (h : 1 ≤ n) : Convolution f (fun _ => 1) n = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    induction k with
    | zero => norm_num [Convolution,p104_l38,Finset.sum_range_succ,f]
    | succ k ih =>
      simp only [Convolution,p104_l38,mul_one] at ih ⊢
      rw [Finset.sum_range_succ,ih (by omega)]; simp [f]
  have t := p212_l03 (x := Power (Convolution f (fun _ => 1)) x) 1
    (fun n h => by simp [Power,p106_l65,e n h])
  simpa [prefixSum,Power,p106_l65,Convolution,p104_l38,f] using t

-- @287:22-22 RatioLimitsForceTheSameRootLimit
theorem p287_l22_sandwich (u : ℕ → ℝ) (h : ∀ᶠ n in atTop, u n ≠ 0) (L : EReal)
    (t : Tendsto (liftSeq (ratio u)) atTop (𝓝 L)) :
    Tendsto (liftSeq (fun n => |u n|^(1/(n:ℝ)))) atTop (𝓝 L) := by
  have a := exercise_4_5_9_a u h
  have b := exercise_4_5_9_b u h
  simp only [abs_div] at a b
  let v := fun n : ℕ => |u n|^(1/(n:ℝ))
  have k : L ≤ eLow v := (theorem_4_1_12.mp t).2.symm.trans_le a
  have l : eHigh v ≤ L := b.trans_eq (theorem_4_1_12.mp t).1
  have m : eLow v ≤ eHigh v := (theorem_4_1_11 v).2.2
  exact theorem_4_1_12.mpr ⟨le_antisymm l (k.trans m),le_antisymm (m.trans l) k⟩

abbrev GrowingRowsExhibitEveryPositiveInteger := @answer_4_2_3 -- 565:24-24
abbrev GeometricCancellationIsEntireAsAProductSeries := @answer_4_5_23 -- 567:24-25
abbrev RatioLimitsForceTheSameRootLimit := @p287_l22_sandwich -- 287:22-22

end Trench.IntroductionToRealAnalysis.Chapter04

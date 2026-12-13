import Bruckner.ElementaryRealAnalysis.Chapter05.MonotoneLimits
import Mathlib.Data.Nat.Find
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Choose
import Mathlib.Topology.Order.Compact

/-! Exercise 5.9.20. Each rational is used twice: as a threshold on the
input axis and as a value to omit on the output axis. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set

theorem exercise_5_9_20_a :
    ¬ ∃ f : ℝ → ℝ, StrictMonoOn f (Icc 0 1) ∧
      f '' Icc 0 1 ⊆ range ((↑) : ℚ → ℝ) := by
  rintro ⟨f, hf, hr⟩
  have hm : MapsTo f (Icc 0 1) (range ((↑) : ℚ → ℝ)) := fun x hx => hr ⟨x, hx, rfl⟩
  have hc := hm.countable_of_injOn hf.injOn (countable_range _)
  obtain ⟨x, hx, hn⟩ := (hc.dense_compl ℝ).inter_open_nonempty (Ioo (0 : ℝ) 1)
    isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
  exact hn (Ioo_subset_Icc_self hx)

abbrev IncreasingImageCannotBeEntirelyRational := exercise_5_9_20_a

private abbrev Cell := {p : ℝ × ℝ // p.1 < p.2}
private def cellInterval (J : Cell) : Set ℝ := Icc J.val.1 J.val.2

private theorem splitCell (J : Cell) (q : ℝ) :
    ∃ P : Cell × Cell,
      (cellInterval P.1 ⊆ cellInterval J ∧ q ∉ cellInterval P.1) ∧
      (cellInterval P.2 ⊆ cellInterval J ∧ q ∉ cellInterval P.2) ∧
      ∀ u ∈ cellInterval P.1, ∀ v ∈ cellInterval P.2, u < v := by
  obtain ⟨c, hl, hr⟩ := exists_between J.property
  have hs : ∃ l r : ℝ, l < r ∧ Icc l r ⊆ cellInterval J ∧ q ∉ Icc l r := by
    by_cases h : q < c
    · exact ⟨c, J.val.2, hr, Icc_subset_Icc hl.le le_rfl, fun hq => h.not_ge hq.1⟩
    · obtain ⟨d, hd, hdc⟩ := exists_between hl
      exact ⟨J.val.1, d, hd, Icc_subset_Icc le_rfl (hdc.trans hr).le,
        fun hq => h (hq.2.trans_lt hdc)⟩
  obtain ⟨l, r, hlr, hsub, hq⟩ := hs
  obtain ⟨u, hlu, hur⟩ := exists_between hlr
  obtain ⟨v, huv, hvr⟩ := exists_between hur
  have hA : Icc l u ⊆ Icc l r := Icc_subset_Icc le_rfl hur.le
  have hB : Icc v r ⊆ Icc l r := Icc_subset_Icc (hlu.trans huv).le le_rfl
  refine ⟨(⟨(l, u), hlu⟩, ⟨(v, r), hvr⟩), ⟨hA.trans hsub, fun h => hq (hA h)⟩,
    ⟨hB.trans hsub, fun h => hq (hB h)⟩, ?_⟩
  intro x hx y hy
  exact hx.2.trans_lt (huv.trans_le hy.1)

theorem exercise_5_9_20_b :
    ∃ f : ℝ → ℝ, StrictMonoOn f (Icc 0 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, Irrational (f x) := by
  classical
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  choose cut hcut using splitCell
  let J : ℝ → ℕ → Cell := fun x =>
    Nat.rec (motive := fun _ => Cell) ⟨(0, 1), zero_lt_one⟩ fun n T =>
      if x < (q n : ℝ) then (cut T (q n)).1 else (cut T (q n)).2
  have step (x : ℝ) (n : ℕ) : J x (n + 1) =
      if x < (q n : ℝ) then (cut (J x n) (q n)).1 else (cut (J x n) (q n)).2 := rfl
  have hstep (x : ℝ) (n : ℕ) :
      cellInterval (J x (n + 1)) ⊆ cellInterval (J x n) ∧
        (q n : ℝ) ∉ cellInterval (J x (n + 1)) := by
    rw [step]
    split
    · exact (hcut (J x n) (q n)).1
    · exact (hcut (J x n) (q n)).2.1
  have hp (x : ℝ) : ∃ y : ℝ, ∀ n, y ∈ cellInterval (J x n) := by
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => cellInterval (J x n)) (fun n => (hstep x n).1)
      (fun n => nonempty_Icc.mpr (J x n).property.le) isCompact_Icc (fun _ => isClosed_Icc)
    exact ⟨y, mem_iInter.mp hy⟩
  choose f hf using hp
  refine ⟨f, ?_, ?_⟩
  · intro x _ y _ hxy
    have hsep : ∃ n, x < (q n : ℝ) ∧ ¬ y < (q n : ℝ) := by
      obtain ⟨r, hxr, hry⟩ := exists_rat_btwn hxy
      obtain ⟨n, rfl⟩ := hq r
      exact ⟨n, hxr, hry.not_gt⟩
    let k := Nat.find hsep
    have hk : x < (q k : ℝ) ∧ ¬ y < (q k : ℝ) := Nat.find_spec hsep
    have same (n : ℕ) (hn : n ≤ k) : J x n = J y n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have hn' : n < k := hn
        rw [step x n, step y n, ih hn'.le]
        by_cases hx : x < (q n : ℝ)
        · have hy : y < (q n : ℝ) :=
            not_not.mp fun h => Nat.find_min hsep hn' ⟨hx, h⟩
          rw [if_pos hx, if_pos hy]
        · have hy : ¬ y < (q n : ℝ) := fun h => hx (hxy.trans h)
          rw [if_neg hx, if_neg hy]
    have hx := hf x (k + 1)
    have hy := hf y (k + 1)
    rw [step x k, if_pos hk.1, same k le_rfl] at hx
    rw [step y k, if_neg hk.2] at hy
    exact (hcut (J y k) (q k)).2.2 _ hx _ hy
  · intro x _
    rintro ⟨r, hr⟩
    obtain ⟨n, rfl⟩ := hq r
    exact (hstep x n).2 (hr.symm ▸ hf x (n + 1))

abbrev IncreasingImageCanBeEntirelyIrrational := exercise_5_9_20_b

end Bruckner.ElementaryRealAnalysis.Chapter05

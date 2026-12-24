import Tao.Analysis2.Chapter01.OpenClosed
import Tao.Analysis2.Chapter07.OpenBoxes
import Tao.Analysis2.Chapter01.FiniteConvergence
import Mathlib.Logic.Denumerable

/-! Lemma 7.4.10, PDFs 174–175. Use rational endpoints within r/n
of each coordinate and compare the Euclidean and taxicab metrics. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set

abbrev p175_l04 (n : ℕ) :=
  {p : (Fin n → ℚ) × (Fin n → ℚ) // p.1 ≤ p.2}
abbrev RationalBox := p175_l04

variable {n : ℕ}

def asBox (p : RationalBox n) : BoxData n :=
  ⟨fun i => p.val.1 i,fun i => p.val.2 i,fun i => Rat.cast_le.mpr (p.property i)⟩

theorem p175_l06 (n : ℕ) : Countable (RationalBox n) := by
  unfold RationalBox p175_l04
  infer_instance

abbrev RationalBoxesCountable := p175_l06

variable [NeZero n]

theorem p175_l08 : Nonempty (RationalBox n ≃ (Fin (2*n) → ℚ)) := by
  let f (q : ℚ) : RationalBox n := ⟨(fun _ => q,fun _ => q),le_rfl⟩
  letI : Infinite (RationalBox n) := Infinite.of_injective f
    (fun _ _ h => congrArg (fun p : RationalBox n => p.val.1 0) h)
  letI : Infinite (Fin (2*n) → ℚ) := Infinite.of_injective (fun q : ℚ => fun _ => q)
    (fun _ _ h => congrFun h 0)
  infer_instance

abbrev RationalBoxCardinality := @p175_l08

theorem p175_l11 (x : Coordinates n) {r : ℝ} (hr : 0 < r) :
    ∃ p : RationalBox n, x ∈ inside (asBox p) ∧
      inside (asBox p) ⊆ Chapter01.OpenBall Chapter01.euclideanDistance x r := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h : 0 < r/n := div_pos hr hn
  choose a ha using fun i => exists_rat_btwn (sub_lt_self (x i) h)
  choose b hb using fun i => exists_rat_btwn (lt_add_of_pos_right (x i) h)
  let p : RationalBox n :=
    ⟨(a,b),fun i => Rat.cast_le.mp ((ha i).2.trans (hb i).1).le⟩
  refine ⟨p,fun i => ⟨(ha i).2,(hb i).1⟩,fun y hy => ?_⟩
  have hlt (i : Fin n) : |y i - x i| < r/n := by
    have hh : (a i : ℝ) < y i ∧ y i < (b i : ℝ) := hy i
    exact abs_lt.mpr ⟨by linarith [(ha i).1],by linarith [(hb i).2]⟩
  have he : Chapter01.taxicabDistance y x < r := by
    have hs : (∑ i, |y i - x i|) < ∑ _i : Fin n, r/n :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hlt i
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ hn.ne'] at hs
    exact hs
  exact (Chapter01.equation_1_1 y x).1.trans_lt he

abbrev RationalBoxInBall := @p175_l11

theorem lemma_7_4_10 {E : Set (Coordinates n)} (h : IsOpen E) :
    ∃ (J : Type), Countable J ∧ ∃ B : J → BoxData n, E = ⋃ j, inside (B j) := by
  let J := {p : RationalBox n // inside (asBox p) ⊆ E}
  refine ⟨J,inferInstance,fun p => asBox p.val,Subset.antisymm ?_
    (iUnion_subset fun p => p.property)⟩
  intro x hx
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp h x hx
  obtain ⟨p,hp,hb⟩ := p175_l11 x hr
  have hsub : inside (asBox p) ⊆ E := by
    intro y hy
    apply hs
    rw [Metric.mem_ball,← Chapter01.supDistance_eq_dist]
    exact (Chapter01.equation_1_2 y x).2.trans_lt (hb hy)
  exact mem_iUnion.mpr ⟨⟨p,hsub⟩,hp⟩

abbrev OpenSetCountableBoxes := @lemma_7_4_10

end

end Tao.Analysis2.Chapter07

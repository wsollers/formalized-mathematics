import Tao.Analysis1.AppendixA.Implication
import Tao.Analysis1.Chapter07.Boundary
import Mathlib.Tactic.FieldSimp

/-! §A.3. The arrows used in schematic proofs are local inference rules. -/

noncomputable section
namespace Tao.Analysis1.AppendixA

open Chapter06 Chapter07

variable {A B C D E F G H I : Prop}

theorem proposition_A_3_1 (ac : A → C) (cd : C → D) (db : D → B) : A → B := by
  intro a
  have c := ac a
  have d := cd c
  exact db d

abbrev DirectChain := @proposition_A_3_1

theorem proposition_A_3_2 (x : ℝ) (h : x = Real.pi) : Real.sin (x / 2) + 1 = 2 := by
  have half := congrArg (fun t : ℝ => t / 2) h
  have sine := (congrArg Real.sin half).trans Real.sin_pi_div_two
  rw [sine]
  norm_num

abbrev DirectSineCalculation := proposition_A_3_2

theorem p335_l09 (ac : A → C) (cd : C → D) (db : D → B) : A → B := by
  intro a
  apply db
  apply cd
  exact ac a

abbrev BackwardChain := @p335_l09

theorem p335_l12 (x : ℝ) (h : x = Real.pi) : Real.sin (x / 2) + 1 = 2 := by
  suffices Real.sin (x / 2) = 1 by rw [this]; norm_num
  suffices x / 2 = Real.pi / 2 by rw [this, Real.sin_pi_div_two]
  exact congrArg (fun t : ℝ => t / 2) h

abbrev BackwardSineCalculation := p335_l12

theorem p335_l15 (x : ℝ) (h : x = Real.pi) :
    proposition_A_3_2 x h = p335_l12 x h := rfl

abbrev SameSineProofInProp := p335_l15

def weightedTerms (r : ℝ) (i : ℕ) := Chapter06.count i * r ^ (i + 1)

theorem p335_l25 (r : ℝ) (hr : 0 < r) (i : ℕ) :
    0 < weightedTerms r i ∧
    |weightedTerms r (i + 1) / weightedTerms r i| =
      r * ratios Chapter06.count i := by
  have pos (j : ℕ) : 0 < weightedTerms r j := by
    unfold weightedTerms Chapter06.count
    positivity
  refine ⟨pos i, ?_⟩
  rw [abs_of_pos (div_pos (pos _) (pos _))]
  have p : 0 < Chapter06.count i := by unfold Chapter06.count; positivity
  unfold weightedTerms ratios
  rw [pow_succ r (i + 1)]
  field_simp
  <;> ring

abbrev WeightedTermRatio := p335_l25

theorem p335_l32 (r : ℝ) (hr : 0 < r) :
    Approaches (ratios (magnitude (weightedTerms r))) r := by
  have t := SuccessiveIntegerRatio.const_mul r
  rw [mul_one] at t
  apply t.congr
  intro i
  unfold ratios magnitude
  rw [← abs_div]
  exact (p335_l25 r hr i).2.symm

abbrev WeightedRatioLimit := p335_l32

theorem proposition_A_3_3 (r : ℝ) (hr : 0 < r) (h : r < 1) :
    SeriesConverges (weightedTerms r) := by
  suffices UpperLimit (ratios (magnitude (weightedTerms r))) < 1 from
    (corollary_7_5_3_a 1 (fun i => (p335_l25 r hr i).1.ne') this).2
  rw [((EqualEnvelopes _ _).mp (p335_l32 r hr)).1]
  exact EReal.coe_lt_coe_iff.mpr h

abbrev WeightedGeometricByRatio := proposition_A_3_3

theorem p335_l45 (ac : A → C) (cd : C → D) (db : D → B) : A → B := by
  intro a
  apply db
  have c := ac a
  exact cd c

abbrev MixedChain := @p335_l45

theorem p336_l04 (ac : A → C) (cd : C → D) (db : D → B) :
    proposition_A_3_1 ac cd db = p335_l09 ac cd db ∧
    p335_l09 ac cd db = p335_l45 ac cd db := ⟨rfl, rfl⟩

abbrev ChainRearrangements := @p336_l04

theorem proposition_A_3_4
    (ae : A → E) (ebf : E → B → F) (agd : A → G → D)
    (casesHI : H ∨ I) (fhc : F → H → C) (ahg : A → H → G)
    (ig : I → G) (igc : I → G → C) : A ∧ B → C ∧ D := by
  rintro ⟨a, b⟩
  have f := ebf (ae a) b
  suffices C ∧ G from ⟨this.1, agd a this.2⟩
  rcases casesHI with h | i
  · exact ⟨fhc f h, ahg a h⟩
  · have g := ig i
    exact ⟨igc i g, g⟩

abbrev SplitThenRejoin := @proposition_A_3_4

theorem p336_l26
    (ae : A → E) (ebf : E → B → F) (agd : A → G → D)
    (casesHI : H ∨ I) (fhc : F → H → C) (ahg : A → H → G)
    (ig : I → G) (igc : I → G → C) : A ∧ B → C ∧ D :=
  fun ⟨a, b⟩ => casesHI.elim
    (fun h => ⟨fhc (ebf (ae a) b) h, agd a (ahg a h)⟩)
    (fun i => ⟨igc i (ig i), agd a (ig i)⟩)

abbrev DirectCaseRearrangement := @p336_l26

theorem proposition_A_3_5 (bc : B → C) (acd : A → C → D) (clash : ¬(C ∧ D)) :
    A → ¬B := by
  intro a b
  have c := bc b
  exact clash ⟨c, acd a c⟩

abbrev ContradictIntermediateClaim := @proposition_A_3_5

end Tao.Analysis1.AppendixA

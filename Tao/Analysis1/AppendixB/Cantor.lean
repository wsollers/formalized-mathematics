import Tao.Analysis1.AppendixB.Ambiguity
import Tao.Analysis1.Chapter08.Cantor

/-! Exercise B.2.4. Read subsets back from decimals without a tail of nines. -/

noncomputable section
namespace Tao.Analysis1.AppendixB
open scoped Classical

def exercise_B_2_4_code (A : Set ℕ) : RealDecimal :=
  ⟨false,⟨if 0 ∈ A then 1 else 0,fun n => if n+1 ∈ A then 1 else 0⟩⟩
abbrev MembershipDecimal := exercise_B_2_4_code

theorem exercise_B_2_4_bridge (A : Set ℕ) :
    RealValue (MembershipDecimal A) = Chapter08.DecimalSubsetCode A := by
  have first : ((MembershipDecimal A).body.whole : ℝ) = Chapter08.digits A 0 := by
    by_cases h : 0 ∈ A <;>
      simp [MembershipDecimal,exercise_B_2_4_code,Chapter08.digits,Chapter08.digitWeight,h]
  have more : fractionTerm (MembershipDecimal A).body = fun n => Chapter08.digits A (n+1) := by
    funext n
    by_cases h : n+1 ∈ A <;>
      simp [fractionTerm,MembershipDecimal,exercise_B_2_4_code,placeUnit,
        Chapter08.digits,Chapter08.digitWeight,h,one_div]
  rw [Chapter08.p214_l13 A 0,RealValue,definition_B_2_1_value,magnitude,first,more]
  simp [MembershipDecimal,exercise_B_2_4_code,sign]
abbrev DecimalSpellingOfSubsetSeries := exercise_B_2_4_bridge

theorem exercise_B_2_4_injection :
    Function.Injective (fun A => RealValue (MembershipDecimal A)) := by
  have valid (A : Set ℕ) :
      Fits false (RealValue (MembershipDecimal A)) (digitsThrough (MembershipDecimal A).body) := by
    let d := (MembershipDecimal A).body
    have val : RealValue (MembershipDecimal A) = magnitude d := by
      simp [RealValue,definition_B_2_1_value,MembershipDecimal,exercise_B_2_4_code,sign,d]
    rw [val]
    intro n
    obtain ⟨lo,hi⟩ := exercise_B_2_3_bounds d n
    refine (cell_left d _ _).mpr ⟨lo,hi.lt_of_ne ?_⟩
    intro h
    have nine := (exercise_B_2_3_tails d n).2 h.symm n le_rfl
    by_cases hn : n+1 ∈ A <;> simp [d,MembershipDecimal,exercise_B_2_4_code,hn] at nine
  intro A B e
  have v := valid A
  change RealValue (MembershipDecimal A) = RealValue (MembershipDecimal B) at e
  rw [e] at v
  have b := exercise_B_2_3_unique v (valid B)
  ext i
  cases i with
  | zero =>
    have h := congrArg Mantissa.whole b
    by_cases ha : 0 ∈ A <;> by_cases hb : 0 ∈ B <;>
      simp [MembershipDecimal,exercise_B_2_4_code,ha,hb] at h ⊢
  | succ n =>
    have h := congrArg (fun d : Mantissa => (d.frac n).val) b
    by_cases ha : n+1 ∈ A <;> by_cases hb : n+1 ∈ B <;>
      simp [MembershipDecimal,exercise_B_2_4_code,ha,hb] at h ⊢
abbrev ReadMembershipAtEachDecimalPlace := exercise_B_2_4_injection

theorem exercise_B_2_4 : Uncountable ℝ := by
  letI := Chapter08.UncountableNaturalPowerSet
  exact exercise_B_2_4_injection.uncountable
abbrev UncountabilityByDecimalMembership := exercise_B_2_4

end Tao.Analysis1.AppendixB

import Tao.Analysis1.AppendixB.Ambiguity

/-! Proposition B.2.3 and Exercise B.2.2. The two spellings of one. -/

noncomputable section
namespace Tao.Analysis1.AppendixB
open Chapter05

def oneDecimal : RealDecimal := ⟨false,⟨1,fun _ => 0⟩⟩
def nineBody : Mantissa := ⟨0,fun _ => 9⟩
def nineDecimal : RealDecimal := ⟨false,nineBody⟩

theorem p355_l06 : RealValue oneDecimal = 1 := by
  simp [oneDecimal,RealValue,definition_B_2_1_value,sign,magnitude,fractionTerm]
abbrev OneFollowedByZeros := p355_l06

theorem p355_l08 : rationalCut nineBody = underOne := by
  have k (n : ℕ) : cut nineBody n = 1 - placeUnit n := by
    induction n with
    | zero => simp [nineBody,cut,digitsThrough,placeUnit]
    | succ n ih =>
      rw [cut_step,ih,fractionTerm,unit_succ]
      change 1 - placeUnit n + ((9 : ℕ) : ℝ) * (placeUnit n / 10) = _
      push_cast
      ring
  funext n
  have e : (rationalCut nineBody n : ℝ) = (underOne n : ℝ) := by
    simpa [rationalCut,underOne,mesh,cut,placeUnit,div_eq_mul_inv,inv_pow] using k (n+1)
  exact_mod_cast e
abbrev NinesStartWithNineTenths := p355_l08

theorem p355_l10 : RealValue nineDecimal = 1 := by
  obtain ⟨h,lim⟩ := p349_l13 nineBody
  have e : Equivalent (rationalCut nineBody) (fun _ => 1) := by
    rw [p355_l08]
    exact StreamEquivalence.trans (StreamEquivalence.symm OpposingApproximations)
      NinesRepresentOne.2
  have eq : FormalLimit (pack (rationalCut nineBody) h) = 1 :=
    ((SameClass (pack (rationalCut nineBody) h) (fixed 1)).mpr e).trans Real.mk_one
  have v := lim.symm.trans eq
  simpa [nineDecimal,RealValue,definition_B_2_1_value,sign] using v
abbrev OneByFormalLimitOfNines := p355_l10

theorem proposition_B_2_3 : oneDecimal ≠ nineDecimal ∧
    RealValue oneDecimal = 1 ∧ RealValue nineDecimal = 1 := by
  refine ⟨?_,p355_l06,p355_l10⟩
  intro h
  have e : (1 : ℕ) = 0 := congrArg (fun s : RealDecimal => s.body.whole) h
  exact Nat.one_ne_zero e
abbrev DistinctDecimalSpellingsOfOne := proposition_B_2_3

theorem exercise_B_2_2 (s : RealDecimal) :
    RealValue s = 1 ↔ s = oneDecimal ∨ s = nineDecimal := by
  constructor
  · intro hs
    obtain ⟨a,b,_,_,_,all⟩ := exercise_B_2_3_two 1 ⟨1,0,by norm_num⟩
    have diff := proposition_B_2_3.1
    rcases all oneDecimal p355_l06 with h | h <;>
      rcases all nineDecimal p355_l10 with k | k
    · exact False.elim (diff (h.trans k.symm))
    · rw [h,k]; exact all s hs
    · rw [h,k,or_comm]; exact all s hs
    · exact False.elim (diff (h.trans k.symm))
  · rintro (rfl | rfl)
    · exact p355_l06
    · exact p355_l10
abbrev NoThirdSpellingOfOne := exercise_B_2_2

end Tao.Analysis1.AppendixB

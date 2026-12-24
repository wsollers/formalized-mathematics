import Tao.Analysis2.Chapter04.UnitCircleAngles

/-! Definition 5.1.1 through Remark 5.1.3 (PDF 108).
Translate by a positive multiple inductively, then change the argument
to turn a backward translation into a forward one. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04 Complex

def definition_5_1_1 (L : ℝ) (f : ℝ → ℂ) := 0 < L ∧ ∀ x, f (x+L) = f x

abbrev Periodic := definition_5_1_1

variable {L : ℝ} {f : ℝ → ℂ}

theorem naturalTranslation (hf : Periodic L f) (k : ℕ) (x : ℝ) :
    f (x+k*L) = f x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,hf.2,ih]

theorem remark_5_1_3 (hf : Periodic L f) (k : ℤ) (x : ℝ) :
    f (x+k*L) = f x := by
  cases k with
  | ofNat n => exact naturalTranslation hf n x
  | negSucc n =>
    rw [Int.cast_negSucc,Nat.cast_succ,neg_mul,← sub_eq_add_neg]
    exact (show f x = f (x - ((n:ℝ)+1)*L) by
      simpa only [Nat.cast_succ,sub_add_cancel] using
        naturalTranslation hf (n+1) (x - ((n:ℝ)+1)*L)).symm

abbrev IntegerTranslation := @remark_5_1_3

theorem p108_l29 (hf : Periodic 1 f) (k : ℤ) (x : ℝ) : f (x+k) = f x := by
  simpa only [mul_one] using remark_5_1_3 hf k x

abbrev UnitPeriodTranslation := @p108_l29

def imaginaryExp (t : ℝ) := complexExp (I*t)

theorem example_5_1_2 :
    Periodic (2*firstSineZero) (fun x => Real.sin x) ∧
    Periodic (2*firstSineZero) (fun x => Real.cos x) ∧
    Periodic (2*firstSineZero) imaginaryExp := by
  have hp : 0 < 2 * firstSineZero := mul_pos two_pos p104_l06.1
  refine ⟨⟨hp,fun x => ?_⟩,⟨hp,fun x => ?_⟩,hp,fun x => ?_⟩
  · exact congrArg Complex.ofReal (theorem_4_7_5_a x).2.2.2
  · exact congrArg Complex.ofReal (theorem_4_7_5_a x).2.2.1
  · unfold imaginaryExp
    rw [(theorem_4_7_2_f _).1,(theorem_4_7_5_a x).2.2.1,(theorem_4_7_5_a x).2.2.2,
      (theorem_4_7_2_f x).1]

abbrev TrigonometricPeriods := example_5_1_2

theorem example_5_1_2_multiples (hf : Periodic L f) {n : ℕ} (hn : 0 < n) :
    Periodic (n*L) f :=
  ⟨mul_pos (by exact_mod_cast hn) hf.1,naturalTranslation hf n⟩

abbrev PositiveMultiplesOfPeriods := @example_5_1_2_multiples

theorem example_5_1_2_identity (L : ℝ) : ¬Periodic L (fun x => x) := by
  intro h
  exact h.1.ne' (by simpa using h.2 0)

abbrev IdentityHasNoPeriod := example_5_1_2_identity

theorem example_5_1_2_constant (hL : 0 < L) (z : ℂ) : Periodic L (fun _ => z) :=
  ⟨hL,fun _ => rfl⟩

abbrev ConstantHasEveryPeriod := @example_5_1_2_constant

end

end Tao.Analysis2.Chapter05

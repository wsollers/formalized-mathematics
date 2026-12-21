import OSearcoid.MetricSpaces.Chapter01.Metrics

namespace OSearcoid.MetricSpaces.Chapter01

variable {Letter : Type*} [DecidableEq Letter]

def mismatches : List Letter → List Letter → ℕ
  | [], right => right.length
  | left :: rest, [] => rest.length + 1
  | left :: rest, right :: tail => (if left = right then 0 else 1) + mismatches rest tail

private theorem reverseCount (a b : List Letter) : mismatches a b = mismatches b a := by
  induction a generalizing b with
  | nil => cases b <;> simp [mismatches]
  | cons letter tail previous =>
    cases b <;> simp [mismatches, previous, eq_comm]

private theorem lengthBounds (a b : List Letter) :
    a.length ≤ mismatches a b + b.length ∧ mismatches a b ≤ a.length + b.length := by
  induction a generalizing b with
  | nil => simp [mismatches]
  | cons letter tail previous =>
    cases b with
    | nil => simp [mismatches]
    | cons other rest =>
      have bounds := previous rest
      simp only [mismatches, List.length_cons]
      split <;> omega

private theorem spellingTriangle (a b c : List Letter) :
    mismatches a c ≤ mismatches a b + mismatches b c := by
  induction a generalizing b c with
  | nil =>
    simp only [mismatches]
    rw [reverseCount b c, add_comm]
    exact (lengthBounds c b).1
  | cons letter tail previous =>
    cases b with
    | nil =>
      simpa [mismatches] using (lengthBounds (letter :: tail) c).2
    | cons middle rest =>
      cases c with
      | nil =>
        simpa [mismatches] using (lengthBounds (letter :: tail) (middle :: rest)).1
      | cons last suffix =>
        have bound := previous rest suffix
        simp only [mismatches]
        split_ifs <;> first | omega | grind

theorem exercise_1_7 (Letter : Type*) [DecidableEq Letter] :
    IsMetric (fun a b : List Letter => (mismatches a b : ℝ)) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _, ?_,
    fun a b => congrArg Nat.cast (reverseCount a b), ?_⟩
  · intro a b
    rw [Nat.cast_eq_zero]
    induction a generalizing b with
    | nil => cases b <;> simp [mismatches]
    | cons letter tail previous =>
      cases b with
      | nil => simp [mismatches]
      | cons other rest =>
        by_cases equal : letter = other <;> simp [mismatches, equal, previous]
  intro a b c
  exact_mod_cast spellingTriangle a b c
abbrev PaddedSpellingMetric := @exercise_1_7

theorem p295_l60 :
    mismatches "kiss".toList "curse".toList = 4 ∧
    mismatches "complement".toList "compliment".toList = 1 ∧
    mismatches "torture".toList "pleasure".toList = 8 := by decide
abbrev PositionalSpellingExamples := p295_l60

end OSearcoid.MetricSpaces.Chapter01

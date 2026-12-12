import Abbott.UnderstandingAnalysis.Chapter01.Cardinality

namespace Abbott.UnderstandingAnalysis.Chapter01

def TriangleIndex : ℕ → ℕ
  | 0 => 0
  | n+1 => TriangleIndex n + n + 1

def DiagonalPair (p : ℕ × ℕ) : ℕ := TriangleIndex (p.1+p.2)+p.2

theorem TriangleIndexStrictMono : StrictMono TriangleIndex := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [TriangleIndex]
  omega

theorem DiagonalPairBijective : Function.Bijective DiagonalPair := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    have he : TriangleIndex (a+b)+b = TriangleIndex (c+d)+d := h
    have hab : a+b = c+d := by
      rcases lt_trichotomy (a+b) (c+d) with hlt | heq | hgt
      · have hm := TriangleIndexStrictMono.monotone (Nat.succ_le_of_lt hlt)
        simp only [TriangleIndex] at hm
        omega
      · exact heq
      · have hm := TriangleIndexStrictMono.monotone (Nat.succ_le_of_lt hgt)
        simp only [TriangleIndex] at hm
        omega
    rw [hab] at he
    have hbd : b=d := Nat.add_left_cancel he
    have hac : a=c := by omega
    exact Prod.ext hac hbd
  · intro n
    induction n with
    | zero => exact ⟨(0,0),rfl⟩
    | succ n ih =>
      obtain ⟨⟨a,b⟩,he⟩ := ih
      cases a with
      | zero =>
        refine ⟨(b+1,0), ?_⟩
        simpa [DiagonalPair,TriangleIndex] using he
      | succ a =>
        refine ⟨(a,b+1), ?_⟩
        change TriangleIndex (a+(b+1))+(b+1) = n+1
        change TriangleIndex (a+1+b)+b = n at he
        have hidx : a+(b+1) = a+1+b := by omega
        rw [hidx]
        omega

noncomputable def PositiveDiagonalPairEquivalence : ℕ+ × ℕ+ ≃ ℕ+ :=
  (Equiv.prodCongr Equiv.pnatEquivNat Equiv.pnatEquivNat).trans
    ((Equiv.ofBijective DiagonalPair DiagonalPairBijective).trans Equiv.pnatEquivNat.symm)

theorem theorem_P043L025 :
    Function.Bijective PositiveDiagonalPairEquivalence ∧
    PositiveDiagonalPairEquivalence (1,1) = 1 ∧
    PositiveDiagonalPairEquivalence (1,2) = 3 ∧
    PositiveDiagonalPairEquivalence (2,1) = 2 ∧
    PositiveDiagonalPairEquivalence (1,3) = 6 ∧
    PositiveDiagonalPairEquivalence (2,2) = 5 ∧
    PositiveDiagonalPairEquivalence (3,1) = 4 := by
  exact ⟨PositiveDiagonalPairEquivalence.bijective, rfl, rfl, rfl, rfl, rfl, rfl⟩
abbrev DiagonalEnumerationMatchesBookArray := theorem_P043L025

end Abbott.UnderstandingAnalysis.Chapter01

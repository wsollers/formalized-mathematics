import Bartle.RealAnalysis.Chapter01.Countable
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic.Positivity

/-! §1.3. Traverse the positive lattice by sum, breaking ties by the first coordinate.
Both coordinates and the rank are shifted down by one. -/

namespace Bartle.RealAnalysis.Chapter01

open Set Function

def diagonalStart : ℕ → ℕ
  | 0 => 0
  | k+1 => diagonalStart k + k + 1

def rankPair (p : ℕ × ℕ) := diagonalStart (p.1+p.2) + p.1

private theorem before_next (p : ℕ × ℕ) :
    rankPair p < diagonalStart (p.1+p.2+1) := by
  change diagonalStart (p.1+p.2) + p.1 < diagonalStart (p.1+p.2) + (p.1+p.2) + 1
  omega

private theorem earlier {p q : ℕ × ℕ} (h : p.1+p.2 < q.1+q.2) : rankPair p < rankPair q := by
  have hm : StrictMono diagonalStart := strictMono_nat_of_lt_succ fun k => by
    change diagonalStart k < diagonalStart k + k + 1
    omega
  have step : p.1+p.2+1 ≤ q.1+q.2 := h
  exact (before_next p).trans_le ((hm.monotone step).trans (Nat.le_add_right _ _))

theorem p030_l39 (p q : ℕ × ℕ) (k : ℕ) :
    (rankPair p < rankPair q ↔ p.1+p.2 < q.1+q.2 ∨
      (p.1+p.2 = q.1+q.2 ∧ p.1 < q.1)) ∧
    {z : ℕ × ℕ | z.1+z.2 = k}.Finite := by
  constructor
  · rcases lt_trichotomy (p.1+p.2) (q.1+q.2) with h|h|h
    · exact iff_of_true (earlier h) (Or.inl h)
    · simp [rankPair,h]
    · exact iff_of_false (earlier h).not_gt (by omega)
  · apply ((finite_le_nat k).prod (finite_le_nat k)).subset
    intro z hz
    change z.1 + z.2 = k at hz
    exact ⟨show z.1 ≤ k by omega,show z.2 ≤ k by omega⟩

theorem theorem_1_3_8 : Bijective rankPair ∧ definition_1_3_6_a (ℕ × ℕ) := by
  have h : Bijective rankPair := by
    constructor
    · intro p q he
      have h₁ := (p030_l39 p q 0).1
      have h₂ := (p030_l39 q p 0).1
      apply Prod.ext <;> omega
    · intro n
      induction n with
      | zero => exact ⟨(0,0),rfl⟩
      | succ n ih =>
        obtain ⟨⟨a,b⟩,rfl⟩ := ih
        cases b with
        | zero =>
          refine ⟨(0,a+1),?_⟩
          simp [rankPair,diagonalStart]
        | succ b =>
          refine ⟨(a+1,b),?_⟩
          simp only [rankPair,Nat.succ_eq_add_one, show a+1+b = a+(b+1) by omega]
          omega
  exact ⟨h,⟨(Equiv.ofBijective _ h).symm⟩⟩

noncomputable def diagonal : ℕ ≃ (ℕ × ℕ) := (Equiv.ofBijective rankPair theorem_1_3_8.1).symm

theorem figure_1_3_1 :
    [(0,0),(0,1),(1,0),(0,2),(1,1),(2,0),(0,3),(1,2),(2,1),(3,0)].map rankPair =
      [0,1,2,3,4,5,6,7,8,9] := by decide

def latticeFraction (z : ℕ × ℕ) : ℚ := ((z.1 : ℚ)+1)/((z.2 : ℚ)+1)

theorem figure_1_3_2 :
    [0,1,2,3,4,5,6].map (latticeFraction ∘ diagonal) =
      [1,1/2,2,1/3,2/2,3,1/4] := by
  have h (p : ℕ × ℕ) : diagonal (rankPair p) = p := diagonal.apply_symm_apply p
  change [latticeFraction (diagonal (rankPair (0,0))),latticeFraction (diagonal (rankPair (0,1))),
    latticeFraction (diagonal (rankPair (1,0))),latticeFraction (diagonal (rankPair (0,2))),
    latticeFraction (diagonal (rankPair (1,1))),latticeFraction (diagonal (rankPair (2,0))),
    latticeFraction (diagonal (rankPair (0,3)))] = _
  simp only [h]
  norm_num [latticeFraction]

theorem p031_l48 :
    latticeFraction (0,1) = latticeFraction (1,3) ∧ ¬Injective (latticeFraction ∘ diagonal) := by
  have h : latticeFraction (0,1) = latticeFraction (1,3) := by norm_num [latticeFraction]
  refine ⟨h,fun hi => ?_⟩
  have e : diagonal.symm (0,1) = diagonal.symm (1,3) := hi (by simpa only
    [comp_apply,Equiv.apply_symm_apply] using h)
  exact (by decide : (0,1) ≠ ((1,3) : ℕ × ℕ)) (diagonal.symm.injective e)

theorem p031_l50 :
    range latticeFraction = Ioi 0 ∧ range (latticeFraction ∘ diagonal) = Ioi 0 ∧
    (Ioi (0 : ℚ)).Countable := by
  have h : range latticeFraction = Ioi 0 := by
    ext q
    constructor
    · rintro ⟨p,rfl⟩
      change 0 < latticeFraction p
      unfold latticeFraction
      positivity
    · intro hq
      have hp := Rat.num_pos.mpr (show 0 < q from hq)
      have hd := q.den_pos
      refine ⟨(q.num.toNat-1,q.den-1),?_⟩
      have hn : (((q.num.toNat-1 : ℕ) : ℚ)+1) = q.num := by
        exact_mod_cast (show ((q.num.toNat-1 : ℕ) : ℤ)+1 = q.num by omega)
      have he : (((q.den-1 : ℕ) : ℚ)+1) = q.den := by
        exact_mod_cast (show q.den-1+1 = q.den by omega)
      exact (congrArg₂ (fun a b : ℚ => a/b) hn he).trans q.num_div_den
  refine ⟨h,?_,h ▸ countable_range latticeFraction⟩
  rw [range_comp,diagonal.surjective.range_eq,image_univ,h]

theorem p032_l13 : (Iio (0 : ℚ)).Countable ∧
    Iio (0 : ℚ) ∪ {0} ∪ Ioi 0 = univ ∧ (univ : Set ℚ).Countable := by
  have hn : (Iio (0 : ℚ)).Countable := by
    apply (p031_l50.2.2.image (fun q => -q)).mono
    intro q hq
    exact ⟨-q,mem_Ioi.mpr (neg_pos.mpr (mem_Iio.mp hq)),neg_neg _⟩
  have e : Iio (0 : ℚ) ∪ {0} ∪ Ioi 0 = univ := by
    refine eq_univ_of_forall fun q => ?_
    rcases lt_trichotomy q 0 with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  exact ⟨hn,e,e ▸ (hn.union (countable_singleton 0)).union p031_l50.2.2⟩

theorem theorem_1_3_11 : definition_1_3_6_a ℚ := by
  apply p030_l18 (countable_univ_iff.mp p032_l13.2.2)
  apply Infinite.of_injective (fun n : ℕ => (n : ℚ)+1)
  intro i j h
  exact_mod_cast (add_right_cancel h : (i : ℚ) = j)

theorem p013_l30 : Countable ℚ ∧ Infinite ℚ := by
  obtain ⟨e⟩ := theorem_1_3_11
  exact ⟨e.countable_iff.mp inferInstance,e.infinite_iff.mp inferInstance⟩

abbrev DiagonalOrder := @p030_l39
abbrev LatticeEnumeration := @theorem_1_3_8
abbrev FirstFourDiagonals := @figure_1_3_1
abbrev PositiveFractionArray := @figure_1_3_2
abbrev RepeatedRational := @p031_l48
abbrev EnumeratePositiveRationals := @p031_l50
abbrev SignedRationals := @p032_l13
abbrev RationalEnumeration := @theorem_1_3_11
abbrev RationalPreview := @p013_l30

end Bartle.RealAnalysis.Chapter01

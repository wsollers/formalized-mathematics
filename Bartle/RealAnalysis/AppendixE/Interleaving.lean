import Bartle.RealAnalysis.AppendixE.Waves
import Bartle.RealAnalysis.Chapter11.CantorPoints
import Bartle.RealAnalysis.Chapter11.Metrics

namespace Bartle.RealAnalysis.AppendixE
noncomputable section
open Set Chapter02 Real

abbrev Bits := ℕ → Fin 2
def binaryTerm (a : Bits) (r k : ℕ) := ((a (2*k+r)).val : ℝ) / 2^(k+1)

theorem laneSum (a : Bits) (r : ℕ) :
    HasSum (binaryTerm a r) (ofDigits fun k => a (2*k+r)) := by
  have e : binaryTerm a r = ofDigitsTerm (fun k => a (2*k+r)) := by
    funext k
    simp only [binaryTerm, ofDigitsTerm, Nat.cast_ofNat, div_eq_mul_inv]
  rw [e]
  exact (summable_ofDigitsTerm (digits := fun k => a (2*k+r))).hasSum

theorem p367_l37 (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ a : Bits, HasSum (binaryTerm a 0) x ∧ HasSum (binaryTerm a 1) y := by
  obtain ⟨u, eu, _⟩ := p060_l57 x hx
  obtain ⟨v, ev, _⟩ := p060_l57 y hy
  let a : Bits := fun n => if n % 2 = 0 then u (n/2) else v (n/2)
  have A : (fun k => a (2*k+0)) = u := by
    funext k
    dsimp only [a]
    rw [if_pos (by omega), show (2*k+0)/2 = k by omega]
  have B : (fun k => a (2*k+1)) = v := by
    funext k
    dsimp only [a]
    rw [if_neg (by omega), show (2*k+1)/2 = k by omega]
  have l := laneSum a 0
  have r := laneSum a 1
  rw [A, eu] at l
  rw [B, ev] at r
  exact ⟨a, l, r⟩

def doubled (a : Bits) (k : ℕ) : Fin 3 := ⟨2 * (a k).val, by have := (a k).isLt; omega⟩
def p367_l40 (a : Bits) := ofDigits (doubled a)

theorem p367_l45 (a : Bits) :
    HasSum (fun k => 2 * ((a k).val : ℝ) / 3^(k+1)) (p367_l40 a) := by
  have e : (fun k => 2 * ((a k).val : ℝ) / 3^(k+1)) = ofDigitsTerm (doubled a) := by
    funext k
    simp only [ofDigitsTerm, doubled, Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]
  rw [e]
  exact (summable_ofDigitsTerm (digits := doubled a)).hasSum

theorem p368_l03 (a : Bits) : p367_l40 a ∈ cantorSet ∧ p367_l40 a ∈ Icc (0 : ℝ) 1 := by
  have h : p367_l40 a ∈ cantorSet := Chapter11.p330_l13.mpr ⟨doubled a, fun i => by
    intro e
    have v := congrArg Fin.val e
    change 2 * (a i).val = 1 at v
    omega, rfl⟩
  exact ⟨h, cantorSet_subset_unitInterval h⟩

theorem scaledCode (a : Bits) (n : ℕ) :
    3^n * p367_l40 a = (numeral (doubled a) n : ℝ) + p367_l40 (tailAt a n) := by
  have h := scaleDigits (by decide : 1 < 3) (doubled a) n
  rw [Nat.cast_ofNat] at h
  exact h

theorem p368_l04 (a : Bits) :
    (a 0 = 0 → p367_l40 a ∈ Icc (0 : ℝ) (1/3) ∧ p367_l21 (p367_l40 a) = 0) ∧
    (a 0 = 1 → p367_l40 a ∈ Icc (2/3 : ℝ) 1 ∧ p367_l21 (p367_l40 a) = 1) := by
  have e := scaledCode a 1
  obtain ⟨l, u⟩ := (p368_l03 (tailAt a 1)).2
  constructor
  · intro h
    have v : numeral (doubled a) 1 = 0 := by norm_num [numeral, doubled, h]
    rw [v, Nat.cast_zero, pow_one] at e
    have b : p367_l40 a ∈ Icc (0 : ℝ) (1/3) := ⟨by linarith, by linarith⟩
    exact ⟨b, (p367_l23 _).1 b⟩
  · intro h
    have v : numeral (doubled a) 1 = 2 := by norm_num [numeral, doubled, h]
    rw [v, Nat.cast_ofNat, pow_one] at e
    have b : p367_l40 a ∈ Icc (2/3 : ℝ) 1 := ⟨by linarith, by linarith⟩
    exact ⟨b, (p367_l23 _).2.2 b⟩

theorem p368_l05 (a : Bits) :
    p367_l21 (p367_l40 a) = ((a 0).val : ℝ) ∧
    p367_l21 ((a 0).val : ℝ) = ((a 0).val : ℝ) := by
  rcases show a 0 = 0 ∨ a 0 = 1 by omega with h | h
  · have e : p367_l21 0 = 0 := (p367_l23 0).1 (by norm_num)
    simpa [h] using And.intro ((p368_l04 a).1 h).2 e
  · have e : p367_l21 1 = 1 := (p367_l23 1).2.2 (by norm_num)
    simpa [h] using And.intro ((p368_l04 a).2 h).2 e

-- An initial zero forces the first extracted prefix to be zero, not positive.
theorem p368_l06_counterexample :
    ∃ a : Bits, HasSum (binaryTerm a 0) 0 ∧ HasSum (binaryTerm a 1) 0 ∧
      p367_l40 a ∈ Icc (0 : ℝ) 1 ∧
      ¬ ∃ m : ℕ, 0 < m ∧ 3^1 * p367_l40 a = 2 * (m : ℝ) + p367_l40 (tailAt a 1) := by
  let a : Bits := fun _ => 0
  have zeroLane (r : ℕ) : HasSum (binaryTerm a r) 0 := by
    simpa [a, ofDigits, ofDigitsTerm] using laneSum a r
  refine ⟨a, zeroLane 0, zeroLane 1, (p368_l03 a).2, ?_⟩
  rintro ⟨m, p, e⟩
  have z : numeral (doubled a) 1 = 0 := by norm_num [numeral, doubled, a]
  have s := scaledCode a 1
  rw [z, Nat.cast_zero] at s
  linarith [show (0 : ℝ) < m by exact_mod_cast p]

theorem p368_l06_corrected (a : Bits) (n : ℕ) :
    ∃ m : ℕ, 3^n * p367_l40 a = 2 * (m : ℝ) + p367_l40 (tailAt a n) ∧
      HasSum (fun k => 2 * ((a (k+n)).val : ℝ) / 3^(k+1)) (p367_l40 (tailAt a n)) := by
  have E : ∃ m : ℕ, numeral (doubled a) n = 2*m := by
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨3*m + (a n).val, ?_⟩
      rw [numeral, hm]
      change 3*(2*m) + 2*(a n).val = _
      ring
  obtain ⟨m, hm⟩ := E
  exact ⟨m, by rw [scaledCode, hm, Nat.cast_mul, Nat.cast_ofNat], p367_l45 (tailAt a n)⟩

theorem p368_l14 (a : Bits) (n : ℕ) :
    p367_l21 (3^n * p367_l40 a) = ((a n).val : ℝ) := by
  obtain ⟨m, e, _⟩ := p368_l06_corrected a n
  rw [e, add_comm, mul_comm (2 : ℝ), p367_l21_properties.2.2.1.nat_mul m _]
  simpa only [tailAt, zero_add] using (p368_l05 (tailAt a n)).1

theorem recoverLane (a : Bits) (r : ℕ) :
    coordinate r (p367_l40 a) = ∑' k, binaryTerm a r k := by
  unfold coordinate
  apply tsum_congr
  intro k
  rw [wave, p368_l14, binaryTerm]

theorem p368_l17 (a : Bits) {x : ℝ} (hx : HasSum (binaryTerm a 0) x) :
    (p367_l26 (p367_l40 a)).1 = (∑' k, binaryTerm a 0 k) ∧ (p367_l26 (p367_l40 a)).1 = x :=
  ⟨recoverLane a 0, (recoverLane a 0).trans hx.tsum_eq⟩

theorem p368_l25 (a : Bits) {y : ℝ} (hy : HasSum (binaryTerm a 1) y) :
    (p367_l26 (p367_l40 a)).2 = (∑' k, binaryTerm a 1 k) ∧ (p367_l26 (p367_l40 a)).2 = y :=
  ⟨recoverLane a 1, (recoverLane a 1).trans hy.tsum_eq⟩

theorem p368_l31 :
    p367_l26 '' Icc 0 1 = square ∧
    ContinuousOn (WithLp.toLp 2 ∘ p367_l26) (Icc 0 1) ∧
    (WithLp.toLp 2 ∘ p367_l26) '' Icc 0 1 = WithLp.toLp 2 '' square := by
  have S : SurjOn p367_l26 (Icc 0 1) square := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨a, u, v⟩ := p367_l37 x y hx hy
    exact ⟨p367_l40 a, (p368_l03 a).2, Prod.ext (p368_l17 a u).2 (p368_l25 a v).2⟩
  have e := S.image_eq_of_mapsTo p367_l35.2
  exact ⟨e, (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp_continuousOn p367_l35.1,
    by rw [Set.image_comp, e]⟩

abbrev InterleavedBinaryExpansions := @p367_l37
abbrev DoubledBitParameter := @p367_l40
abbrev TernaryParameterSeries := @p367_l45
abbrev ParameterInClosedUnitSegment := @p368_l03
abbrev FirstBitPlateauCases := @p368_l04
abbrev ReadFirstBitAndFixBothBits := @p368_l05
abbrev PositiveTernaryPrefixObstruction := @p368_l06_counterexample
abbrev EvenPrefixAndShiftedTail := @p368_l06_corrected
abbrev ReadArbitraryBitByPeriodicity := @p368_l14
abbrev EvenBitsRecoverAbscissa := @p368_l17
abbrev OddBitsRecoverOrdinate := @p368_l25
abbrev ContinuousCurveFillsClosedSquare := @p368_l31

end
end Bartle.RealAnalysis.AppendixE

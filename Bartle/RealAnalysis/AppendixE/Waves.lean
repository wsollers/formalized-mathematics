import Bartle.RealAnalysis.AppendixE.Secants
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Analysis.Real.OfDigits

namespace Bartle.RealAnalysis.AppendixE
noncomputable section
open Set Chapter09

-- Fold onto [0,1] by distance to the even lattice, then clip the ramp.
def p367_l21 (t : ℝ) := min 1 (max 0 (6 * p366_l20 (t/2) - 1))

theorem p367_l21_properties : Continuous p367_l21 ∧ Function.Even p367_l21 ∧
    Function.Periodic p367_l21 2 ∧ ∀ t, p367_l21 t ∈ Icc (0 : ℝ) 1 := by
  have R (t : ℝ) : p366_l20 (-t) ≤ p366_l20 t := by
    rw [(p366_l20_inf (-t)).2, (p366_l20_inf t).2]
    have l := round_le (-t) (-round t)
    rw [Int.cast_neg, show -t - -(round t : ℝ) = -(t - round t) by ring, abs_neg] at l
    exact l
  refine ⟨?_, ?_, ?_, ?_⟩
  · have d : Continuous (fun t : ℝ => t/2) := continuous_id.div_const _
    have c : Continuous (fun t : ℝ => p366_l20 (t/2)) := p366_l21.1.comp d
    unfold p367_l21
    exact continuous_const.min (continuous_const.max ((continuous_const.mul c).sub continuous_const))
  · intro t
    have e : p366_l20 (-(t/2)) = p366_l20 (t/2) :=
      le_antisymm (R _) (by simpa only [neg_neg] using R (-(t/2)))
    unfold p367_l21
    rw [neg_div, e]
  · intro t
    unfold p367_l21
    rw [show (t+2)/2 = t/2 + 1 by ring, p367_l04 (t/2)]
  · exact fun t => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem p367_l23 (t : ℝ) :
    (t ∈ Icc (0 : ℝ) (1/3) → p367_l21 t = 0) ∧
    (t ∈ Ioo (1/3 : ℝ) (2/3) → p367_l21 t = 3*t-1) ∧
    (t ∈ Icc (2/3 : ℝ) 1 → p367_l21 t = 1) := by
  have e (l : 0 ≤ t) (u : t ≤ 1) : p367_l21 t = min 1 (max 0 (3*t-1)) := by
    rw [p367_l21, nearInteger 0 (x := t/2) (by push_cast; linarith) (by push_cast; linarith),
      Int.cast_zero, sub_zero, abs_of_nonneg (by positivity), show 6*(t/2)-1 = 3*t-1 by ring]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨l, u⟩
    rw [e l (by linarith), max_eq_left (by linarith), min_eq_right zero_le_one]
  · rintro ⟨l, u⟩
    rw [e (by linarith) (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]
  · rintro ⟨l, u⟩
    rw [e (by linarith) u, max_eq_right (by linarith), min_eq_left (by linarith)]

theorem figure_e_2 (k : ℤ) (t : ℝ) (h : |t| ≤ 1) :
    p367_l21 (t + (k : ℝ)*2) =
      if |t| ≤ 1/3 then 0 else if |t| < 2/3 then 3*|t|-1 else 1 := by
  have E : p367_l21 |t| = p367_l21 t := by
    rcases le_total 0 t with l | l
    · rw [abs_of_nonneg l]
    rw [abs_of_nonpos l, p367_l21_properties.2.1 t]
  rw [p367_l21_properties.2.2.1.int_mul k t, ← E]
  split_ifs with a b
  · exact (p367_l23 _).1 ⟨abs_nonneg _, a⟩
  · exact (p367_l23 _).2.1 ⟨lt_of_not_ge a, b⟩
  · exact (p367_l23 _).2.2 ⟨le_of_not_gt b, h⟩

def wave (r k : ℕ) (t : ℝ) := p367_l21 (3^(2*k+r)*t) / 2^(k+1)
def coordinate (r : ℕ) (t : ℝ) := ∑' k, wave r k t
def p367_l26 (t : ℝ) := (coordinate 0 t, coordinate 1 t)

-- The binary expansion with every bit set gives the exact majorant sum.
abbrev weight := Real.ofDigitsTerm (fun _ => (1 : Fin 2))

theorem waveBound (r k : ℕ) (t : ℝ) : wave r k t ∈ Icc (0 : ℝ) (weight k) := by
  obtain ⟨l, u⟩ := p367_l21_properties.2.2.2 (3^(2*k+r)*t)
  refine ⟨div_nonneg l (by positivity), ?_⟩
  have e : weight k = 1/2^(k+1) := by norm_num [weight, Real.ofDigitsTerm, one_div]
  rw [e]
  exact div_le_div_of_nonneg_right u (by positivity)

theorem p367_l34 (r : ℕ) :
    (∀ t, Summable fun k => wave r k t) ∧
    USum (zeroFamily (wave r)) (coordinate r) univ ∧ Continuous (coordinate r) := by
  refine majorized (F := wave r) (M := weight) Real.summable_ofDigitsTerm ?_ (waveBound r)
  intro k
  have d : Continuous (fun t : ℝ => 3^(2*k+r)*t) := continuous_const.mul continuous_id
  exact (p367_l21_properties.1.comp d).div_const (2^(k+1))

abbrev square := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

theorem p367_l35 : ContinuousOn p367_l26 (Icc 0 1) ∧ MapsTo p367_l26 (Icc 0 1) square := by
  have e : (∑' k, weight k) = 1 := Real.ofDigits_const_last_eq_one 1
  have s : Summable weight := Real.summable_ofDigitsTerm
  have b (r : ℕ) (t : ℝ) : coordinate r t ∈ Icc (0 : ℝ) 1 :=
    ⟨tsum_nonneg fun k => (waveBound r k t).1,
      (((p367_l34 r).1 t).tsum_le_tsum (fun k => (waveBound r k t).2) s).trans_eq e⟩
  exact ⟨((p367_l34 0).2.2.prodMk (p367_l34 1).2.2).continuousOn,
    fun t _ => ⟨b 0 t, b 1 t⟩⟩

abbrev SchoenbergWave := @p367_l21
abbrev ContinuousEvenTwoPeriodicWave := @p367_l21_properties
abbrev WaveThirds := @p367_l23
abbrev ReflectedPlateausAndRamps := @figure_e_2
abbrev SchoenbergCoordinates := @p367_l26
abbrev UniformCoordinateSeries := @p367_l34
abbrev ContinuousCurveIntoSquare := @p367_l35

end
end Bartle.RealAnalysis.AppendixE

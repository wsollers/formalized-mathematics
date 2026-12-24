import Tao.Analysis2.Chapter08.SignedProperties
import Tao.Analysis2.Chapter08.MovingBump

/-! Exercise 8.3.4. At each point the signed series telescopes
to the first bump, whereas each individual integral is zero. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω E : Set (Coordinates n)}

theorem realIndicatorIntegral (hΩ : Lebesgue Ω) (he : Lebesgue E) (hs : E ⊆ Ω)
    (ht : outer E < ∞) :
    RealIntegrable Ω (characteristic E) ∧ realIntegral Ω (characteristic E) = (outer E).toReal := by
  have hf := example_8_1_2 hΩ he
  have h : nonnegativeIntegral Ω (clamp (characteristic E)) = outer E :=
    (p185_l45 hf (fun x _ => indicatorNonneg E x)).trans (integralCharacteristic he hs)
  refine ⟨realCriterion.mpr ⟨hf.1,?_⟩,?_⟩
  · simp_rw [abs_of_nonneg (indicatorNonneg E _)]
    exact h.trans_lt ht
  · rw [realIntegralOfNonnegative hΩ (fun x _ => indicatorNonneg E x),h]

def bumpValue (k : ℕ) := characteristic (bumpInterval k)
def signedBump (k : ℕ) := bumpValue k - bumpValue (k+1)

theorem realBumpFacts (k : ℕ) :
    RealIntegrable univ (bumpValue k) ∧ realIntegral univ (bumpValue k) = 1 := by
  obtain ⟨hi,h⟩ := realIndicatorIntegral p171_l33.2 (bumpMeasurable k) (subset_univ _)
    ((bumpMeasure k).trans_lt ENNReal.one_lt_top)
  exact ⟨hi,by rw [bumpValue,h,bumpMeasure,ENNReal.toReal_one]⟩

theorem p196_l48 (k : ℕ) :
    RealIntegrable univ (signedBump k) ∧ realIntegral univ (signedBump k) = 0 := by
  obtain ⟨hi,h⟩ := realIntegralSub (realBumpFacts k).1 (realBumpFacts (k+1)).1
  rw [(realBumpFacts k).2,(realBumpFacts (k+1)).2,sub_self] at h
  exact ⟨hi,h⟩

abbrev SignedBumpIntegralZero := p196_l48

theorem p196_l51 (x : Coordinates 1) :
    HasSum (fun k => signedBump k x) (bumpValue 0 x) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (x 0)
  have hs : Summable (fun k => bumpValue k x) := by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk => ?_
    have h : x ∉ bumpInterval k := by
      intro hx
      have h₁ : (k:ℝ)+1 ≤ x 0 := hx.1
      have h₂ : (N:ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_gt (mt Finset.mem_range.mpr hk)
      linarith
    exact indicator_of_notMem h (fun _ => (1:ℝ))
  have ht : Summable (fun k => bumpValue (k+1) x) := (summable_nat_add_iff 1).mpr hs
  have he : (∑' k, bumpValue k x) - (∑' k, bumpValue (k+1) x) = bumpValue 0 x :=
    sub_eq_iff_eq_add.mpr hs.tsum_eq_zero_add
  exact he ▸ hs.hasSum.sub ht.hasSum

abbrev SignedBumpsTelescope := p196_l51

theorem exercise_8_3_4 :
    realIntegral univ (fun x => ∑' k, signedBump k x) ≠
      ∑' k, realIntegral univ (signedBump k) ∧
    ∃ k x, signedBump k x < 0 := by
  constructor
  · have he : (fun x => ∑' k, signedBump k x) = bumpValue 0 :=
      funext fun x => (p196_l51 x).tsum_eq
    have h (k) := (p196_l48 k).2
    rw [he,(realBumpFacts 0).2]
    simp only [h,tsum_zero,ne_eq,one_ne_zero,not_false_eq_true]
  · refine ⟨0,fun _ => 2,?_⟩
    norm_num [signedBump,bumpValue,characteristic,bumpInterval,onLine,indicator]

abbrev TermwiseSignedIntegrationFails := exercise_8_3_4

end

end Tao.Analysis2.Chapter08

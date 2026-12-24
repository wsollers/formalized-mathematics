import Tao.Analysis2.Chapter08.BorelCantelli
import Tao.Analysis1.Chapter11.PowerTest
import Tao.Analysis1.Chapter08.Families

/-! Exercise 8.2.6. At denominator q take q+1 closed intervals,
including both endpoints. The required power series follow
from Corollary 11.6.5 in Analysis I. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

def approximationRadius (p c : ℝ) (k : ℕ) := c / ((k:ℝ)+1)^p

def approximationWindow (p c : ℝ) (k : ℕ) (a : Fin (k+2)) :=
  onLine (Icc ((a.val:ℝ) / ((k:ℝ)+1) - approximationRadius p c k)
    ((a.val:ℝ) / ((k:ℝ)+1) + approximationRadius p c k))

def approximationEvent (p c : ℝ) (k : ℕ) :=
  ⋃ a, approximationWindow p c k a

theorem p191_l37 {p : ℝ} (hp : 2 < p) (c : ℝ) :
    Summable (fun k : ℕ => c * ((k:ℝ)+1+1) / ((k:ℝ)+1)^p) := by
  have h (r : ℝ) (hr : 1 < r) : Summable (fun k : ℕ => 1 / ((k:ℝ)+1)^r) :=
    (Analysis1.Chapter08.definition_8_2_1_bridge _).mp
      ((Analysis1.Chapter11.corollary_11_6_5 r).1 hr)
  refine ((h (p-1) (by linarith)).add (h p (by linarith))).mul_left c |>.congr ?_
  intro k
  have hk : (0:ℝ) < k+1 := by positivity
  simp only [Real.rpow_sub hk,Real.rpow_one]
  field_simp

abbrev ApproximationLengthSeries := @p191_l37

theorem approximationMeasurable (p c : ℝ) (k : ℕ) :
    Lebesgue (approximationEvent p c k) :=
  (lemma_7_4_4_d (approximationWindow p c k) fun _ =>
    lemma_7_4_11 _ (.inr (isClosed_Icc.preimage (continuous_apply 0)))).1

theorem approximationCost (p : ℝ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    outer (approximationEvent p c k) ≤
      ENNReal.ofReal (2*c * ((k:ℝ)+1+1) / ((k:ℝ)+1)^p) := by
  have h (a : Fin (k+2)) : outer (approximationWindow p c k a) =
      ENNReal.ofReal (2*approximationRadius p c k) := by
    let b := (a.val:ℝ) / ((k:ℝ)+1)
    have hr : 0 < approximationRadius p c k := by unfold approximationRadius; positivity
    have he := closedIntervalCost (a := b - approximationRadius p c k)
      (b := b + approximationRadius p c k) (by linarith)
    rw [show b + approximationRadius p c k - (b - approximationRadius p c k) =
      2*approximationRadius p c k by ring] at he
    exact he
  refine (lemma_7_2_5_viii (approximationWindow p c k)).trans_eq ?_
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  unfold approximationRadius
  push_cast
  ring

theorem approximationRare {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    outer {x | {k | x ∈ approximationEvent p c k}.Infinite} = 0 :=
  (lemma_8_2_15 (approximationMeasurable p c)
    ((ENNReal.tsum_le_tsum (approximationCost p hc)).trans_lt
      (p191_l37 hp (2*c)).tsum_ofReal_lt_top)).1

end

end Tao.Analysis2.Chapter08

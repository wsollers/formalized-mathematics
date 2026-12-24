import Tao.Analysis2.Chapter08.ApproximationEvents
import Tao.Analysis2.Chapter08.FatouHypothesis

/-! Exercise 8.2.6, PDF 191. For x in the unit interval, clamp
an out-of-range numerator to the nearer endpoint. Only finitely
many numerators can work for each fixed denominator. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

def goodPairs (p c x : ℝ) := {u : ℤ × ℕ |
  |x - u.1 / ((u.2:ℝ)+1)| ≤ approximationRadius p c u.2}

theorem p191_l36 {p c : ℝ} {x : Coordinates 1} (hx : x ∈ unitLine)
    {a : ℤ} {k : ℕ} (h : (a,k) ∈ goodPairs p c (x 0)) :
    x ∈ approximationEvent p c k := by
  have hx₀ : (0:ℝ) ≤ x 0 := hx.1
  have hx₁ : x 0 ≤ (1:ℝ) := hx.2
  have hd : (0:ℝ) < k+1 := by positivity
  change |x 0 - a / ((k:ℝ)+1)| ≤ approximationRadius p c k at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  apply mem_iUnion.mpr
  by_cases ha : a < 0
  · refine ⟨⟨0,by omega⟩,?_⟩
    have ht : (a:ℝ) / ((k:ℝ)+1) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast ha) hd
    change (0:ℕ) / ((k:ℝ)+1) - approximationRadius p c k ≤ x 0 ∧ x 0 ≤ (0:ℕ) / ((k:ℝ)+1) + approximationRadius p c k
    push_cast
    rw [zero_div]
    constructor <;> linarith
  by_cases hb : (k:ℤ)+1 < a
  · refine ⟨⟨k+1,by omega⟩,?_⟩
    have ht : 1 < (a:ℝ) / ((k:ℝ)+1) := (one_lt_div hd).mpr (by exact_mod_cast hb)
    change ((k+1:ℕ):ℝ) / ((k:ℝ)+1) - approximationRadius p c k ≤ x 0 ∧ x 0 ≤ ((k+1:ℕ):ℝ) / ((k:ℝ)+1) + approximationRadius p c k
    push_cast
    rw [div_self hd.ne']
    constructor <;> linarith
  refine ⟨⟨a.toNat,by omega⟩,?_⟩
  have he : (a.toNat:ℝ) = a := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  change (a.toNat:ℝ) / ((k:ℝ)+1) - approximationRadius p c k ≤ x 0 ∧ x 0 ≤ (a.toNat:ℝ) / ((k:ℝ)+1) + approximationRadius p c k
  rw [he]
  constructor <;> linarith

abbrev ClampNumerators := @p191_l36

theorem finiteNumerators (p c x : ℝ) (k : ℕ) :
    {a : ℤ | (a,k) ∈ goodPairs p c x}.Finite := by
  let d := (k:ℝ)+1
  let r := approximationRadius p c k
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨L,hL⟩ := exists_int_lt ((x-r)*d)
  obtain ⟨U,hU⟩ := exists_int_gt ((x+r)*d)
  refine (finite_Icc L U).subset ?_
  intro a ha
  change |x - a / d| ≤ r at ha
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  have hl' : (x-r)*d ≤ (a:ℝ) := (le_div_iff₀ hd).mp (by linarith)
  have hu' : (a:ℝ) ≤ (x+r)*d := (div_le_iff₀ hd).mp (by linarith)
  exact ⟨by exact_mod_cast hL.le.trans hl',by exact_mod_cast hu'.trans hU.le⟩

theorem finitePairs {p c : ℝ} {x : Coordinates 1} (hx : x ∈ unitLine)
    (h : {k | x ∈ approximationEvent p c k}.Finite) :
    (goodPairs p c (x 0)).Finite := by
  let S (k : ℕ) := (fun a : ℤ => (a,k)) '' {a | (a,k) ∈ goodPairs p c (x 0)}
  have hs (k) : (S k).Finite := (finiteNumerators p c (x 0) k).image _
  refine (h.biUnion fun k _ => hs k).subset ?_
  rintro ⟨a,k⟩ ha
  exact mem_biUnion (p191_l36 hx ha) ⟨a,ha,rfl⟩

theorem exercise_8_2_6 {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    outer {x ∈ unitLine | {u : ℕ × ℕ | 0 < u.1 ∧ 0 < u.2 ∧
      |x 0 - (u.1:ℝ) / u.2| ≤ c / (u.2:ℝ)^p}.Infinite} = 0 := by
  refine le_antisymm ((lemma_7_2_5_vii ?_).trans_eq (approximationRare hp hc)) bot_le
  rintro x ⟨hx,hi⟩ h
  apply hi
  refine ((finitePairs hx h).image (fun u => (u.1.toNat,u.2+1))).subset ?_
  rintro ⟨a,q⟩ ⟨_,hq,ha⟩
  cases q with
  | zero => exact (lt_irrefl _ hq).elim
  | succ k =>
    refine ⟨(a,k),?_,by simp⟩
    simp only [goodPairs,mem_setOf_eq,approximationRadius,Int.cast_natCast]
    simpa using ha

abbrev NullExceptionalApproximations := @exercise_8_2_6

end

end Tao.Analysis2.Chapter08

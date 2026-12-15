import Bartle.RealAnalysis.Chapter08.CircularBounds

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Set Filter Real
variable {x : ℝ} {n : ℕ}

theorem hint_8_4_1 (h : 2*|x| < n) :
    |cos x-Cn n x| ≤ mon (2*n) |x| * (16/15) ∧
    |sin x-Sn n x| ≤ mon (2*n) |x| * (16/15) * |x| := by
  rcases eq_or_ne x 0 with rfl|e
  · have p : 0 < n := by exact_mod_cast (show (0:ℝ) < n by simpa using h)
    rw [Cn,Sn,(sectionZero (-1) n p).1,(sectionZero (-1) n p).2,cos_zero,sin_zero,
      sub_self,sub_self,abs_zero]
    unfold mon; constructor <;> positivity
  have t := (p259_l54 one_pos).2.2.1 x (mem_univ _)
  have u := (p260_l07 one_pos).2.1 x (mem_univ _)
  exact ⟨le_of_tendsto (t.sub_const (Cn n x)).abs ((eventually_gt_atTop n).mono
    fun m p => (evenDiff (s := -1) (by norm_num) (abs_pos.mpr e) le_rfl h p).le),
    le_of_tendsto (u.sub_const (Sn n x)).abs ((eventually_ge_atTop n).mono
      fun m p => p260_l03 (s := -1) (by norm_num) (abs_pos.mpr e) le_rfl h p)⟩
abbrev CircularRemaindersAtArgument := @hint_8_4_1

theorem p385_l13_corrected : |cos 0.2-0.980067| < 0.0000005 ∧
    |cos 1-0.540302| < 0.0000005 ∧ |sin 0.2-0.198669| < 0.0000005 ∧
    |sin 1-0.841471| < 0.0000005 := by
  obtain ⟨c,d⟩ := hint_8_4_1 (x := 0.2) (n := 5) (by norm_num)
  obtain ⟨a,b⟩ := hint_8_4_1 (x := 1) (n := 6) (by norm_num)
  rw [abs_le] at a b c d
  norm_num [Cn,Sn,EvenSection,OddSection,p259_l30,p259_l39,mon,Finset.sum_range_succ,
    Nat.factorial] at a b c d
  simp only [abs_lt]; exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
abbrev CorrectedSixPlaceCircularValues := @p385_l13_corrected

theorem p385_l13_counterexample : 0.008 < |cos 1-0.549302| := by
  have t := (abs_lt.mp p385_l13_corrected.2.1).2
  linarith [neg_le_abs (cos 1-0.549302)]
abbrev PrintedCosineFailsRounding := @p385_l13_counterexample

theorem exercise_8_4_1 : |cos 0.2-0.9801| < 0.00005 ∧ |sin 0.2-0.1987| < 0.00005 ∧
    |cos 1-0.5403| < 0.00005 ∧ |sin 1-0.8415| < 0.00005 := by
  obtain ⟨a,b,c,d⟩ := p385_l13_corrected
  rw [abs_lt] at a b c d
  simp only [abs_lt]; exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
abbrev FourPlaceCircularValues := @exercise_8_4_1

theorem exercise_8_4_2 (x : ℝ) : |sin x| ≤ 1 ∧ |cos x| ≤ 1 :=
  ⟨abs_sin_le_one _,abs_cos_le_one _⟩
abbrev CircularUnitBounds := @exercise_8_4_2

theorem exercise_8_4_3 (x : ℝ) : (x < 0 → ¬ (-x ≤ sin x ∧ sin x ≤ x)) ∧
    |sin x| ≤ |x| ∧ |sin x-x| ≤ |x|^3/6 := by
  refine ⟨fun h q => by linarith [q.1,q.2],abs_sin_le_abs,?_⟩
  rcases le_total 0 x with p|p
  · obtain ⟨a,b⟩ := theorem_8_4_8_ix p
    rw [abs_of_nonneg p,abs_le]; constructor <;> linarith
  obtain ⟨a,b⟩ := theorem_8_4_8_ix (neg_nonneg.mpr p)
  rw [sin_neg] at a b
  rw [abs_of_nonpos p,abs_le]; constructor <;> linarith
abbrev GlobalSineErrors := @exercise_8_4_3

abbrev sextic (x : ℝ) := 1-x^2/2+x^4/24-x^6/720

theorem exercise_8_4_4 (x : ℝ) : sextic x ≤ cos x ∧ cos x ≤ 1-x^2/2+x^4/24 := by
  have l := lowerEven 1 |x| (abs_nonneg _)
  have u := (theorem_8_4_8_x (abs_nonneg x)).2
  norm_num [Cn,EvenSection,p259_l30,Finset.sum_range_succ,mon,Nat.factorial] at l
  unfold sextic
  rcases le_total 0 x with p|p
  · rw [abs_of_nonneg p] at l u; exact ⟨by linarith,u⟩
  rw [abs_of_nonpos p] at l u
  simp only [cos_neg] at l u
  constructor <;> linarith
abbrev CosineSexticSandwich := @exercise_8_4_4

theorem hint_8_4_4 : (∃ t ∈ Icc (1.56:ℝ) 1.57, sextic t = 0) ∧
    1.56 ≤ π/2 ∧ 3.12 ≤ π := by
  have a : 0 < sextic 1.56 := by norm_num [sextic]
  have b : sextic 1.57 < 0 := by norm_num [sextic]
  have z := intermediate_value_Icc' (by norm_num : (1.56:ℝ) ≤ 1.57)
    (by unfold sextic; fun_prop : ContinuousOn sextic (Icc 1.56 1.57)) (show (0:ℝ) ∈ _
      from ⟨b.le,a.le⟩)
  have t : 1.56 ≤ π/2 := le_of_not_gt fun l =>
    (a.trans_le (exercise_8_4_4 1.56).1).not_ge
      (cos_nonpos_of_pi_div_two_le_of_le l.le (by linarith [pi_gt_three]))
  exact ⟨z,t,by linarith⟩
abbrev SexticRootLowerBoundForPi := @hint_8_4_4

theorem hint_8_4_5 : (∀ x : ℝ, Cn 4 x ≤ cos x ∧ cos x ≤ Cn 3 x) ∧
    (∀ x : ℝ, 0 < x → Sn 4 x ≤ sin x ∧ sin x ≤ Sn 5 x) ∧
    0 < Sn 4 3.05 ∧ Sn 5 3.15 < 0 := by
  refine ⟨fun t => ?_,fun t h =>
    ⟨(lowerStep (by decide) (lowerEven 1)).1 t h.le,(upperStep (by decide) (upperOdd 2)).1 t h.le⟩,
    ?_,?_⟩
  · obtain ⟨l,u⟩ := exercise_8_4_4 t
    unfold sextic at l
    norm_num [Cn,EvenSection,p259_l30,Finset.sum_range_succ,mon,Nat.factorial]
    constructor <;> linarith
  all_goals norm_num [Sn,OddSection,p259_l39,Finset.sum_range_succ,mon,Nat.factorial]
abbrev SineSectionsBracketFirstRoot := @hint_8_4_5

lemma rootBracket {a b : ℝ} (p : 0 < a) (q : a < 6) (t : 0 < b)
    (l : 0 < sin a) (u : sin b < 0) : a < π ∧ π < b := by
  constructor
  · by_contra! h
    have v := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h)
      (show a-π ≤ π by linarith [pi_gt_three])
    rw [show a = (a-π)+π by ring,sin_add_pi] at l
    linarith
  exact lt_of_not_ge fun h => u.not_ge (sin_nonneg_of_nonneg_of_le_pi t.le h)

-- The i-th grid point after k bisections of the initial tenth-wide interval.
def bisectGrid (k i : ℕ) : ℝ := 3.05+(i:ℝ)/(10*2^k)

theorem exercise_8_4_5 : π ∈ Ioo (3.05:ℝ) 3.15 ∧
    (∀ k i, bisectGrid (k+1) (2*i+1) = (bisectGrid k i + bisectGrid k (i+1))/2) ∧
    π ∈ Ioo (bisectGrid 12 3751) (bisectGrid 12 3752) ∧ |π-3.1416| < 0.00005 := by
  obtain ⟨_,h,l,u⟩ := hint_8_4_5
  have a : 0 < Sn 8 (bisectGrid 12 3751) := by
    norm_num [bisectGrid,Sn,OddSection,p259_l39,Finset.sum_range_succ,mon,Nat.factorial]
  have b : Sn 9 (bisectGrid 12 3752) < 0 := by
    norm_num [bisectGrid,Sn,OddSection,p259_l39,Finset.sum_range_succ,mon,Nat.factorial]
  have r := rootBracket (a := bisectGrid 12 3751) (b := bisectGrid 12 3752)
    (by norm_num [bisectGrid]) (by norm_num [bisectGrid]) (by norm_num [bisectGrid])
    (a.trans_le ((lowerStep (by decide) (lowerEven 3)).1 _ (by norm_num [bisectGrid])))
    (((upperStep (by decide) (upperOdd 4)).1 _ (by norm_num [bisectGrid])).trans_lt b)
  refine ⟨rootBracket (by norm_num) (by norm_num) (by norm_num)
    (l.trans_le (h _ (by norm_num)).1) ((h _ (by norm_num)).2.trans_lt u),?_,r,?_⟩
  · intro k i; unfold bisectGrid; push_cast; rw [pow_succ]; field_simp; ring
  norm_num [bisectGrid] at r
  rw [abs_lt]; constructor <;> linarith
abbrev DyadicSineZeroApproximation := @exercise_8_4_5

def sineCell : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let i := 2*sineCell k
    if 0 < sin (bisectGrid (k+1) (i+1)) then i+1 else i

theorem p263_l52 : (∀ k, π ∈ Icc (bisectGrid k (sineCell k)) (bisectGrid k (sineCell k+1))) ∧
    sineCell 12 = 3751 := by
  obtain ⟨init,mid,final,_⟩ := exercise_8_4_5
  have B (k : ℕ) : 3.05 ≤ bisectGrid k (sineCell k) ∧
      bisectGrid k (sineCell k) ≤ π ∧ π ≤ bisectGrid k (sineCell k+1) ∧
      bisectGrid k (sineCell k+1) ≤ 3.15 := by
    induction k with
    | zero =>
      norm_num [bisectGrid,sineCell]
      constructor <;> linarith [init.1,init.2]
    | succ k ih =>
      have e (i : ℕ) : bisectGrid (k+1) (2*i) = bisectGrid k i := by
        unfold bisectGrid; push_cast; rw [pow_succ]; field_simp
      let y := bisectGrid (k+1) (2*sineCell k+1)
      have m : y = (bisectGrid k (sineCell k)+bisectGrid k (sineCell k+1))/2 := mid _ _
      obtain ⟨a,b,c,d⟩ := ih
      rw [sineCell]
      split
      · next s =>
        have t : y < π := by
          by_contra! u
          have v := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr u)
            (show y-π ≤ π by linarith [pi_gt_three])
          have w : 0 < sin y := s
          rw [show y = y-π+π by ring,sin_add_pi] at w
          linarith
        rw [show 2*sineCell k+1+1 = 2*(sineCell k+1) by omega,e]
        exact ⟨show 3.05 ≤ y by linarith,t.le,c,d⟩
      · next s =>
        have t : π ≤ y := le_of_not_gt fun h => s (sin_pos_of_pos_of_lt_pi (by linarith) h)
        rw [e]
        exact ⟨a,b,t,show y ≤ 3.15 by linarith⟩
  refine ⟨fun k => ⟨(B k).2.1,(B k).2.2.1⟩,?_⟩
  have a := (B 12).2.1.trans_lt final.2
  have b := final.1.trans_le (B 12).2.2.1
  unfold bisectGrid at a b
  push_cast at a b
  have l : 3750 < sineCell 12 := by
    exact_mod_cast (show (3750:ℝ) < sineCell 12 by linarith)
  have u : sineCell 12 < 3752 := by
    exact_mod_cast (show (sineCell 12:ℝ) < 3752 by linarith)
  omega
abbrev SineBisectionSelectsCell := @p263_l52

end
end Bartle.RealAnalysis.Chapter08

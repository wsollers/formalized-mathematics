import Tao.Analysis1.Chapter07.SeriesLaws
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Ring.Int.Parity

noncomputable section
namespace Tao.Analysis1.Chapter07
open Chapter06 Filter
variable {a : Stream} {m : ℤ}

def signed (m : ℤ) (a : Stream) (i : ℕ) := (-1:ℝ)^(m+i) * a i

-- 184:41-45 Multiplication by either sign preserves the distance from zero.
theorem p184_l41 (m : ℤ) (a : Stream) (i : ℕ) : |signed m a i| = |a i| := by
  simp [signed,abs_mul,abs_zpow]
abbrev AlternatingMagnitudes := p184_l41

-- 184:46-53 Appending two terms changes an inclusive sum by a signed difference.
theorem p184_l46 (m : ℤ) (a : Stream) (i : ℕ) :
    Prefix (signed m a) (i+1+2) = Prefix (signed m a) (i+1) -
      (-1:ℝ)^(m+i)*(a (i+1)-a (i+2)) := by
  have s (j : ℕ) : (-1:ℝ)^(m+((j+1:ℕ):ℤ)) = -((-1:ℝ)^(m+j)) := by
    rw [Nat.cast_add,Nat.cast_one,← add_assoc,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),zpow_one]
    ring
  rw [prefix_succ _ (i+1+1),prefix_succ _ (i+1),signed,signed,s (i+1),s i]
  rw [show i+1+1=i+2 by omega]
  ring
abbrev AlternatingTwoStep := p184_l46

-- 184:52-53 Even labels give a nonincreasing pair step and odd labels a nondecreasing one.
theorem p184_l52 (m : ℤ) (d : Antitone a) (i : ℕ) :
    let S := Prefix (signed m a)
    (Even (m+i) → S (i+1+2) ≤ S (i+1)) ∧ (Odd (m+i) → S (i+1) ≤ S (i+1+2)) := by
  dsimp only
  rw [AlternatingTwoStep]
  have h := d (show i+1 ≤ i+2 by omega)
  constructor
  · intro he; rw [he.neg_one_zpow]; linarith
  · intro ho; rw [ho.neg_one_zpow]; linarith
abbrev AlternatingPairDirections := @p184_l52

-- 184:54-185:7 From an even label, the next odd totals rise and even totals fall, in nested pairs.
theorem p184_l54 (p : ∀ i, 0 ≤ a i) (d : Antitone a) (i : ℕ) (hi : Even (m+i)) (k : ℕ) :
    let S := Prefix (signed m a)
    S (i+1) - a (i+1) ≤ S (i+2*k+1+1) ∧
    S (i+2*k+1+1) ≤ S (i+2*k+1) ∧ S (i+2*k+1) ≤ S (i+1) := by
  let S := Prefix (signed m a)
  have ev (j : ℕ) : Even (m+((i+2*j:ℕ):ℤ)) := by
    obtain ⟨r,hr⟩ := hi
    exact ⟨r+j,by omega⟩
  have od (j : ℕ) : Odd (m+((i+2*j+1:ℕ):ℤ)) := by
    obtain ⟨r,hr⟩ := ev j
    exact ⟨r,by omega⟩
  have step (j : ℕ) : S (i+2*j+1+1) = S (i+2*j+1)-a (i+2*j+1) := by
    unfold S
    rw [prefix_succ _ (i+2*j+1),signed,(od j).neg_one_zpow]
    ring
  have both (j : ℕ) : S (i+1)-a (i+1) ≤ S (i+2*j+1+1) ∧ S (i+2*j+1) ≤ S (i+1) := by
    induction j with
    | zero => exact ⟨(step 0).ge,le_rfl⟩
    | succ j ih =>
      rw [show i+2*(j+1)+1+1=i+2*j+1+1+2 by omega,show i+2*(j+1)+1=i+2*j+1+2 by omega]
      exact ⟨ih.1.trans ((p184_l52 m d _).2 (od j)),((p184_l52 m d _).1 (ev j)).trans ih.2⟩
  exact ⟨(both k).1,(step k).le.trans (sub_le_self _ (p _)),(both k).2⟩
abbrev NestedAlternatingPairs := @p184_l54

-- 185:7-9 The same bracket covers every later total, not just one parity.
theorem p185_l07 (p : ∀ i, 0 ≤ a i) (d : Antitone a) (i : ℕ) (hi : Even (m+i))
    (n : ℕ) (hn : i+1 ≤ n) :
    let S := Prefix (signed m a)
    S (i+1)-a (i+1) ≤ S n ∧ S n ≤ S (i+1) := by
  let k := (n-i-1)/2
  obtain ⟨l,h,u⟩ := p184_l54 p d i hi k
  rcases (show n = i+2*k+1 ∨ n = i+2*k+1+1 by dsimp [k]; omega) with e|e
  · rw [e]; exact ⟨l.trans h,u⟩
  · rw [e]; exact ⟨l,h.trans u⟩
abbrev AlternatingTailBracket := @p185_l07

-- 185:9-9 A zero sequence meets the hypotheses but zero is not a positive steadiness tolerance.
theorem p185_l09_counterexample :
    let z : Stream := fun _ => 0
    (∀ i, 0 ≤ z i) ∧ Antitone z ∧ Approaches z 0 ∧ Even (0:ℤ) ∧
    ¬RealTailSteady (z 1) (Prefix (signed 0 z)) :=
  ⟨fun _ => le_rfl,fun _ _ _ => le_rfl,tendsto_const_nhds,even_zero,fun h => lt_irrefl _ h.1⟩
abbrev ZeroToleranceObstruction := p185_l09_counterexample

-- 185:9-11 For every positive budget dominating the next term, the bracket gives steadiness.
theorem p185_l09_corrected (p : ∀ i, 0 ≤ a i) (d : Antitone a) (i : ℕ) (hi : Even (m+i))
    (ε : ℝ) (he : 0 < ε) (b : a (i+1) ≤ ε) : RealTailSteady ε (Prefix (signed m a)) := by
  refine ⟨he,i+1,fun j hj k hk => ?_⟩
  obtain ⟨u,v⟩ := p185_l07 p d i hi j hj
  obtain ⟨w,z⟩ := p185_l07 p d i hi k hk
  exact abs_le.mpr ⟨by linarith,by linarith⟩
abbrev PositiveAlternatingBudget := @p185_l09_corrected

-- 184:35-40 The alternating series at any integer start converges exactly for vanishing nonnegative decreasing magnitudes.
theorem proposition_7_2_12 (m : ℤ) (p : ∀ i, 0 ≤ a i) (d : ∀ i, a (i+1) ≤ a i) :
    SeriesConverges (signed m a) ↔ Approaches a 0 := by
  constructor
  · intro h
    have t := (exercise_7_2_3 h).abs
    simpa [p184_l41,fun i => abs_of_nonneg (p i)] using t
  · intro h
    apply (PrefixCauchyCriterion _).mpr
    apply (WeakPairCriterion _).mpr
    intro ε he
    obtain ⟨N,H⟩ := (WeakLimitCriterion a 0).mp h ε he
    obtain ⟨i,hi,ev⟩ : ∃ i : ℕ, N ≤ i ∧ Even (m+i) := by
      by_cases e : Even (m+(N:ℤ))
      · exact ⟨N,le_rfl,e⟩
      · refine ⟨N+1,by omega,?_⟩
        rw [Int.even_iff] at e ⊢
        omega
    exact p185_l09_corrected p (antitone_nat_of_succ_le d) i ev ε he
      ((le_abs_self _).trans (by simpa using H (i+1) (by omega)))
abbrev AlternatingSeriesTest := @proposition_7_2_12

-- 183:38-44 Unit fractions tend to zero but their ordered partial sums are unbounded.
theorem p183_l38 : Approaches unitFrac 0 ∧ SeriesDiverges unitFrac :=
  ⟨UnitFractionLimit,fun ⟨x,h⟩ => not_tendsto_nhds_of_tendsto_atTop
    Real.tendsto_sum_range_one_div_nat_succ_atTop x h⟩
abbrev VanishingTermsInsufficient := p183_l38

-- 185:14-16 The one-based unit fractions meet all three hypotheses of the alternating test.
theorem example_7_2_13_terms :
    (∀ i, 0 ≤ unitFrac i) ∧ Antitone unitFrac ∧ Approaches unitFrac 0 := by
  refine ⟨fun i => by unfold unitFrac; positivity,?_,UnitFractionLimit⟩
  intro i j hij
  unfold unitFrac
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)
abbrev UnitFractionTestData := example_7_2_13_terms

-- 185:16-22 Alternating unit fractions from label one converge but not absolutely.
theorem example_7_2_13 : OnlyConditional (signed 1 unitFrac) := by
  obtain ⟨p,d,h⟩ := example_7_2_13_terms
  refine ⟨(proposition_7_2_12 1 p (fun i => d (Nat.le_succ i))).mpr h,?_⟩
  unfold Absolute definition_7_2_8
  simp_rw [p184_l41,fun i => abs_of_nonneg (p i)]
  exact p183_l38.2
abbrev AlternatingHarmonicConditional := example_7_2_13

-- 184:20-22 Absolute convergence is strictly stronger than ordered convergence.
theorem remark_7_2_10 : ∃ a, Conditional a ∧ ¬Absolute a := ⟨_,example_7_2_13⟩
abbrev StrictAbsoluteInclusion := remark_7_2_10

end Tao.Analysis1.Chapter07

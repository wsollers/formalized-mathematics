import Tao.Analysis1.Chapter06.Completeness

noncomputable section
namespace Tao.Analysis1.Chapter06
open Chapter05 Filter
open scoped Topology

-- 165:8-12 A constant stream converges to its constant value.
theorem p165_l08 (c : ℝ) : Approaches (fun _ => c) c := tendsto_const_nhds
abbrev ConstantLimit := p165_l08

theorem countPos (i : ℕ) : 0 < count i := by unfold count; positivity
def invRoots (k : ℕ) (hk : 0 < k) (i : ℕ) := 1 / RootOf (count i) (countPos i).le k hk

-- 165:16-21 The reciprocal roots are positive and nonincreasing.
theorem p165_l16 (k : ℕ) (hk : 0 < k) :
    (∀ i, 0 < invRoots k hk i) ∧ Antitone (invRoots k hk) := by
  refine ⟨fun i => one_div_pos.mpr (PositiveRoot _ (countPos i) k hk),?_⟩
  intro i j h
  apply one_div_le_one_div_of_le (PositiveRoot _ (countPos i) k hk)
  have b : count i ≤ count j := by unfold count; gcongr
  exact le_of_not_gt fun t => b.not_gt
    ((RootOrder (count i) (count j) (countPos i).le (countPos j).le k hk).mpr t)
abbrev ReciprocalRootOrder := p165_l16

-- 165:22-25 Induct on a fixed natural exponent using multiplication of limits.
theorem p165_l22 (a : Stream) (x : ℝ) (h : Approaches a x) (k : ℕ) :
    Approaches (fun n => (a n)^k) (x^k) := by
  induction k with
  | zero => simpa using ConstantLimit 1
  | succ k ih => simpa only [pow_succ] using theorem_6_1_19_b ih h
abbrev FixedPowerLimit := p165_l22

-- 165:15-28 The kth power of a putative reciprocal-root limit is zero, hence so is the limit.
theorem corollary_6_5_1 (k : ℕ) (hk : 0 < k) : Approaches (invRoots k hk) 0 := by
  obtain ⟨p,d⟩ := ReciprocalRootOrder k hk
  obtain ⟨L,t,_,_⟩ := DecreasingLimit _ 0 (fun i => (p i).le) (fun i => d (Nat.le_succ i))
  have h := FixedPowerLimit _ _ t k
  simp only [invRoots,div_pow,one_pow,RootPowerIdentity] at h
  have e : L^k = 0 := tendsto_nhds_unique h UnitFractionLimit
  have z : L = 0 := Classical.byContradiction fun b => pow_ne_zero k b e
  exact z ▸ t
abbrev ReciprocalRootLimit := corollary_6_5_1

def countPower (q : ℚ) (n : ℕ) := RationalPower (count n) (countPos n) q

-- 166:7-8 Write a positive rational exponent as a positive natural numerator over its denominator.
theorem exercise_6_5_1_hint (q : ℚ) (h : 0 < q) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, 1 / countPower q i = (invRoots q.den q.den_pos i)^m := by
  have hn : (0:ℚ) < (q.num:ℚ) := by
    have e : (0:ℚ) < q.num / (q.den:ℚ) := by rwa [Rat.num_div_den]
    exact (div_pos_iff_of_pos_right (by exact_mod_cast q.den_pos)).mp e
  have p : 0 < q.num := by exact_mod_cast hn
  refine ⟨q.num.toNat,by omega,fun i => ?_⟩
  unfold countPower invRoots
  rw [EvaluateFraction _ _ q (q.num.toNat:ℤ) q.den q.den_pos (by
    rw [Int.toNat_of_nonneg p.le,Rat.num_div_den])]
  unfold FractionPower definition_5_6_7_fraction
  rw [zpow_natCast,div_pow,one_pow]
abbrev ReciprocalRationalFactor := exercise_6_5_1_hint

-- 166:7-8 Raise the unit-root limit to the positive numerator.
theorem exercise_6_5_1 (q : ℚ) (h : 0 < q) :
    Approaches (fun i => 1 / countPower q i) 0 := by
  obtain ⟨m,p,H⟩ := ReciprocalRationalFactor q h
  simp only [H]
  simpa [zero_pow p.ne'] using FixedPowerLimit _ _ (ReciprocalRootLimit q.den q.den_pos) m
abbrev ReciprocalRationalLimit := exercise_6_5_1

-- 166:9-10 A stream bounded below by one cannot have a finite limit if its reciprocals vanish.
theorem exercise_6_5_1_inverse_hint (a : Stream) (b : ∀ i, 1 ≤ a i)
    (z : Approaches (fun i => 1/a i) 0) : Diverges a := by
  rintro ⟨L,t⟩
  have u : 1 ≤ L := ge_of_tendsto t (Eventually.of_forall b)
  have p : L ≠ 0 := by linarith
  have k := theorem_6_1_19_e t p (fun i => (zero_lt_one.trans_le (b i)).ne')
  simp only [one_div] at z
  exact inv_ne_zero p (tendsto_nhds_unique k z)
abbrev VanishingReciprocalObstruction := exercise_6_5_1_inverse_hint

-- 166:8-10 A finite limit would be at least one; its inverse cannot vanish.
theorem exercise_6_5_1_diverges (q : ℚ) (h : 0 < q) : Diverges (countPower q) := by
  refine VanishingReciprocalObstruction _ (fun i => ?_) (ReciprocalRationalLimit q h)
  rw [countPower,RationalPowerBridge]
  exact Real.one_le_rpow (by simp [count]) (by exact_mod_cast h.le)
abbrev RationalPowerDivergence := exercise_6_5_1_diverges

-- 166:11-12 For nonzero magnitude below one squeeze between opposite positive geometric streams.
theorem exercise_6_5_2_hint (x : ℝ) (p : 0 < |x|) (h : |x| < 1) :
    Approaches (powers x) 0 := by
  have t := GeometricLimit _ p h
  refine Squeeze (fun i => -powers |x| i) _ (powers |x|) 0 (fun i => ?_) ?_ t
  · simpa [powers,abs_pow] using (abs_le.mp (le_refl |powers x i|))
  · simpa using Tendsto.neg t
abbrev SignedPowerSqueeze := exercise_6_5_2_hint

-- 166:11-12 Handle zero separately, use a shift for minus one, and transfer divergence by absolute value.
theorem exercise_6_5_2 (x : ℝ) :
    (|x| < 1 → Approaches (powers x) 0) ∧ (x = 1 → Approaches (powers x) 1) ∧
    (x = -1 → Diverges (powers x)) ∧ (1 < |x| → Diverges (powers x)) := by
  refine ⟨fun h => ?_,?_,?_,?_⟩
  · by_cases b : x = 0
    · subst x
      unfold powers
      simpa using ConstantLimit 0
    · exact SignedPowerSqueeze x (abs_pos.mpr b) h
  · rintro rfl
    unfold powers
    simpa using ConstantLimit 1
  · rintro rfl h
    exact OscillationObstruction.2.2 ((ConvergenceIgnoresPrefix alternating 1).mpr h)
  · rintro h ⟨L,t⟩
    exact GrowingPowersDiverge _ h ⟨|L|,by unfold powers; simpa [powers,abs_pow] using Tendsto.abs t⟩
abbrev PowerCases := exercise_6_5_2

-- 165:30-31 Every real base of magnitude below one gives a zero limit.
theorem lemma_6_5_2_small (x : ℝ) : |x| < 1 → Approaches (powers x) 0 := (PowerCases x).1
abbrev SmallBaseLimit := lemma_6_5_2_small

-- 165:31-31 Unit base gives the constant one limit.
theorem lemma_6_5_2_one : Approaches (powers 1) 1 := (PowerCases 1).2.1 rfl
abbrev UnitBaseLimit := lemma_6_5_2_one

-- 165:32-33 Minus one and all bases outside the closed unit interval give divergence.
theorem lemma_6_5_2_diverges (x : ℝ) (h : x = -1 ∨ 1 < |x|) : Diverges (powers x) :=
  h.elim (PowerCases x).2.2.1 (PowerCases x).2.2.2
abbrev DivergentGeometricCases := lemma_6_5_2_diverges

def roots (x : ℝ) (hx : 0 < x) (i : ℕ) := RootOf x hx.le (i+1) (Nat.succ_pos _)

-- 166:14-16 Some positive-degree root of any positive M is at most one plus epsilon.
theorem exercise_6_5_3_hint (e M : ℝ) (p : 0 < e) (h : 0 < M) :
    ∃ i, roots M h i ≤ 1+e := by
  by_contra! b
  have d := DivergentGeometricCases (1+e) (.inr (by rw [abs_of_pos (by linarith)]; linarith))
  have U (i) : powers (1+e) i ≤ M := by
    have q := pow_le_pow_left₀ (by linarith : 0 ≤ 1+e) (b i).le (i+1)
    rw [roots,RootPowerIdentity] at q
    exact q
  obtain ⟨L,t,_⟩ := IncreasingLimit _ _ U (fun i => by
    unfold powers
    rw [pow_succ _ (i+1)]
    exact le_mul_of_one_le_right (by positivity) (by linarith))
  exact d ⟨L,t⟩
abbrev OneSmallRoot := exercise_6_5_3_hint

-- 166:13-16 At and above one, all sufficiently high roots stay between one and one plus epsilon.
theorem exercise_6_5_3_above (x : ℝ) (hx : 0 < x) (h : 1 ≤ x) :
    Approaches (roots x hx) 1 := by
  rcases h.eq_or_lt with rfl|h
  · unfold roots
    simpa [RootOfOne] using ConstantLimit 1
  apply (WeakLimitCriterion _ _).mpr
  intro e he
  obtain ⟨i,H⟩ := OneSmallRoot e x he hx
  refine ⟨i,fun n hn => ?_⟩
  have l : 1 < roots x hx n := (RootSideOfOne _ hx.le _ (Nat.succ_pos n)).1 h
  have u : roots x hx n ≤ roots x hx i := by
    rcases hn.eq_or_lt with rfl|k
    · exact le_rfl
    · exact (RootsDecreaseAboveOne x h _ _ (Nat.succ_pos i) (Nat.succ_lt_succ k)).le
  exact abs_le.mpr ⟨by linarith,by linarith⟩
abbrev RootLimitAbove := exercise_6_5_3_above

-- 166:13-16 For a base below one invert the roots of its reciprocal.
theorem exercise_6_5_3_below (x : ℝ) (hx : 0 < x) (h : x < 1) :
    Approaches (roots x hx) 1 := by
  have p := inv_pos.mpr hx
  have t := RootLimitAbove x⁻¹ p ((one_lt_inv₀ hx).mpr h).le
  have k := theorem_6_1_19_e t one_ne_zero (fun i => (PositiveRoot _ p _ (Nat.succ_pos i)).ne')
  have e : (fun i => (roots x⁻¹ p i)⁻¹) = roots x hx := by
    funext i
    rw [roots,roots,RootPowerBridge,RootPowerBridge,Real.inv_rpow hx.le,inv_inv]
  rwa [e,inv_one] at k
abbrev RootLimitBelow := exercise_6_5_3_below

-- 165:34-35 Positive radicands have roots tending to one as the positive degree grows.
theorem lemma_6_5_3 (x : ℝ) (hx : 0 < x) : Approaches (roots x hx) 1 :=
  (le_or_gt 1 x).elim (RootLimitAbove x hx) (RootLimitBelow x hx)
abbrev RootLimit := lemma_6_5_3

end Tao.Analysis1.Chapter06

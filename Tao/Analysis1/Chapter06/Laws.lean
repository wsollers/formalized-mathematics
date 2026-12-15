import Tao.Analysis1.Chapter06.Convergence

noncomputable section
namespace Tao.Analysis1.Chapter06
open Chapter05 Filter
open scoped Topology

-- 147:40-43 A specified real majorant bounds every absolute value.
def definition_6_1_16_by (a : Stream) (M : ℝ) := ∀ i, |a i| ≤ M
abbrev Majorized := definition_6_1_16_by

-- 147:43-45 Boundedness asks for a strictly positive majorant.
def definition_6_1_16 (a : Stream) := ∃ M, 0 < M ∧ Majorized a M
abbrev RealBounded := definition_6_1_16

-- 149:65-67 The bound at a rational value and existence of a bound are both preserved and reflected.
theorem exercise_6_1_7 (a : StreamQ) :
    (∀ q : ℚ, BoundedBy ℕ q a ↔ Majorized (fun i => a i) q) ∧
    (HasBound ℕ a ↔ RealBounded (fun i => a i)) := by
  have b (q : ℚ) : BoundedBy ℕ q a ↔ Majorized (fun i => a i) q := by
    constructor
    · intro h i
      change |(a i : ℝ)| ≤ (q : ℝ)
      exact_mod_cast h.2 i
    · intro h
      have k (i) : |a i| ≤ q := by
        have t : |(a i : ℝ)| ≤ (q : ℝ) := h i
        exact_mod_cast t
      exact ⟨(abs_nonneg _).trans (k 0), k⟩
  refine ⟨b,?_,?_⟩
  · rintro ⟨q,h⟩
    have p : (0:ℝ) ≤ q := by exact_mod_cast h.1
    exact ⟨q+1,by linarith,fun n => ((b q).mp h n).trans (by linarith)⟩
  · rintro ⟨M,_,h⟩
    obtain ⟨q,p,_⟩ := exists_rat_btwn (show M < M+1 by linarith)
    exact ⟨q,(b q).mpr fun n => (h n).trans p.le⟩
abbrev CastBoundedness := exercise_6_1_7

-- 148:5-8 Bound the unit-steady tail, then enlarge the bound for each preceding term.
theorem p148_l05 (a : Stream) (ha : RealCauchy a) : RealBounded a := by
  obtain ⟨N,H⟩ := ((WeakPairCriterion a).mp ha 1 one_pos).2
  have extend (k : ℕ) (M : ℝ) (p : 0 < M) (b : ∀ i ≥ k, |a i| ≤ M) : RealBounded a := by
    induction k generalizing M with
    | zero => exact ⟨M,p,fun i => b i (Nat.zero_le _)⟩
    | succ k ih =>
      refine ih (max M |a k|) (lt_max_of_lt_left p) (fun i hi => ?_)
      rcases hi.eq_or_lt with rfl|h
      · exact le_max_right _ _
      · exact (b i h).trans (le_max_left _ _)
  refine extend N (1+|a N|) (by positivity) (fun i hi => ?_)
  simpa using (abs_sub_le (a i) (a N) 0).trans
    (add_le_add (H i hi N le_rfl) (le_refl |a N - 0|))
abbrev CauchyMajorant := p148_l05

-- 148:10-12 Convergence implies boundedness via the Cauchy criterion.
theorem corollary_6_1_17 (a : Stream) (h : Converges a) : RealBounded a :=
  CauchyMajorant a (ConvergentCauchy a h)
abbrev ConvergentMajorant := corollary_6_1_17

def count (i : ℕ) : ℝ := i + (1:ℝ)

-- 148:13-14 The positive integers are unbounded and have no finite limit.
theorem example_6_1_18 : ¬RealBounded count ∧ Diverges count := by
  have h : ¬RealBounded count := by
    rintro ⟨M,_,H⟩
    obtain ⟨n,p⟩ := exists_nat_gt M
    have k := (le_abs_self _).trans (H n)
    unfold count at k
    linarith
  exact ⟨h,mt (ConvergentMajorant _) h⟩
abbrev CountsDiverge := example_6_1_18

variable {a b : Stream} {x y : ℝ}

-- 148:21-26 Limits commute with addition.
theorem theorem_6_1_19_a (h : Approaches a x) (k : Approaches b y) :
    Approaches (fun n => a n + b n) (x+y) := Tendsto.add h k
abbrev SumLimit := @theorem_6_1_19_a

-- 148:27-32 Limits commute with multiplication.
theorem theorem_6_1_19_b (h : Approaches a x) (k : Approaches b y) :
    Approaches (fun n => a n * b n) (x*y) := Tendsto.mul h k
abbrev ProductLimit := @theorem_6_1_19_b

-- 148:33-38 Apply multiplication with a constant first factor.
theorem theorem_6_1_19_c (h : Approaches a x) (c : ℝ) :
    Approaches (fun n => c * a n) (c*x) :=
  theorem_6_1_19_b (a := fun _ => c) tendsto_const_nhds h
abbrev ScalarLimit := @theorem_6_1_19_c

-- 148:39-44 Apply addition after scaling by negative one.
theorem theorem_6_1_19_d (h : Approaches a x) (k : Approaches b y) :
    Approaches (fun n => a n - b n) (x-y) := by
  simpa [sub_eq_add_neg] using theorem_6_1_19_a h (theorem_6_1_19_c k (-1))
abbrev DifferenceLimit := @theorem_6_1_19_d

-- 150:7-9 A nonvanishing sequence with nonzero limit has a global positive absolute gap.
theorem exercise_6_1_8_gap (k : Approaches b y) (hy : y ≠ 0) (hb : ∀ i, b i ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ |b i| := by
  have p := half_pos (abs_pos.mpr hy)
  obtain ⟨N,H⟩ := (WeakLimitCriterion _ _).mp k _ p
  have lower (m : ℕ) (d : ℝ) (hd : 0 < d) (B : ∀ i ≥ m, d ≤ |b i|) :
      ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ |b i| := by
    induction m generalizing d with
    | zero => exact ⟨d,hd,fun i => B i (Nat.zero_le _)⟩
    | succ m ih =>
      refine ih (min d |b m|) (lt_min hd (abs_pos.mpr (hb m))) (fun i hi => ?_)
      rcases hi.eq_or_lt with rfl|h
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (B i h)
  refine lower N _ p (fun i hi => ?_)
  have L := abs_sub_le y (b i) 0
  rw [sub_zero, sub_zero, abs_sub_comm y] at L
  linarith [H i hi]
abbrev NonzeroLimitGap := @exercise_6_1_8_gap

-- 148:45-53 Inversion with nonzero terms and nonzero limit.
theorem theorem_6_1_19_e (k : Approaches b y) (hy : y ≠ 0) (_hb : ∀ i, b i ≠ 0) :
    Approaches (fun n => (b n)⁻¹) y⁻¹ := Tendsto.inv₀ k hy
abbrev InverseLimit := @theorem_6_1_19_e

-- 149:4-13 Division with nonzero denominators and nonzero denominator limit.
theorem theorem_6_1_19_f (h : Approaches a x) (k : Approaches b y) (hy : y ≠ 0)
    (hb : ∀ i, b i ≠ 0) : Approaches (fun n => a n / b n) (x/y) := by
  simpa only [div_eq_mul_inv] using theorem_6_1_19_b h (theorem_6_1_19_e k hy hb)
abbrev QuotientLimit := @theorem_6_1_19_f

-- 149:14-20 Take the pointwise larger of two streams.
theorem theorem_6_1_19_g (h : Approaches a x) (k : Approaches b y) :
    Approaches (fun n => max (a n) (b n)) (max x y) := Tendsto.max h k
abbrev MaximumLimit := @theorem_6_1_19_g

-- 149:21-28 Take the pointwise smaller of two streams.
theorem theorem_6_1_19_h (h : Approaches a x) (k : Approaches b y) :
    Approaches (fun n => min (a n) (b n)) (min x y) := Tendsto.min h k
abbrev MinimumLimit := @theorem_6_1_19_h

-- 150:4-6 Multiplying by a constant, adding a negative and multiplying by a reciprocal suffice.
theorem exercise_6_1_8_hint (h : Approaches a x) (k : Approaches b y) :
    (∀ c : ℝ, Approaches (fun i => c * a i) (c*x)) ∧
    Approaches (fun i => a i - b i) (x-y) ∧
    (y ≠ 0 → (∀ i, b i ≠ 0) → Approaches (fun i => a i / b i) (x/y)) :=
  ⟨theorem_6_1_19_c h,theorem_6_1_19_d h k,theorem_6_1_19_f h k⟩
abbrev DerivedLimitRules := @exercise_6_1_8_hint

-- 150:4-9 Assemble all eight laws, deriving scaling, subtraction and division from earlier parts.
theorem exercise_6_1_8 (h : Approaches a x) (k : Approaches b y) :
    Approaches (fun n => a n + b n) (x+y) ∧ Approaches (fun n => a n * b n) (x*y) ∧
    (∀ c : ℝ, Approaches (fun n => c * a n) (c*x)) ∧
    Approaches (fun n => a n - b n) (x-y) ∧
    (y ≠ 0 → (∀ i, b i ≠ 0) → Approaches (fun n => (b n)⁻¹) y⁻¹ ∧
      Approaches (fun n => a n / b n) (x/y)) ∧
    Approaches (fun n => max (a n) (b n)) (max x y) ∧
    Approaches (fun n => min (a n) (b n)) (min x y) := by
  obtain ⟨scale,sub,quot⟩ := exercise_6_1_8_hint h k
  exact ⟨theorem_6_1_19_a h k,theorem_6_1_19_b h k,scale,sub,
    fun p q => ⟨theorem_6_1_19_e k p q,quot p q⟩,
    theorem_6_1_19_g h k,theorem_6_1_19_h h k⟩
abbrev EightLimitRules := @exercise_6_1_8

-- 150:10-12 A constant numerator over positive unit fractions has divergent quotient.
theorem exercise_6_1_9 :
    Approaches (fun _ => 1) 1 ∧ Approaches unitFrac 0 ∧ (∀ n, unitFrac n ≠ 0) ∧
    Diverges (fun n => 1 / unitFrac n) := by
  refine ⟨tendsto_const_nhds,UnitFractionLimit,fun n => by unfold unitFrac; positivity,?_⟩
  change Diverges (fun n => 1 / (1 / ((n : ℝ)+1)))
  simpa [one_div] using (show Diverges (fun n => (n : ℝ)+1) from CountsDiverge.2)
abbrev ZeroDenominatorLimit := exercise_6_1_9

-- 150:21-22 A smaller positive rational tolerance suffices for each real tolerance.
theorem exercise_6_1_10_hint (e : ℝ) (he : 0 < e) : ∃ q : ℚ, 0 < q ∧ (q:ℝ) < e := by
  obtain ⟨q,h,k⟩ := exists_rat_btwn he
  exact ⟨q,by exact_mod_cast h,k⟩
abbrev SmallerRationalBudget := exercise_6_1_10_hint

-- 150:13-22 Rational and real tests for eventual pairwise closeness agree even without Cauchyness.
theorem exercise_6_1_10 (a b : Stream) :
    (∀ q : ℚ, 0 < q → ∃ N, ∀ n ≥ N, |a n-b n| ≤ (q:ℝ)) ↔
    (∀ e : ℝ, 0 < e → ∃ N, ∀ n ≥ N, |a n-b n| ≤ e) := by
  constructor
  · intro h e he
    obtain ⟨q,p,k⟩ := SmallerRationalBudget e he
    obtain ⟨N,H⟩ := h q p
    exact ⟨N,fun n hn => (H n hn).trans k.le⟩
  · exact fun h q p => h q (by exact_mod_cast p)
abbrev EquivalentBudgetTests := exercise_6_1_10

end Tao.Analysis1.Chapter06

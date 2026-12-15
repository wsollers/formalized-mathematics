import Tao.Analysis1.AppendixB.Grids
import Mathlib.Algebra.Order.Field.Power

/-! Exercise B.2.3. Adjacent cells overlap only at a grid point. -/

noncomputable section
namespace Tao.Analysis1.AppendixB
open Filter Chapter06
open scoped Topology

def roof (d : Mantissa) (n : ℕ) := cut d n + placeUnit n

theorem cut_mono (d : Mantissa) : Monotone (cut d) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [cut_step]
  exact le_add_of_nonneg_right (frac_nonneg _ _)

theorem roof_anti (d : Mantissa) : Antitone (roof d) := by
  apply antitone_nat_of_succ_le
  intro n
  have h : (d.frac n).val ≤ 9 := Nat.le_of_lt_succ (d.frac n).isLt
  have k : ((d.frac n).val : ℝ) ≤ 9 := by exact_mod_cast h
  unfold roof
  rw [cut_step,fractionTerm,unit_succ]
  linarith [mul_le_mul_of_nonneg_right k (unit_positive n).le]

theorem exercise_B_2_3_bounds (d : Mantissa) (n : ℕ) :
    cut d n ≤ magnitude d ∧ magnitude d ≤ roof d n := by
  have u : Approaches (roof d) (magnitude d) := by
    unfold roof
    simpa only [add_zero] using (cut_limit d).add unit_limit
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds (cut_limit d)
      ((eventually_ge_atTop n).mono fun _ h => cut_mono d h),
    le_of_tendsto_of_tendsto u tendsto_const_nhds
      ((eventually_ge_atTop n).mono fun _ h => roof_anti d h)⟩
abbrev EveryPrefixBracketsItsValue := exercise_B_2_3_bounds

theorem cell_left (d : Mantissa) (x : ℝ) (n : ℕ) :
    Cell false x n (digitsThrough d n) ↔ cut d n ≤ x ∧ x < roof d n := by
  simp [Cell,roof,cut,add_mul]

theorem cell_right (d : Mantissa) (x : ℝ) (n : ℕ) :
    Cell true x n (digitsThrough d n) ↔ cut d n < x ∧ x ≤ roof d n := by
  simp [Cell,roof,cut,add_mul]

theorem exercise_B_2_3_endpoints (d : Mantissa) :
    Fits false (magnitude d) (digitsThrough d) ∨ Fits true (magnitude d) (digitsThrough d) := by
  by_cases e : ∃ m, cut d m = magnitude d
  · obtain ⟨m,hm⟩ := e
    left
    intro n
    have a := cut_mono d (le_max_left m n)
    have b := roof_anti d (le_max_right m n)
    have c : cut d (max m n) < roof d (max m n) :=
      lt_add_of_pos_right _ (unit_positive _)
    rw [hm] at a
    exact (cell_left d _ n).mpr ⟨(exercise_B_2_3_bounds d n).1,
      a.trans_lt (c.trans_le b)⟩
  · right
    intro n
    obtain ⟨lo,hi⟩ := exercise_B_2_3_bounds d n
    exact (cell_right d _ n).mpr ⟨lo.lt_of_ne fun h => e ⟨n,h⟩,hi⟩
abbrev OneEndpointRuleForAllPlaces := exercise_B_2_3_endpoints

theorem exercise_B_2_3_tails (d : Mantissa) (m : ℕ) :
    (cut d m = magnitude d → ∀ n ≥ m, (d.frac n).val = 0) ∧
    (roof d m = magnitude d → ∀ n ≥ m, (d.frac n).val = 9) := by
  constructor
  · intro hit n hn
    have a := cut_mono d hn
    have b := (exercise_B_2_3_bounds d (n+1)).1
    rw [cut_step,fractionTerm] at b
    have k : ((d.frac n).val : ℝ) * placeUnit (n+1) = 0 :=
      le_antisymm (by linarith) (frac_nonneg d n)
    exact_mod_cast (mul_eq_zero.mp k).resolve_right (unit_positive _).ne'
  · intro hit n hn
    have a := roof_anti d hn
    have b := (exercise_B_2_3_bounds d (n+1)).2
    have c := roof_anti d (Nat.le_succ n)
    have k : roof d (n+1) = roof d n := by linarith
    unfold roof at k
    rw [cut_step,fractionTerm,unit_succ] at k
    have prod : ((d.frac n).val : ℝ) * placeUnit n = 9 * placeUnit n := by linarith
    exact_mod_cast mul_right_cancel₀ (unit_positive n).ne' prod
abbrev EndpointForcesZerosOrNines := exercise_B_2_3_tails

private theorem cell_unique {b : Bool} {x : ℝ} {n i j : ℕ}
    (a : Cell b x n i) (c : Cell b x n j) : i = j := by
  have no {u v : ℕ} (p : Cell b x n u) (q : Cell b x n v) (lt : u < v) : False := by
    have e : (u : ℝ) + 1 ≤ v := by exact_mod_cast Nat.succ_le_of_lt lt
    have le := mul_le_mul_of_nonneg_right e (unit_positive n).le
    cases b <;> simp [Cell] at p q <;> linarith
  exact le_antisymm (le_of_not_gt (no c a)) (le_of_not_gt (no a c))

theorem exercise_B_2_3_unique {b : Bool} {x : ℝ} {d e : Mantissa}
    (h : Fits b x (digitsThrough d)) (k : Fits b x (digitsThrough e)) : d = e := by
  have eq (n : ℕ) := cell_unique (h n) (k n)
  have hw : d.whole = e.whole := eq 0
  have hf : d.frac = e.frac := by
    funext n
    apply Fin.ext
    have step := eq (n+1)
    rw [digitsThrough,digitsThrough,eq n] at step
    exact Nat.add_left_cancel step
  rcases d with ⟨i,f⟩
  rcases e with ⟨j,g⟩
  change i = j at hw
  change f = g at hf
  subst j
  subst g
  rfl
abbrev FixedEndpointExpansionUnique := @exercise_B_2_3_unique

def exercise_B_2_3_terminating (x : ℝ) := ∃ n m : ℤ, x = (n : ℝ) / 10^(-m)
abbrev Terminating := exercise_B_2_3_terminating

theorem exercise_B_2_3_grid (x : ℝ) :
    Terminating x ↔ ∃ a k : ℕ, |x| = (a : ℝ) * placeUnit k := by
  constructor
  · rintro ⟨n,m,rfl⟩
    rw [zpow_neg,div_inv_eq_mul,abs_mul,abs_zpow,abs_of_pos (by norm_num : (0:ℝ) < 10)]
    have e : (n.natAbs : ℝ) = |(n : ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    cases m with
    | ofNat i =>
      refine ⟨n.natAbs * 10^i,0,?_⟩
      simp [placeUnit,e]
    | negSucc i =>
      refine ⟨n.natAbs,i+1,?_⟩
      rw [zpow_negSucc,e,placeUnit,one_div,inv_pow]
  · rintro ⟨n,k,h⟩
    rw [p353_l14] at h
    rcases le_total 0 x with p | p
    · refine ⟨n,-(k : ℤ),?_⟩
      rw [abs_of_nonneg p] at h
      rw [Int.cast_natCast,zpow_neg,div_inv_eq_mul]
      exact h
    · refine ⟨-(n : ℤ),-(k : ℤ),?_⟩
      rw [abs_of_nonpos p] at h
      rw [Int.cast_neg,Int.cast_natCast,zpow_neg,div_inv_eq_mul,neg_mul,← h,neg_neg]
abbrev TerminationExactlyOnDecimalGrid := exercise_B_2_3_grid

private theorem different_at_grid {x : ℝ} {d e : Mantissa} {a n : ℕ}
    (p : Fits false x (digitsThrough d)) (q : Fits true x (digitsThrough e))
    (g : x = (a : ℝ) * placeUnit n) : d ≠ e := by
  intro eq
  subst e
  have l := ((cell_right d _ n).mp (q n)).1
  have u := ((cell_left d _ n).mp (p n)).2
  rw [cut,g] at l
  rw [roof,cut,g] at u
  have low : digitsThrough d n < a := by
    exact_mod_cast (mul_lt_mul_iff_left₀ (unit_positive n)).mp l
  have high : (a : ℝ) * placeUnit n < ((digitsThrough d n : ℝ)+1) * placeUnit n := by
    simpa only [add_mul,one_mul] using u
  have high' : a < digitsThrough d n + 1 := by
    exact_mod_cast (mul_lt_mul_iff_left₀ (unit_positive n)).mp high
  omega

def signed (x : ℝ) (d : Mantissa) : RealDecimal := ⟨decide (x < 0),d⟩

theorem signed_value {x : ℝ} {d : Mantissa} (h : magnitude d = |x|) :
    RealValue (signed x d) = x := by
  rcases lt_or_ge x 0 with p | p
  · simp [RealValue,definition_B_2_1_value,signed,sign,h,p,abs_of_neg p]
  · simp [RealValue,definition_B_2_1_value,signed,sign,h,not_lt.mpr p,abs_of_nonneg p]

theorem value_magnitude {s : RealDecimal} {x : ℝ} (e : RealValue s = x) :
    magnitude s.body = |x| := by
  subst x
  rcases s with ⟨b,d⟩
  cases b <;> simp [RealValue,definition_B_2_1_value,sign,abs_of_nonneg (magnitude_nonneg d)]

theorem nonzero_sign {s : RealDecimal} {x : ℝ} (ne : x ≠ 0) (e : RealValue s = x) :
    s = signed x s.body := by
  rcases s with ⟨b,d⟩
  have m := magnitude_nonneg d
  cases b <;> simp [RealValue,definition_B_2_1_value,sign] at e
  · have h : ¬ x < 0 := by linarith
    simp [signed,h]
  · have h : x < 0 := lt_of_le_of_ne (by linarith) ne
    simp [signed,h]

def ExactlyTwo (x : ℝ) := ∃ a b : RealDecimal, a ≠ b ∧ RealValue a = x ∧ RealValue b = x ∧
  ∀ s : RealDecimal, RealValue s = x → s = a ∨ s = b

theorem exercise_B_2_3_zero :
    ∀ s : RealDecimal, RealValue s = 0 ↔ s = ⟨false,zeroBody⟩ ∨ s = ⟨true,zeroBody⟩ := by
  have only (d : Mantissa) (e : magnitude d = 0) : Fits false 0 (digitsThrough d) := by
    have a := exercise_B_2_3_endpoints d
    rw [e] at a
    rcases a with p | p
    · exact p
    · have lt := ((cell_right d _ 0).mp (p 0)).1
      exact False.elim (lt.not_ge (mul_nonneg (Nat.cast_nonneg _) (unit_positive _).le))
  intro s
  constructor
  · intro h
    have e := value_magnitude h
    rw [abs_zero] at e
    have z : magnitude zeroBody = 0 := by
      simpa [RealValue,definition_B_2_1_value,sign] using p353_l20
    have b := exercise_B_2_3_unique (only _ e) (only _ z)
    rcases s with ⟨neg,d⟩
    change d = zeroBody at b
    subst d
    cases neg <;> simp
  · rintro (rfl | rfl)
    · exact p353_l20
    · exact (p353_l21 ⟨false,zeroBody⟩).trans (by rw [p353_l20,neg_zero])
abbrev ExactlyTwoSignedZeros := exercise_B_2_3_zero

theorem exercise_B_2_3_two (x : ℝ) (h : Terminating x) : ExactlyTwo x := by
  by_cases z : x = 0
  · subst x
    exact ⟨⟨false,zeroBody⟩,⟨true,zeroBody⟩,by simp,p353_l20,
      (exercise_B_2_3_zero _).mpr (.inr rfl),fun s => (exercise_B_2_3_zero s).mp⟩
  obtain ⟨a,n,g⟩ := (exercise_B_2_3_grid x).mp h
  obtain ⟨d,hd,p⟩ := spelling |x| (abs_nonneg _) false (by simp)
  obtain ⟨e,he,q⟩ := spelling |x| (abs_nonneg _) true (fun _ => abs_pos.mpr z)
  refine ⟨signed x d,signed x e,fun eq => different_at_grid p q g
    (congrArg definition_B_2_1.body eq),signed_value hd,signed_value he,?_⟩
  intro s hs
  have cases' := exercise_B_2_3_endpoints s.body
  rw [value_magnitude hs] at cases'
  rcases cases' with k | k
  · exact .inl ((nonzero_sign z hs).trans (congrArg (signed x) (exercise_B_2_3_unique k p)))
  · exact .inr ((nonzero_sign z hs).trans (congrArg (signed x) (exercise_B_2_3_unique k q)))
abbrev TerminatingDecimalsHaveTwoSpellings := exercise_B_2_3_two

theorem exercise_B_2_3_one (x : ℝ) (h : ¬ Terminating x) :
    ∃! s : RealDecimal, RealValue s = x := by
  have ne : x ≠ 0 := by
    rintro rfl
    exact h ⟨0,0,by norm_num⟩
  have strict (s : RealDecimal) (e : RealValue s = x) : Fits true |x| (digitsThrough s.body) := by
    intro n
    have b := exercise_B_2_3_bounds s.body n
    rw [value_magnitude e] at b
    refine (cell_right _ _ _).mpr ⟨b.1.lt_of_ne ?_,b.2⟩
    intro hit
    exact h ((exercise_B_2_3_grid x).mpr ⟨digitsThrough s.body n,n,hit.symm⟩)
  obtain ⟨s,e⟩ := theorem_B_2_2 x
  refine ⟨s,e,fun t f => ?_⟩
  exact (nonzero_sign ne f).trans ((congrArg (signed x)
    (exercise_B_2_3_unique (strict t f) (strict s e))).trans (nonzero_sign ne e).symm)
abbrev NonterminatingDecimalUnique := exercise_B_2_3_one

theorem exercise_B_2_3 (x : ℝ) :
    (Terminating x ∧ ExactlyTwo x) ∨
    (¬ Terminating x ∧ ∃! s : RealDecimal, RealValue s = x) := by
  by_cases h : Terminating x
  · exact .inl ⟨h,exercise_B_2_3_two x h⟩
  · exact .inr ⟨h,exercise_B_2_3_one x h⟩
abbrev DecimalMultiplicityDichotomy := exercise_B_2_3

end Tao.Analysis1.AppendixB

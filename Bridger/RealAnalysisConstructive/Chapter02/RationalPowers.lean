import Bridger.RealAnalysisConstructive.Chapter02.Roots

namespace Bridger.RealAnalysisConstructive.Chapter02
noncomputable section

variable {A B : ℝ} {m n : ℤ} {r s : ℚ}

theorem definition_2_3_1_1 (A : ℝ) : A^(0:ℤ) = 1 := zpow_zero _
theorem definition_2_3_1_2 (a : 0 < A) (n : ℤ) : A^(n+1) = A*A^n := by
  rw [zpow_add₀ a.ne',zpow_one,mul_comm]
theorem definition_2_3_1_3 (A : ℝ) (h : n < 0) :
    A^n = 1/A^(-n) ∧ A^n = 1/A^|n| := by
  simp [abs_of_neg h,one_div,zpow_neg]

theorem exercise_2_3_1_nat (A B : ℝ) (m n : ℕ) :
    A^(m+n) = A^m*A^n ∧ (A^m)^n = A^(m*n) ∧ (A*B)^n = A^n*B^n := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [← Nat.add_assoc, Nat.mul_succ,pow_succ (A^m),pow_succ (A*B),pow_succ A (m+n),
      pow_succ A n,pow_succ B n,h.1,h.2.1,h.2.2,pow_add A (m*n)]
    exact ⟨by ring,rfl,by ring⟩

theorem proposition_2_3_2_1_counterexample :
    (0:ℝ)^((1:ℤ)+(-1)) ≠ (0:ℝ)^(1:ℤ)*0^(-1:ℤ) := by norm_num

theorem proposition_2_3_2_1_corrected (h : A ≠ 0) (m n : ℤ) : A^(m+n) = A^m*A^n :=
  zpow_add₀ h _ _
theorem proposition_2_3_2_2 (A : ℝ) (m n : ℤ) : (A^m)^n = A^(m*n) := (zpow_mul _ _ _).symm
theorem proposition_2_3_2_3 (A B : ℝ) (n : ℤ) : (A*B)^n = A^n*B^n := mul_zpow _ _ _

theorem exercise_2_3_1_a (a : 0 < A) (m n : ℤ) : A^(m+n) = A^m*A^n := by
  cases m with
  | ofNat i =>
    cases n with
    | ofNat j =>
      change A^((i:ℤ)+j) = A^(i:ℤ)*A^(j:ℤ)
      rw [← Int.natCast_add,zpow_natCast,zpow_natCast,zpow_natCast]
      exact (exercise_2_3_1_nat A A i j).1
    | negSucc j => exact proposition_2_3_2_1_corrected a.ne' _ _
  | negSucc i => exact proposition_2_3_2_1_corrected a.ne' _ _

theorem exercise_2_3_1_b (A : ℝ) (m n : ℤ) : (A^m)^n = A^(m*n) := by
  have pos (i j : ℕ) : (A^(i:ℤ))^(j:ℤ) = A^((i:ℤ)*j) := by
    rw [← Int.natCast_mul,zpow_natCast,zpow_natCast,zpow_natCast]
    exact (exercise_2_3_1_nat A A i j).2.1
  cases m with
  | ofNat i =>
    cases n with
    | ofNat j => exact pos i j
    | negSucc j =>
      change (A^(i:ℤ))^(-((j+1:ℕ):ℤ)) = A^((i:ℤ)*(-((j+1:ℕ):ℤ)))
      rw [mul_neg,zpow_neg,zpow_neg,pos]
  | negSucc i =>
    change (A^(-((i+1:ℕ):ℤ)))^n = A^(-((i+1:ℕ):ℤ)*n)
    rw [neg_mul,zpow_neg,inv_zpow,zpow_neg]
    cases n with
    | ofNat j => exact congrArg Inv.inv (pos (i+1) j)
    | negSucc j =>
      rw [show Int.negSucc j = -((j+1:ℕ):ℤ) by rfl,mul_neg,zpow_neg,zpow_neg,pos]

theorem exercise_2_3_1_c (A B : ℝ) (n : ℤ) : (A*B)^n = A^n*B^n := by
  cases n with
  | ofNat j =>
    simp only [Int.ofNat_eq_coe,zpow_natCast]
    exact (exercise_2_3_1_nat A B 0 j).2.2
  | negSucc j =>
    simp only [zpow_negSucc,(exercise_2_3_1_nat A B 0 (j+1)).2.2,mul_inv]

theorem lemma_2_3_3 (a : 0 < A) (b : 0 < B) (p : n ≠ 0) (h : A^n = B^n) : A = B := by
  have aux {k : ℤ} (r : 0 < k) (e : A^k = B^k) : A = B :=
    le_antisymm ((zpow_le_zpow_iff_left₀ a.le b.le r).mp e.le)
      ((zpow_le_zpow_iff_left₀ b.le a.le r).mp e.ge)
  rcases lt_or_gt_of_ne p with t|t
  · exact aux (neg_pos.mpr t) (by rw [zpow_neg,zpow_neg,h])
  · exact aux t h

theorem exercise_2_3_2 (p : n ≠ 0) :
    Set.InjOn (fun x : ℝ => x^n) (Set.Ioi 0) := fun _ a _ b => lemma_2_3_3 a b p

def intRoot (A : ℝ) (n : ℤ) := A ^ (n⁻¹ : ℝ)

lemma intRoot_eq (a : 0 < A) (p : n ≠ 0) : intRoot A n ^ n = A := by
  unfold intRoot
  rw [← Real.rpow_mul_intCast a.le,inv_mul_cancel₀ (by exact_mod_cast p),Real.rpow_one]

theorem lemma_2_3_4 (a : 0 < A) (m : ℤ) (p : n ≠ 0) :
    (intRoot A n)^m = intRoot (A^m) n := by
  apply lemma_2_3_3 (zpow_pos (Real.rpow_pos_of_pos a _) m)
    (Real.rpow_pos_of_pos (zpow_pos a m) _) p
  change ((intRoot A n)^m)^n = (intRoot (A^m) n)^n
  rw [zpow_comm,intRoot_eq a p,intRoot_eq (zpow_pos a m) p]

theorem p101_l12_counterexample : intRoot 2 0 ^ (0:ℤ) ≠ (2:ℝ) := by norm_num

def qPower (A : ℝ) (r : ℚ) := root r.den (A^r.num)

theorem qPower_eq (a : 0 < A) (r : ℚ) : qPower A r = A^(r:ℝ) := by
  unfold qPower root
  rw [Rat.cast_def,div_eq_mul_inv,Real.rpow_intCast_mul a.le]

theorem p101_l22_witness (a : 0 < A) (r : ℚ) :
    ∃ X : Chapter01.Number, 0 < Chapter01.val X ∧ Chapter01.val X ^ r.den = A^r.num ∧
      Chapter01.val X = qPower A r := by
  let C := A^r.num
  have c : 0 < C := zpow_pos a _
  obtain ⟨u,v,w⟩ := p097_l42 r.den_pos c le_rfl
  have d : min C 1 ≤ max C 1 := (min_le_left _ _).trans (le_max_left _ _)
  have h := exercise_2_2_3 r.den_pos u d
  obtain ⟨chain,_⟩ := p095_l17 (f := fun x => x^r.den) d (show C ∈ Set.Icc (min C 1 ^ r.den) (max C 1 ^ r.den)
    from ⟨v,w⟩) h.pos h.lo
  obtain ⟨i,e⟩ := p095_l31 chain h.top h.hi
  have p := u.trans_le i.1
  exact ⟨chain.answer,p,e,rootBridge r.den_pos p.le e⟩

theorem definition_2_3_5 (a : 0 < A) (m n : ℕ) (hn : 0 < n) :
    qPower A (m/n : ℚ) = root n (A^m) := by
  rw [qPower_eq a,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,div_eq_mul_inv,
    Real.rpow_natCast_mul a.le]; rfl

theorem definition_2_3_6 (a : 0 < A) (r : ℚ) : qPower A r = 1/qPower A (-r) := by
  rw [qPower_eq a,qPower_eq a,Rat.cast_neg,Real.rpow_neg a.le,one_div,inv_inv]

theorem lemma_2_3_7 (a : 0 < A) (b : 0 < B) (p : n ≠ 0) :
    intRoot (A*B) n = intRoot A n*intRoot B n := by
  apply lemma_2_3_3 (Real.rpow_pos_of_pos (mul_pos a b) _)
    (mul_pos (Real.rpow_pos_of_pos a _) (Real.rpow_pos_of_pos b _)) p
  change (intRoot (A*B) n)^n = (intRoot A n*intRoot B n)^n
  rw [mul_zpow,intRoot_eq a p,intRoot_eq b p,intRoot_eq (mul_pos a b) p]

theorem proposition_2_3_8_1 (a : 0 < A) (m n u v : ℤ) (p : n ≠ 0) (q : v ≠ 0)
    (e : m*v = u*n) : intRoot (A^m) n = intRoot (A^u) v := by
  apply lemma_2_3_3 (Real.rpow_pos_of_pos (zpow_pos a m) _)
    (Real.rpow_pos_of_pos (zpow_pos a u) _) (mul_ne_zero p q)
  change (intRoot (A^m) n)^(n*v) = (intRoot (A^u) v)^(n*v)
  rw [zpow_mul,intRoot_eq (zpow_pos a m) p,Int.mul_comm n v,zpow_mul _ v n,
    intRoot_eq (zpow_pos a u) q,← zpow_mul,← zpow_mul,e]
theorem proposition_2_3_8_2 (a : 0 < A) (b : 0 < B) (r : ℚ) :
    qPower (A*B) r = qPower A r*qPower B r := by
  rw [qPower_eq (mul_pos a b),qPower_eq a,qPower_eq b,Real.mul_rpow a.le b.le]
theorem proposition_2_3_8_3 (a : 0 < A) (r s : ℚ) :
    qPower A (r+s) = qPower A r*qPower A s := by
  simp only [qPower_eq a,Rat.cast_add,Real.rpow_add a]
theorem proposition_2_3_8_4 (a : 0 < A) (r s : ℚ) :
    qPower (qPower A r) s = qPower A (r*s) := by
  rw [qPower_eq a,qPower_eq (Real.rpow_pos_of_pos a _),qPower_eq a,Rat.cast_mul,Real.rpow_mul a.le]

theorem exercise_2_3_3 (a : 0 < A) (m : ℤ) (p : 0 < n) :
    intRoot (A^(-m)) (-n) = intRoot (A^m) n :=
  proposition_2_3_8_1 a _ _ _ _ (neg_ne_zero.mpr p.ne') p.ne' (by ring)

theorem proposition_2_3_9 (a : 1 ≤ A) (t : r ≤ s) : qPower A r ≤ qPower A s := by
  have p := zero_lt_one.trans_le a
  rw [qPower_eq p,qPower_eq p]
  exact Real.rpow_le_rpow_of_exponent_le a (by exact_mod_cast t)

theorem p102_l12_counterexample : ¬ (2:ℝ) ≤ 2^(0:ℕ) := by norm_num
theorem p102_l12_corrected (a : 1 ≤ A) {n : ℕ} (p : 0 < n) : A ≤ A^n := le_self_pow₀ a p.ne'

theorem p102_l14 (a : 1 ≤ A) {n : ℕ} (p : 0 < n) :
    Lower (root n) 1 (A^n) (slope n A)⁻¹ ∧ 0 ≤ (slope n A)⁻¹*(A-1) ∧
    (slope n A)⁻¹*(A-1) ≤ root n A-1 := by
  obtain ⟨g,s,h⟩ := theorem_2_2_1 a (exercise_2_2_3 p one_pos a)
  rw [one_pow] at s h
  have v := p102_l12_corrected a p
  have l : Lower (root n) 1 (A^n) (slope n A)⁻¹ := by
    intro x y u t w
    have i : x ∈ Set.Icc 1 (A^n) := ⟨u,t.trans w⟩
    have j : y ∈ Set.Icc 1 (A^n) := ⟨u.trans t,w⟩
    rw [← rootBridge p (zero_le_one.trans (s.1 i).1) (s.2 i),
      ← rootBridge p (zero_le_one.trans (s.1 j).1) (s.2 j)]
    exact h.lo u t w
  exact ⟨l,mul_nonneg h.pos.le (sub_nonneg.mpr a),by simpa [root] using l le_rfl a v⟩

abbrev ZerothPower := @definition_2_3_1_1
abbrev SuccessorPower := @definition_2_3_1_2
abbrev NegativePower := @definition_2_3_1_3
abbrev ZeroOppositePowers := @proposition_2_3_2_1_counterexample
abbrev AddIntegerExponents := @proposition_2_3_2_1_corrected
abbrev IterateIntegerPowers := @proposition_2_3_2_2
abbrev IntegerProductPower := @proposition_2_3_2_3
abbrev CancelPower := @lemma_2_3_3
abbrev InterchangeRoot := @lemma_2_3_4
abbrev IndexZero := @p101_l12_counterexample
abbrev IntegerRootLaw := @intRoot_eq
abbrev NaturalRationalPower := @definition_2_3_5
abbrev ReducedPowerWitness := @p101_l22_witness
abbrev ReducedPower := @qPower
abbrev ReducedValue := @qPower_eq
abbrev RationalReciprocal := @definition_2_3_6
abbrev ProductRoot := @lemma_2_3_7
abbrev FractionIndependence := @proposition_2_3_8_1
abbrev RationalProductPower := @proposition_2_3_8_2
abbrev RationalExponentSum := @proposition_2_3_8_3
abbrev IterateRationalPower := @proposition_2_3_8_4
abbrev RationalMonotonicity := @proposition_2_3_9
abbrev ZerothPowerDrop := @p102_l12_counterexample
abbrev PositivePowerGrowth := @p102_l12_corrected
abbrev RootLowerSlope := @p102_l14
abbrev InductivePowers := @exercise_2_3_1_nat
abbrev AddSignedPowers := @exercise_2_3_1_a
abbrev NestedSignedPowers := @exercise_2_3_1_b
abbrev FactoredSignedPowers := @exercise_2_3_1_c
abbrev SignedPowerInjection := @exercise_2_3_2
abbrev NegateBothIndices := @exercise_2_3_3

end
end Bridger.RealAnalysisConstructive.Chapter02

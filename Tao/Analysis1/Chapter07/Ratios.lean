import Tao.Analysis1.Chapter07.RootTest

/-! §7.5. All limiting extrema take values in EReal. Separate by a
finite real before any division or exponentiation. -/

noncomputable section
namespace Tao.Analysis1.Chapter07
open Chapter05 Chapter06 Filter
variable {a b : Stream} {r : ℝ}

def ratios (c : Stream) (i : ℕ) := c (i+1) / c i
def magnitude (a : Stream) (i : ℕ) := |a i|

theorem compareEventually {N : ℕ} (h : ∀ i ≥ N, a i ≤ b i) :
    UpperLimit a ≤ UpperLimit b ∧ LowerLimit a ≤ LowerLimit b := by
  have t := (CompareExtrema (fun n => a (n+N)) (fun n => b (n+N))
    (fun i => h _ (by omega))).2.2
  rwa [(ShiftEnvelopes a N).1,(ShiftEnvelopes b N).1,
    (ShiftEnvelopes a N).2,(ShiftEnvelopes b N).2] at t

-- 196:25-32 Positive ratios have nonnegative upper limit, never minus infinity; plus infinity already bounds every root limit.
theorem p196_l25 (p : ∀ i, 0 < a i) (d : ℕ) :
    0 ≤ UpperLimit (ratios a) ∧ UpperLimit (ratios a) ≠ ⊥ ∧
    (UpperLimit (ratios a) = ⊤ → UpperLimit (rootTail d a) ≤ UpperLimit (ratios a)) := by
  have u : 0 ≤ UpperLimit (ratios a) :=
    (nonnegEnvelopes (a := ratios a) fun i => (div_pos (p _) (p _)).le).2
  exact ⟨u,((EReal.bot_lt_coe 0).trans_le u).ne',fun h => by rw [h]; exact le_top⟩
abbrev RatioEnvelopeEndpoints := @p196_l25

-- 196:33-39 Iterating an upper ratio bound from N gives the geometric growth bound with exponent i−N.
theorem p196_l33 (p : ∀ i, 0 < a i) (hr : 0 < r) (N : ℕ)
    (h : ∀ i ≥ N, ratios a i ≤ r) (i : ℕ) (hi : N ≤ i) :
    a i ≤ a N * r^(i-N) := by
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have t := (div_le_iff₀ (p i)).mp (h i hi)
    rw [show i+1-N=i-N+1 by omega,pow_succ,← mul_assoc]
    exact t.trans (by rw [mul_comm r]; exact mul_le_mul_of_nonneg_right ih hr.le)
abbrev IterateUpperRatio := @p196_l33

-- 197:42-42 The lower ratio bound iterates in the reverse direction.
theorem exercise_7_5_1_growth (p : ∀ i, 0 < a i) (hr : 0 < r) (N : ℕ)
    (h : ∀ i ≥ N, r ≤ ratios a i) (i : ℕ) (hi : N ≤ i) :
    a N * r^(i-N) ≤ a i := by
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have t := (le_div_iff₀ (p i)).mp (h i hi)
    rw [show i+1-N=i-N+1 by omega,pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih hr.le).trans (by rw [mul_comm]; exact t)
abbrev IterateLowerRatio := @exercise_7_5_1_growth

-- 196:40-45 Absorb the initial value into A and take the positive-degree root of the comparison sequence.
theorem p196_l40 (d N i : ℕ) (hi : N ≤ i) (p : ∀ j, 0 < a j) (hr : 0 < r) :
    let A := a N / r^(N+d+1)
    0 < A ∧ a N * r^(i-N) = A * r^(i+d+1) ∧
    (A*r^(i+d+1)) ^ (((i+d+1:ℕ):ℝ)⁻¹) = A ^ (((i+d+1:ℕ):ℝ)⁻¹) * r := by
  intro A
  have ha : 0 < A := div_pos (p _) (by positivity)
  refine ⟨ha,?_,?_⟩
  · rw [show i+d+1=N+d+1+(i-N) by omega,pow_add,← mul_assoc]
    rw [show A*r^(N+d+1) = a N from div_mul_cancel₀ _ (by positivity)]
  · rw [Real.mul_rpow ha.le (by positivity),Real.pow_rpow_inv_natCast hr.le (by omega)]
abbrev NormalizeGeometricGrowth := @p196_l40

-- 196:46-49 The fixed positive coefficient contributes a factor tending to one, even for shifted degrees.
theorem p196_l46 (d : ℕ) (A r : ℝ) (p : 0 < A) :
    Approaches (fun i => A ^ (((i+d+1:ℕ):ℝ)⁻¹) * r) r := by
  have t := ((ShiftLimit _ _ d).mp (RootLimit A p)).mul_const r
  simpa only [roots,RootPowerBridge,one_mul] using t
abbrev FixedCoefficientDisappears := p196_l46

-- 196:33-55 Each real number strictly above the ratio upper limit also bounds the root upper limit.
theorem p196_l50 (d : ℕ) (p : ∀ i, 0 < a i) (h : UpperLimit (ratios a) < (r:EReal)) :
    UpperLimit (rootTail d a) ≤ r := by
  have hr : 0 < r := EReal.coe_lt_coe_iff.mp ((p196_l25 p d).1.trans_lt h)
  obtain ⟨N,H⟩ := (EventualOuterBounds _).1 _ h
  let A := a N/r^(N+d+1)
  have pos : 0 < A := div_pos (p _) (by positivity)
  have b (i : ℕ) (hi : N ≤ i) : rootTail d a i ≤ A ^ (((i+d+1:ℕ):ℝ)⁻¹)*r := by
    have u := p196_l33 p hr N (fun j hj => (EReal.coe_lt_coe_iff.mp (H j hj)).le) i hi
    obtain ⟨_,eq,k⟩ := p196_l40 d N i hi p hr
    unfold rootTail
    rw [abs_of_pos (p i),← k]
    exact Real.rpow_le_rpow (p i).le (u.trans eq.le) (by positivity)
  exact (compareEventually (a := rootTail d a)
    (b := fun i => A ^ (((i+d+1:ℕ):ℝ)⁻¹)*r) b).1.trans
    ((EqualEnvelopes ..).mp (p196_l46 d A r pos)).1.le
abbrev RatioMajorizesRoots := @p196_l50

-- 196:56-61 A strict gap would contain a real separator, contradicting its upper bound.
theorem lemma_7_5_2_last (d : ℕ) (p : ∀ i, 0 < a i) :
    UpperLimit (rootTail d a) ≤ UpperLimit (ratios a) := by
  by_contra! gap
  obtain ⟨r,l,u⟩ := EReal.exists_between_coe_real gap
  exact u.not_ge (p196_l50 d p l)
abbrev UpperRootRatioBound := @lemma_7_5_2_last

-- 197:42-42 A positive separator below the ratio lower limit contradicts the corresponding eventual root bound.
theorem exercise_7_5_1_tail (d : ℕ) (p : ∀ i, 0 < a i) :
    LowerLimit (ratios a) ≤ LowerLimit (rootTail d a) := by
  by_contra! gap
  obtain ⟨r,l,u⟩ := EReal.exists_between_coe_real gap
  have hr : 0 < r := EReal.coe_lt_coe_iff.mp ((p195_l18 d a).2.1.trans_lt l)
  obtain ⟨N,H⟩ := (EventualOuterBounds _).2 _ u
  let A := a N/r^(N+d+1)
  have pos : 0 < A := div_pos (p _) (by positivity)
  have b (i : ℕ) (hi : N ≤ i) : A ^ (((i+d+1:ℕ):ℝ)⁻¹)*r ≤ rootTail d a i := by
    have v := exercise_7_5_1_growth p hr N (fun j hj => (EReal.coe_lt_coe_iff.mp (H j hj)).le) i hi
    obtain ⟨_,eq,k⟩ := p196_l40 d N i hi p hr
    unfold rootTail
    rw [abs_of_pos (p i),← k]
    exact Real.rpow_le_rpow (mul_pos pos (by positivity)).le (eq.ge.trans v) (by positivity)
  exact l.not_ge (((EqualEnvelopes ..).mp (p196_l46 d A r pos)).2.ge.trans
    (compareEventually (a := fun i => A ^ (((i+d+1:ℕ):ℝ)⁻¹)*r) (b := rootTail d a) b).2)
abbrev LowerRootRatioBound := @exercise_7_5_1_tail

theorem ratio_shift (a : Stream) (k : ℕ) :
    UpperLimit (ratios (dropTerms k a)) = UpperLimit (ratios a) ∧
    LowerLimit (ratios (dropTerms k a)) = LowerLimit (ratios a) := by
  have e : ratios (dropTerms k a) = fun n => ratios a (n+k) := by
    funext n
    simp [ratios,dropTerms,add_comm,add_left_comm,add_assoc]
  rw [e]; exact ShiftEnvelopes _ _

-- 197:42-42 Undo the finite prefix shift to obtain the first inequality at any original integer start.
theorem exercise_7_5_1 (m : ℤ) (p : ∀ i, 0 < a i) :
    LowerLimit (ratios a) ≤ LowerLimit (LabelledRoots m a) := by
  rw [← (ratio_shift a (1-m).toNat).2]
  exact exercise_7_5_1_tail _ (a := dropTerms _ a) (fun _ => p _)
abbrev LowerRatioAtIntegerStart := @exercise_7_5_1

-- 196:4-24 The extended lower and upper root limits lie between the two successive-ratio limits.
theorem lemma_7_5_2 (m : ℤ) (p : ∀ i, 0 < a i) :
    LowerLimit (ratios a) ≤ LowerLimit (LabelledRoots m a) ∧
    LowerLimit (LabelledRoots m a) ≤ UpperLimit (LabelledRoots m a) ∧
    UpperLimit (LabelledRoots m a) ≤ UpperLimit (ratios a) := by
  refine ⟨exercise_7_5_1 m p,(EnvelopeOrder _).2.1,?_⟩
  rw [← (ratio_shift a (1-m).toNat).1]
  exact lemma_7_5_2_last _ (a := dropTerms _ a) (fun _ => p _)
abbrev RatioRootSandwich := @lemma_7_5_2

theorem magnitudeRoots (m : ℤ) (a : Stream) : LabelledRoots m (magnitude a) = LabelledRoots m a := by
  funext i
  simp [LabelledRoots,theorem_7_5_1_roots,rootTail,dropTerms,magnitude]

-- 197:5-9 For nonzero terms the absolute ratios have strictly positive denominators and values.
theorem corollary_7_5_3_terms (p : ∀ i, a i ≠ 0) (n : ℕ) :
    0 < magnitude a n ∧ 0 < ratios (magnitude a) n :=
  ⟨abs_pos.mpr (p n),div_pos (abs_pos.mpr (p _)) (abs_pos.mpr (p _))⟩
abbrev ValidAbsoluteRatios := @corollary_7_5_3_terms

-- 197:10-15 An upper absolute ratio limit strictly below one forces both kinds of convergence.
theorem corollary_7_5_3_a (m : ℤ) (p : ∀ i, a i ≠ 0)
    (h : UpperLimit (ratios (magnitude a)) < 1) : Absolute a ∧ Conditional a := by
  have u := (lemma_7_5_2 m (a := magnitude a) (fun i => (corollary_7_5_3_terms p i).1)).2.2
  rw [magnitudeRoots] at u
  exact theorem_7_5_1_a m a (u.trans_lt h)
abbrev RatioTestConvergence := @corollary_7_5_3_a

-- 197:16-21 A lower absolute ratio limit strictly above one rules out both kinds of convergence.
theorem corollary_7_5_3_b (m : ℤ) (p : ∀ i, a i ≠ 0)
    (h : 1 < LowerLimit (ratios (magnitude a))) : SeriesDiverges a ∧ ¬Absolute a := by
  obtain ⟨l,u,_⟩ := lemma_7_5_2 m (a := magnitude a) (fun i => (corollary_7_5_3_terms p i).1)
  rw [magnitudeRoots] at l u
  exact theorem_7_5_1_b m a (h.trans_le (l.trans u))
abbrev RatioTestDivergence := @corollary_7_5_3_b

end Tao.Analysis1.Chapter07

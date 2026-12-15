import Tao.Analysis1.Chapter07.Ratios
import Tao.Analysis1.Chapter06.RealPowers
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
namespace Tao.Analysis1.Chapter07
open Chapter06 Filter
variable {a : Stream} {x : ℝ}

-- 197:25-37 When the ratios converge, the sandwich forces the same finite limit for the roots.
theorem p197_l25 (m : ℤ) (p : ∀ i, 0 < a i) (h : Approaches (ratios a) x) :
    Approaches (LabelledRoots m a) x := by
  obtain ⟨u,l⟩ := (EqualEnvelopes ..).mp h
  obtain ⟨b,c,d⟩ := lemma_7_5_2 m p
  rw [u] at d
  rw [l] at b
  exact (EqualEnvelopes ..).mpr ⟨le_antisymm d (b.trans c),le_antisymm (c.trans d) b⟩
abbrev RatioLimitDeterminesRoots := @p197_l25

-- 197:26-36 Consecutive positive integers have ratio one plus a vanishing unit fraction.
theorem p197_l26 : Approaches (ratios Chapter06.count) 1 := by
  have t := UnitFractionLimit.const_add 1
  rw [add_zero] at t
  apply t.congr
  intro i
  unfold ratios Chapter06.count unitFrac
  push_cast
  field_simp
  <;> ring
abbrev SuccessiveIntegerRatio := p197_l26

-- 197:24-37 The nth root of n tends to one as n ranges from one upwards.
theorem proposition_7_5_4 :
    Approaches (fun i => ((i:ℝ)+1)^(((i:ℝ)+1)⁻¹)) 1 := by
  have p (i : ℕ) : 0 < Chapter06.count i := by unfold Chapter06.count; positivity
  have t := p197_l25 1 p p197_l26
  unfold LabelledRoots theorem_7_5_1_roots rootTail dropTerms at t
  simpa [LabelledRoots,theorem_7_5_1_roots,rootTail,dropTerms,Chapter06.count,
    fun i : ℕ => abs_of_pos (by positivity : 0 < (i:ℝ)+1)] using t
abbrev NaturalSelfRootLimit := proposition_7_5_4

def weighted (x q : ℝ) (i : ℕ) := ((i:ℝ)+1)^q * x^(i+1)

-- 197:43-47 The roots of n^q times x^n have limit |x|, including at x=0 and negative q.
theorem exercise_7_5_2_roots (x q : ℝ) :
    Approaches (LabelledRoots 1 (weighted x q)) |x| := by
  have t := (proposition_7_5_4.rpow_const (p := q) (Or.inl one_ne_zero)).mul_const |x|
  rw [Real.one_rpow,one_mul] at t
  refine t.congr fun i => ?_
  change (((i:ℝ)+1)^(((i:ℝ)+1)⁻¹))^q * |x| =
    |weighted x q (0+i)| ^ (((i+0+1:ℕ):ℝ)⁻¹)
  rw [zero_add,add_zero,weighted,abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < (i:ℝ)+1) q),
    abs_pow,Real.mul_rpow (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast (abs_nonneg _) (by omega : i+1 ≠ 0)]
  push_cast
  rw [← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),mul_comm _ q]
abbrev WeightedGeometricRootLimit := exercise_7_5_2_roots

-- 197:43-47 For every real q and |x| below one the weighted geometric series converges absolutely and its terms vanish.
theorem exercise_7_5_2 (x q : ℝ) (h : |x| < 1) :
    Absolute (weighted x q) ∧ Approaches (weighted x q) 0 := by
  have u := (p195_l43 1 (exercise_7_5_2_roots x q)).2.1 h
  exact ⟨u,exercise_7_2_3 (proposition_7_2_9 u).choose⟩
abbrev RealPowerWeightedGeometry := exercise_7_5_2

-- 197:57-59 Compare exponents one and two using the rational power-series criterion.
theorem exercise_7_5_3_hint : SeriesDiverges unitFrac ∧ SeriesConverges invSquare := p190_l41
abbrev BoundarySeriesChoices := exercise_7_5_3_hint

-- 197:48-53 The positive harmonic terms have both limiting tests equal to one and their series diverges.
theorem exercise_7_5_3_divergent :
    (∀ i, 0 < unitFrac i) ∧ Approaches (ratios unitFrac) 1 ∧
    Approaches (LabelledRoots 1 unitFrac) 1 ∧ SeriesDiverges unitFrac := by
  have p (i : ℕ) : 0 < unitFrac i := by unfold unitFrac; positivity
  have t : Approaches (ratios unitFrac) 1 := by
    have u := p197_l26.inv₀ one_ne_zero
    rw [inv_one] at u
    refine u.congr fun i => ?_
    simp [ratios,unitFrac,Chapter06.count,div_eq_mul_inv,mul_comm]
  exact ⟨p,t,p197_l25 1 p t,exercise_7_5_3_hint.1⟩
abbrev HarmonicBoundaryData := exercise_7_5_3_divergent

-- 197:53-57 Positive reciprocal squares have the same two limits and their series converges.
theorem exercise_7_5_3_convergent :
    (∀ i, 0 < invSquare i) ∧ Approaches (ratios invSquare) 1 ∧
    Approaches (LabelledRoots 1 invSquare) 1 ∧ SeriesConverges invSquare := by
  have p (i : ℕ) : 0 < invSquare i := by unfold invSquare; positivity
  have t : Approaches (ratios invSquare) 1 := by
    have u := exercise_7_5_3_divergent.2.1.pow 2
    rw [one_pow] at u
    refine u.congr fun i => ?_
    simp only [ratios,unitFrac,invSquare,div_pow,one_pow]
  exact ⟨p,t,p197_l25 1 p t,exercise_7_5_3_hint.2⟩
abbrev SquareBoundaryData := exercise_7_5_3_convergent

def boundaryData (a : Stream) :=
  (∀ i, 0 < a i) ∧ Approaches (ratios a) 1 ∧ Approaches (LabelledRoots 1 a) 1

-- 197:48-59 Both answers occur even with positive terms and all four actual limits.
theorem exercise_7_5_3 :
    ∃ a b : Stream, boundaryData a ∧ boundaryData b ∧ SeriesDiverges a ∧ SeriesConverges b := by
  obtain ⟨p,t,u,d⟩ := exercise_7_5_3_divergent
  obtain ⟨q,v,w,c⟩ := exercise_7_5_3_convergent
  exact ⟨unitFrac,invSquare,⟨p,t,u⟩,⟨q,v,w⟩,d,c⟩
abbrev BothTestsInconclusive := exercise_7_5_3

-- 195:17-17 An upper root limit of one alone cannot decide convergence.
theorem theorem_7_5_1_c :
    ∃ a b, UpperLimit (LabelledRoots 1 a) = 1 ∧ UpperLimit (LabelledRoots 1 b) = 1 ∧
      SeriesDiverges a ∧ Absolute b := by
  obtain ⟨a,b,⟨_,_,u⟩,⟨p,_,v⟩,d,c⟩ := exercise_7_5_3
  exact ⟨a,b,((EqualEnvelopes ..).mp u).1,((EqualEnvelopes ..).mp v).1,d,
    (p187_l11 (a := b) fun i => (p i).le).mpr c⟩
abbrev RootEqualityUndecided := theorem_7_5_1_c

-- 197:22-22 Neither conclusion follows from failure of the strict ratio hypotheses.
theorem corollary_7_5_3_c :
    let undecided := fun a : Stream => (∀ i, a i ≠ 0) ∧
      LowerLimit (ratios (magnitude a)) ≤ 1 ∧ 1 ≤ UpperLimit (ratios (magnitude a))
    ∃ a b, undecided a ∧ undecided b ∧ SeriesDiverges a ∧ Absolute b := by
  intro undecided
  have H (s : Stream) (h : boundaryData s) : undecided s := by
    obtain ⟨p,t,_⟩ := h
    have eq : magnitude s = s := funext fun n => abs_of_pos (p n)
    obtain ⟨u,l⟩ := (EqualEnvelopes ..).mp t
    unfold undecided
    rw [eq]
    exact ⟨fun i => (p i).ne',l.le,u.ge⟩
  obtain ⟨a,b,u,v,d,c⟩ := exercise_7_5_3
  exact ⟨a,b,H a u,H b v,d,(p187_l11 (a := b) fun i => (v.1 i).le).mpr c⟩
abbrev RatioConditionsUndecided := corollary_7_5_3_c

end Tao.Analysis1.Chapter07

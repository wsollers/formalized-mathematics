import Bridger.RealAnalysisConstructive.Chapter02.Exponent
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Algebra.Order.Archimedean

namespace Bridger.RealAnalysisConstructive.Chapter02
noncomputable section
open Set

variable {A B c d x y : ℝ}

lemma extendFraction (a : 1 ≤ A) (u : 0 ≤ x) :
    x*(1-A⁻¹) ≤ A^x-1 ∧ A^x-1 ≤ x*A^x*(A-1) := by
  let F := fun t : ℝ => |t| * (1-A⁻¹)
  let G := fun t : ℝ => A^|t|-1
  let H := fun t : ℝ => |t| * A^|t| * (A-1)
  have h := (Real.continuous_const_rpow (zero_lt_one.trans_le a).ne').comp continuous_abs
  have f : Continuous F := continuous_abs.mul continuous_const
  have g : Continuous G := h.sub continuous_const
  have k : Continuous H := (continuous_abs.mul h).mul continuous_const
  have e : ∀ t : ℝ, F t ≤ G t ∧ G t ≤ H t := by
    intro t
    refine DenseRange.induction_on (e := fun r : ℚ => (r:ℝ)) Rat.denseRange_cast
      (p := fun u => F u ≤ G u ∧ G u ≤ H u) t ?_ ?_
    · exact (isClosed_le f g).inter (isClosed_le g k)
    · intro r
      simpa only [F,G,H,Rat.cast_abs] using fractionBound a |r| (abs_nonneg r)
  simpa only [F,G,H,abs_of_nonneg u] using e x

lemma largeBase (a : 1 ≤ A) (l : c ≤ x) (o : x ≤ y) (h : y ≤ d) :
    lowerExp A c*(y-x) ≤ A^y-A^x ∧ A^y-A^x ≤ upperExp A d*(y-x) := by
  have p := zero_lt_one.trans_le a
  have t := sub_nonneg.mpr o
  obtain ⟨u,v⟩ := extendFraction a t
  have m := (Real.rpow_pos_of_pos p x).le
  have e : A^y = A^x*A^(y-x) := by rw [← Real.rpow_add p]; ring_nf
  constructor
  · apply (mul_le_mul_of_nonneg_right (increasingCoefficients p l).1 t).trans
    unfold lowerExp; rw [e]; linarith [mul_le_mul_of_nonneg_left u m]
  · apply le_trans _ (mul_le_mul_of_nonneg_right (increasingCoefficients p h).2 t)
    unfold upperExp; rw [e]; linarith [mul_le_mul_of_nonneg_left v m]

theorem proposition_2_3_19 (p : 0 < A) (l : c ≤ x) (o : x ≤ y) (h : y ≤ d) :
    lowerExp A c*(y-x) ≤ A^y-A^x ∧ A^y-A^x ≤ upperExp A d*(y-x) := by
  rcases le_total 1 A with a|a
  · exact largeBase a l o h
  · obtain ⟨u,v⟩ := largeBase ((one_le_inv₀ p).mpr a) (neg_le_neg h) (neg_le_neg o) (neg_le_neg l)
    simp only [lowerExp,upperExp,Real.inv_rpow p.le,Real.rpow_neg p.le,inv_inv] at u v
    unfold lowerExp upperExp
    constructor <;> linarith

theorem proposition_2_3_17 (p : 0 < A) (n : 0 ≤ c) (l : c ≤ x) (o : x ≤ y) (h : y ≤ d) :
    lowerExp A c*(y-x) ≤ A^y-A^x ∧ A^y-A^x ≤ upperExp A d*(y-x) :=
  proposition_2_3_19 p l o h

theorem p106_l31 {q u v : ℚ} (l : 0 ≤ x) (r : x ≤ q) (a : (u:ℝ) ≤ x) (b : x ≤ v) :
    ((max 0 u:ℚ):ℝ) ≤ x ∧ x ≤ ((min q v:ℚ):ℝ) ∧ min q v-max 0 u ≤ v-u := by
  rw [Rat.cast_max,Rat.cast_min,Rat.cast_zero]
  exact ⟨max_le l a,le_min r b,sub_le_sub (min_le_right _ _) (le_max_right _ _)⟩

theorem p106_l40_counterexample :
    (0:ℝ) ∈ Icc 0 1 ∧ (0:ℝ) ∈ Icc 0 0 ∧
    (2:ℝ)^((1:ℝ))*(1-2⁻¹)*(0-1) < (2:ℝ)^((0:ℝ))*(1-2⁻¹)*(0-1) := by norm_num

theorem p106_l40_corrected {l u v w : ℝ} (a : 0 ≤ l) (b : l ≤ u)
    (c : 0 ≤ v) (d : v ≤ w) (h : 0 ≤ x) (i : x ≤ y) :
    l*v*x ≤ u*w*y := by
  exact mul_le_mul (mul_le_mul b d c (a.trans b)) i h (mul_nonneg (a.trans b) (c.trans d))

theorem p106_l52_counterexample : ¬ max (0:ℚ) 1 ≤ 0 := by norm_num
theorem p106_l52_corrected {u v w : ℚ} (l : (u:ℝ) ≤ x) (a : (v:ℝ) ≤ x) (b : x ≤ w) :
    u ≤ max u v ∧ ((max u v:ℚ):ℝ) ≤ x ∧ x ≤ w ∧ w-max u v ≤ w-v := by
  rw [Rat.cast_max]
  exact ⟨le_max_left _ _,max_le l a,b,sub_le_sub_left (le_max_right _ _) _⟩

theorem p107_l19_counterexample :
    (1:ℝ) ∈ Icc 1 2 ∧ (1:ℝ) ∈ Icc 1 1 ∧
    ¬ (2:ℝ)^(0:ℝ)*(1-2⁻¹)*(1-2) ≤ (2:ℝ)^(1:ℝ)*(1-2⁻¹)*(1-2) := by norm_num

theorem p107_l19_corrected {r s u v w : ℚ} (a : 1 ≤ A) (l : r ≤ u) (o : u ≤ v)
    (h : s-w ≤ v-u) :
    lowerExp A r*((s:ℝ)-w) ≤ A^(v:ℝ)-A^(u:ℝ) := by
  have p := zero_lt_one.trans_le a
  have t : 0 ≤ lowerExp A r :=
    mul_nonneg (Real.rpow_pos_of_pos p _).le (sub_nonneg.mpr ((inv_le_one₀ p).mpr a))
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast h : (s:ℝ)-w ≤ (v:ℝ)-u) t).trans
    (p104_l03 a (by exact_mod_cast l : (r:ℝ) ≤ u) o le_rfl).1

theorem corollary_2_3_18_1 (a : 1 ≤ A) (u : 0 ≤ c) : 1 ≤ A^c := Real.one_le_rpow a u
theorem corollary_2_3_18_2 (a : 1 ≤ A) (u : c ≤ 0) : A^c ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos a u
theorem corollary_2_3_18_3 (p : 0 ≤ A) (a : A ≤ 1) (u : 0 ≤ c) : A^c ≤ 1 :=
  Real.rpow_le_one p a u
theorem corollary_2_3_18_4_counterexample : ¬ (1:ℝ) ≤ (0:ℝ)^(-1:ℝ) := by norm_num
theorem corollary_2_3_18_4_corrected (p : 0 < A) (a : A ≤ 1) (u : c ≤ 0) : 1 ≤ A^c := by
  simpa using Real.rpow_le_rpow_of_exponent_ge p a u

theorem p107_l57 (l : c ≤ x) (o : x ≤ y) (h : y ≤ d) :
    0 ≤ c ∨ (c ≤ 0 ∧ 0 ≤ x) ∨ (x ≤ 0 ∧ 0 ≤ y) ∨ (y ≤ 0 ∧ 0 ≤ d) ∨ d ≤ 0 := by
  rcases le_total 0 c with a|a
  · exact .inl a
  rcases le_total 0 x with b|b
  · exact .inr (.inl ⟨a,b⟩)
  rcases le_total 0 y with j|j
  · exact .inr (.inr (.inl ⟨b,j⟩))
  exact .inr (.inr (.inr ((le_total 0 d).imp_left (fun t => ⟨j,t⟩))))

theorem lemma_2_3_20_counterexample :
    ¬ lowerExp 2 1 ≤ 1-(2:ℝ)⁻¹ ∧ ¬ (2:ℝ)-1 ≤ upperExp 2 (-1) := by
  norm_num [lowerExp,upperExp]

theorem lemma_2_3_20_corrected (p : 0 < A) (l : c ≤ 0) (h : 0 ≤ d) :
    lowerExp A c ≤ 1-A⁻¹ ∧ A-1 ≤ upperExp A d := by
  simpa [lowerExp,upperExp] using And.intro (increasingCoefficients p l).1
    (increasingCoefficients p h).2

theorem p108_l10 (p : 0 < A) (l : c ≤ x) (u : x ≤ 0) (v : 0 ≤ y) (h : y ≤ d) :
    (lowerExp A c*y ≤ A^y-1 ∧ A^y-1 ≤ upperExp A d*y) ∧
    (lowerExp A c*(-x) ≤ 1-A^x ∧ 1-A^x ≤ upperExp A d*(-x)) := by
  constructor
  · simpa using proposition_2_3_19 p (l.trans u) v h
  · simpa using proposition_2_3_19 p l u (v.trans h)

theorem p107_l60 (p : 0 < A) (l : c ≤ 0) (u : 0 ≤ x) (o : x ≤ y) (h : y ≤ d) :
    lowerExp A c*(y-x) ≤ A^y-A^x ∧ A^y-A^x ≤ upperExp A d*(y-x) := by
  obtain ⟨i,j⟩ := proposition_2_3_17 p le_rfl u o h
  exact ⟨(mul_le_mul_of_nonneg_right (increasingCoefficients p l).1 (sub_nonneg.mpr o)).trans i,j⟩

theorem p107_l61 (p : 0 < A) (l : c ≤ x) (u : x ≤ 0) (v : 0 ≤ y) (h : y ≤ d) :
    lowerExp A c*(y-x) ≤ A^y-A^x ∧ A^y-A^x ≤ upperExp A d*(y-x) := by
  obtain ⟨⟨i,j⟩,k,m⟩ := p108_l10 p l u v h
  constructor <;> linarith

theorem p107_l62 (p : 0 < A) (l : c ≤ x) (o : x ≤ y) (u : y ≤ 0) (v : 0 ≤ d) :
    lowerExp A c*(y-x) ≤ A^y-A^x ∧ A^y-A^x ≤ upperExp A d*(y-x) := by
  obtain ⟨i,j⟩ := p107_l60 (inv_pos.mpr p) (neg_nonpos.mpr v) (neg_nonneg.mpr u)
    (neg_le_neg o) (neg_le_neg l)
  simp only [lowerExp,upperExp,Real.inv_rpow p.le,Real.rpow_neg p.le,inv_inv] at i j
  unfold lowerExp upperExp
  constructor <;> linarith

theorem p107_l63 (p : 0 < A) (l : c ≤ x) (o : x ≤ y) (h : y ≤ d) (u : d ≤ 0) :
    lowerExp A c*(y-x) ≤ A^y-A^x ∧ A^y-A^x ≤ upperExp A d*(y-x) := by
  obtain ⟨i,j⟩ := proposition_2_3_17 (inv_pos.mpr p) (neg_nonneg.mpr u)
    (neg_le_neg h) (neg_le_neg o) (neg_le_neg l)
  simp only [lowerExp,upperExp,Real.inv_rpow p.le,Real.rpow_neg p.le,inv_inv] at i j
  unfold lowerExp upperExp
  constructor <;> linarith

theorem corollary_2_3_21_1 (a : 1 < A) (o : x < y) : A^x < A^y := Real.rpow_lt_rpow_of_exponent_lt a o
theorem corollary_2_3_21_2 (a : 1 ≤ A) (o : x ≤ y) : A^x ≤ A^y := Real.rpow_le_rpow_of_exponent_le a o
theorem corollary_2_3_21_3 (p : 0 < A) (a : A < 1) (o : x < y) : A^y < A^x :=
  Real.rpow_lt_rpow_of_exponent_gt p a o
theorem corollary_2_3_21_4 (p : 0 < A) (a : A ≤ 1) (o : x ≤ y) : A^y ≤ A^x :=
  Real.rpow_le_rpow_of_exponent_ge p a o
theorem corollary_2_3_21_5 (x y : ℝ) : (1:ℝ)^x = 1 ∧ (1:ℝ)^y = 1 := by simp
theorem corollary_2_3_22_1 (p : 0 < A) (a : A < B) (o : 0 < x) : A^x < B^x :=
  Real.rpow_lt_rpow p.le a o
theorem corollary_2_3_22_2 (p : 0 < A) (a : A < B) (o : 0 ≤ x) : A^x ≤ B^x :=
  Real.rpow_le_rpow p.le a.le o
theorem corollary_2_3_22_3 (p : 0 < A) (a : A < B) (o : x < 0) : B^x < A^x :=
  Real.rpow_lt_rpow_of_neg p a o
theorem corollary_2_3_22_4 (p : 0 < A) (a : A < B) (o : x ≤ 0) : B^x ≤ A^x :=
  Real.rpow_le_rpow_of_nonpos p a.le o
theorem corollary_2_3_22_5 (A B : ℝ) : A^(0:ℝ) = 1 ∧ B^(0:ℝ) = 1 := by simp

abbrev NonnegativeRange := @proposition_2_3_17
abbrev ClipToPositive := @p106_l31
abbrev NegativeCorner := @p106_l40_counterexample
abbrev PositiveProductCorner := @p106_l40_corrected
abbrev LargerLeftEnd := @p106_l52_counterexample
abbrev RefinedLeftEnd := @p106_l52_corrected
abbrev ReversedFirstStep := @p107_l19_counterexample
abbrev OrderedExhaustion := @p107_l19_corrected
abbrev LargePositive := @corollary_2_3_18_1
abbrev LargeNegative := @corollary_2_3_18_2
abbrev SmallPositive := @corollary_2_3_18_3
abbrev ZeroReciprocalPower := @corollary_2_3_18_4_counterexample
abbrev SmallNegative := @corollary_2_3_18_4_corrected
abbrev RealExponentialBounds := @proposition_2_3_19
abbrev FivePositions := @p107_l57
abbrev ExtendLeftPastZero := @p107_l60
abbrev AddAcrossZero := @p107_l61
abbrev ExtendRightPastZero := @p107_l62
abbrev ReflectNegativeRange := @p107_l63
abbrev WrongEndpointSigns := @lemma_2_3_20_counterexample
abbrev CompareAtZero := @lemma_2_3_20_corrected
abbrev SplitAtZero := @p108_l10
abbrev StrictExponentGrowth := @corollary_2_3_21_1
abbrev WeakExponentGrowth := @corollary_2_3_21_2
abbrev StrictExponentDecay := @corollary_2_3_21_3
abbrev WeakExponentDecay := @corollary_2_3_21_4
abbrev UnitExponentials := @corollary_2_3_21_5
abbrev StrictBaseGrowth := @corollary_2_3_22_1
abbrev WeakBaseGrowth := @corollary_2_3_22_2
abbrev StrictBaseDecay := @corollary_2_3_22_3
abbrev WeakBaseDecay := @corollary_2_3_22_4
abbrev EqualZerothPowers := @corollary_2_3_22_5

end
end Bridger.RealAnalysisConstructive.Chapter02

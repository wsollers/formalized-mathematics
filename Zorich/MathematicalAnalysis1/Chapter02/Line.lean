import Zorich.MathematicalAnalysis1.Chapter02.Archimedes
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.Rat

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set Filter Topology

-- 75:44-76:7 definition CoordinateAxis | An oriented real affine line, with the origin chosen as offset.
def p075_l44 (o u : ℝ) (hu : u ≠ 0) : ℝ ≃ ℝ where
  toFun x := (x-o)/u
  invFun t := o+t*u
  left_inv x := by field_simp <;> ring
  right_inv t := by field_simp <;> ring

-- 76:8-17 claim CalibratedLine | Translation, origin and unit fix affine coordinates; positive coordinate direction points right.
theorem p076_l08 (o u : ℝ) (hu : u ≠ 0) :
    (∀ x t, p075_l44 o u hu (x+t) = p075_l44 o u hu x + t/u) ∧
    p075_l44 o u hu o = 0 ∧ p075_l44 o u hu (o+u) = 1 ∧
    (∀ a b : ℝ, a*o+b = 0 → a*(o+u)+b = 1 → ∀ x, a*x+b = p075_l44 o u hu x) ∧
    (0 : ℝ) < 1 := by
  simp only [p075_l44, Equiv.coe_fn_mk]
  refine ⟨fun x t => by ring, by simp, by simp [hu], ?_,zero_lt_one⟩
  intro a b h k x
  rw [eq_div_iff hu]
  linear_combination (x-o)*k + (o+u-x)*h

-- 76:8-13 counterexample TranslationAlone | A rational-linear shear fixes every rational, commutes with translations up to a constant, and moves the square root of two.
theorem p076_l11_obstruction :
    ∃ f : ℝ → ℝ, Function.Bijective f ∧ f 0 = 0 ∧ f 1 = 1 ∧
      (∀ x t, f (x+t) = f x+f t) ∧ f (√2) ≠ √2 := by
  let U := (Algebra.linearMap ℚ ℝ).range
  have e : √2 ∉ U := by
    rintro ⟨q,h⟩
    exact irrational_sqrt_two.ne_rat q (by simpa using h.symm)
  obtain ⟨g,t,h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem e (by infer_instance)
  have zero (q : ℚ) : g (q : ℝ) = 0 := by
    have k : g (q : ℝ) ∈ U.map g := ⟨_,⟨q,by simp⟩,rfl⟩
    simpa [h] using k
  let f (x : ℝ) := x + (g x : ℝ)
  let r (x : ℝ) := x - (g x : ℝ)
  have i : Function.LeftInverse r f := fun x => by simp [f,r,zero]
  have j : Function.RightInverse r f := fun x => by simp [f,r,zero]
  exact ⟨f,⟨i.injective,j.surjective⟩,by simp [f],by simpa [f] using zero 1,
    by intro x y; simp [f]; ring,by simpa [f] using t⟩

-- 76:8-17 claim OrderedCalibration | An order-preserving additive coordinate rule fixing one is forced first on rationals, then everywhere.
theorem p076_l11_corrected (f : ℝ →+ ℝ) (k : Monotone f) (h : f 1 = 1) :
    ∀ x : ℝ, f x = x := by
  have t (q : ℚ) : f (q : ℝ) = q := by
    simpa [h,smul_eq_mul] using map_ratCast_smul f ℝ ℝ q (1 : ℝ)
  intro x
  rcases lt_trichotomy (f x) x with e|e|e
  · obtain ⟨q,a,b⟩ := exists_rat_btwn e
    exact (a.not_ge (by simpa [t] using k b.le)).elim
  · exact e
  · obtain ⟨q,a,b⟩ := exists_rat_btwn e
    exact (b.not_ge (by simpa [t] using k a.le)).elim

-- 76:18-24 claim IntegerTranslations | Unit translations in both directions enumerate the integral coordinates.
theorem p076_l18 (n : ℤ) :
    (((n+1 : ℤ) : ℝ) = n+1) ∧ (((n-1 : ℤ) : ℝ) = n-1) := by simp

-- 76:25-31 claim ThalesSubdivision | n equal pieces solve the unit subdivision equation; m pieces give m/n.
theorem p076_l25 (m : ℤ) (n : ℕ) (hn : 0 < n) (x : ℝ) :
    ((n : ℝ)*x = 1 ↔ x = 1/n) ∧ (m : ℝ)*(1/n) = m/n := by
  rw [eq_div_iff (by positivity),mul_comm (n : ℝ)]
  simp [div_eq_mul_inv]

-- 76:32-49 claim RationalCut | A cut through any point has matching extremal bounds and a unique separator.
theorem p076_l32 (x : ℝ) :
    let X := {r : ℝ | r ∈ range (Rat.cast : ℚ → ℝ) ∧ r ≤ x}
    let Y := {r : ℝ | r ∈ range (Rat.cast : ℚ → ℝ) ∧ x < r}
    X.Nonempty ∧ Y.Nonempty ∧ X ∪ Y = range (Rat.cast : ℚ → ℝ) ∧
    IsLUB X x ∧ IsGLB Y x ∧ ∀ c ∈ upperBounds X, c ∈ lowerBounds Y → c = x := by
  intro X Y
  have l : IsLUB X x := by
    refine (p065_l40_corrected _ _).mpr ⟨fun _ h => h.2,fun a ha => ?_⟩
    obtain ⟨r,h,k⟩ := exists_rat_btwn ha
    exact ⟨r,⟨⟨r,rfl⟩,k.le⟩,h⟩
  have u : IsGLB Y x := by
    refine (p066_l09_corrected _ _).mpr ⟨fun _ h => h.2.le,fun a ha => ?_⟩
    obtain ⟨r,h,k⟩ := exists_rat_btwn ha
    exact ⟨r,⟨⟨r,rfl⟩,h⟩,k⟩
  obtain ⟨a,ha,_⟩ := l.exists_between (show x-1 < x by linarith)
  obtain ⟨b,hb,_⟩ := u.exists_between (show x < x+1 by linarith)
  refine ⟨⟨a,ha⟩,⟨b,hb⟩,?_,l,u,fun _ h k => le_antisymm (u.2 k) (l.2 h)⟩
  ext r
  simp [X,Y,← and_or_left,le_or_gt r x]

-- 77:9-18 definition NumericalIntervals | The four endpoint conventions with endpoints and length.
abbrev definition_2_2_6 (a b : ℝ) := (Ioo a b,Icc a b,Ioc a b,Ico a b,a,b,b-a)

-- 77:19-28 definition UnboundedIntervals | Four rays and the line; infinite bound notation means lack of a real bound.
abbrev p077_l19 (a b : ℝ) (S : Set ℝ) :=
  (Ioi a,Iio b,Ici a,Iic b,(univ : Set ℝ),¬ BddAbove S,¬ BddBelow S)

-- 77:29-30 definition IntervalNeighborhood | Here a neighborhood itself must be an open interval.
def definition_2_2_7 (x : ℝ) (S : Set ℝ) := ∃ a b, S = Ioo a b ∧ a < x ∧ x < b

-- 77:31-32 claim DeltaNeighborhood | The symmetric interval is a ball, of length twice its positive radius.
theorem p077_l31 (x δ : ℝ) (h : 0 < δ) :
    definition_2_2_7 x (Metric.ball x δ) ∧ (x+δ)-(x-δ) = 2*δ :=
  ⟨⟨_,_,Real.ball_eq_Ioo x δ,by linarith,by linarith⟩,by ring⟩

-- 77:33-48 definition ModulusCases | Absolute value by sign and length between unordered endpoints.
theorem p077_l33 (x y : ℝ) :
    (0 < x → |x| = x) ∧ (x = 0 → |x| = 0) ∧ (x < 0 → |x| = -x) ∧
    max x y - min x y = |x-y| := by
  refine ⟨abs_of_pos, fun h => by simp [h], abs_of_neg, ?_⟩
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]

-- 78:4-4 definition RealDistance | The real metric is absolute difference.
theorem definition_2_2_8 (x y : ℝ) : dist x y = |x-y| := Real.dist_eq _ _

-- 78:5-8 claim MetricLaws | Nonnegativity, separation, symmetry and the three-point inequality.
theorem p078_l05 (x y z : ℝ) : 0 ≤ dist x y ∧ (dist x y = 0 ↔ x = y) ∧
    dist x y = dist y x ∧ dist x y ≤ dist x z + dist z y :=
  ⟨dist_nonneg,dist_eq_zero,dist_comm _ _,dist_triangle _ _ _⟩

-- 78:9-21 claim TriangleEquality | Equality means common weak sign, including zero.
theorem p078_l09_corrected (x y : ℝ) : |x+y| ≤ |x|+|y| ∧
    (|x+y| = |x|+|y| ↔ (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) := by
  refine ⟨abs_add_le _ _,?_⟩
  constructor
  · intro h
    rcases le_total 0 (x+y) with k|k
    · rw [abs_of_nonneg k] at h
      left
      constructor <;> linarith [neg_le_abs x,neg_le_abs y,le_abs_self x,le_abs_self y]
    · rw [abs_of_nonpos k] at h
      right
      constructor <;> linarith [neg_le_abs x,neg_le_abs y,le_abs_self x,le_abs_self y]
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · rw [abs_of_nonneg (add_nonneg a b),abs_of_nonneg a,abs_of_nonneg b]
    · rw [abs_of_nonpos (add_nonpos a b),abs_of_nonpos a,abs_of_nonpos b]
      ring

-- 78:12-14 counterexample ZeroSummand | One and zero give equality without strict common sign.
theorem p078_l09_obstruction : |(1 : ℝ)+0| = |1|+|0| ∧
    ¬ ((0 : ℝ) < 1 ∧ (0 : ℝ) < 0 ∨ (1 : ℝ) < 0 ∧ (0 : ℝ) < 0) := by norm_num

-- 78:23-26 claim FiniteTriangleEquality | Equality for a finite sum precisely when all terms have a common weak sign.
theorem p078_l23 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| ∧
    (|∑ i ∈ s, f i| = ∑ i ∈ s, |f i| ↔
      (∀ i ∈ s, 0 ≤ f i) ∨ (∀ i ∈ s, f i ≤ 0)) := by
  have aux (g : ι → ℝ) : (∑ i ∈ s, g i) = ∑ i ∈ s, |g i| ↔ ∀ i ∈ s, 0 ≤ g i := by
    rw [Finset.sum_eq_sum_iff_of_le (fun i _ => le_abs_self (g i))]
    exact forall_congr' fun i => forall_congr' fun _ => eq_comm.trans abs_eq_self
  refine ⟨Finset.abs_sum_le_sum_abs _ _,?_⟩
  constructor
  · intro e
    rcases le_total 0 (∑ i ∈ s, f i) with h|h
    · left; exact (aux f).mp ((abs_of_nonneg h).symm.trans e)
    · right
      have a := aux (fun i => -f i)
      rw [abs_of_nonpos h] at e
      simpa using a.mp (by simpa using e)
  · rintro (h|h)
    · rw [abs_of_nonneg (Finset.sum_nonneg h), (aux f).mpr h]
    · rw [abs_of_nonpos (Finset.sum_nonpos h)]
      simpa using (aux (fun i => -f i)).mpr (by simpa using h)

-- 78:27-32 claim CenterDistance | Midpoint distances and the strict radius test.
theorem p078_l27 (a b x δ : ℝ) :
    dist ((a+b)/2) a = dist ((a+b)/2) b ∧ ((x-δ)+(x+δ))/2 = x ∧
    (a ∈ Ioo (x-δ) (x+δ) ↔ dist a x < δ) := by
  refine ⟨?_,by ring,by rw [← Real.ball_eq_Ioo]; exact Metric.mem_ball⟩
  rw [Real.dist_eq,Real.dist_eq,show (a+b)/2-a = -((a+b)/2-b) by ring,abs_neg]

-- 78:34-79:17 example RationalMeasurements | Two distinct rational approximation sequences for the same real number.
theorem p079_l04 (x : ℝ) : ∃ u v : ℕ → ℚ, u ≠ v ∧
    Tendsto (fun i => (u i : ℝ)) atTop (𝓝 x) ∧ Tendsto (fun i => (v i : ℝ)) atTop (𝓝 x) := by
  obtain ⟨u,_,hu,h⟩ := Real.exists_seq_rat_strictMono_tendsto x
  obtain ⟨v,_,hv,k⟩ := Real.exists_seq_rat_strictAnti_tendsto x
  exact ⟨u,v,fun e => by subst v; exact (hu 0).not_ge (hv 0).le,h,k⟩

-- 79:18-35 claim ApproximationModel | Addition and multiplication on representatives; convergence criterion and a divergent sequence.
theorem p079_l18 (u v : ℕ → ℝ) (x y : ℝ) (h : Tendsto u atTop (𝓝 x))
    (k : Tendsto v atTop (𝓝 y)) :
    Tendsto (u+v) atTop (𝓝 (x+y)) ∧ Tendsto (u*v) atTop (𝓝 (x*y)) ∧
    (∀ w : ℕ → ℝ, CauchySeq w ↔ ∃ z, Tendsto w atTop (𝓝 z)) ∧
    ¬ ∃ z : ℝ, Tendsto (fun n : ℕ => (n : ℝ)) atTop (𝓝 z) := by
  refine ⟨h.add k,h.mul k,fun _ => ⟨cauchySeq_tendsto_of_complete, fun ⟨_, hz⟩ => hz.cauchySeq⟩,?_⟩
  rintro ⟨z,hz⟩
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop z hz

-- 79:42-45 definition MeasurementSequence | Positive measurement indices.
abbrev p079_l42 := {n : ℕ // 0 < n} → ℝ

abbrev CoordinateAxis := @p075_l44
abbrev CalibratedLine := @p076_l08
abbrev TranslationAlone := @p076_l11_obstruction
abbrev OrderedCalibration := @p076_l11_corrected
abbrev IntegerTranslations := @p076_l18
abbrev ThalesSubdivision := @p076_l25
abbrev RationalCut := @p076_l32
abbrev NumericalIntervals := @definition_2_2_6
abbrev UnboundedIntervals := @p077_l19
abbrev IntervalNeighborhood := @definition_2_2_7
abbrev DeltaNeighborhood := @p077_l31
abbrev ModulusCases := @p077_l33
abbrev RealDistance := @definition_2_2_8
abbrev MetricLaws := @p078_l05
abbrev TriangleEquality := @p078_l09_corrected
abbrev ZeroSummand := @p078_l09_obstruction
abbrev FiniteTriangleEquality := @p078_l23
abbrev CenterDistance := @p078_l27
abbrev RationalMeasurements := @p079_l04
abbrev ApproximationModel := @p079_l18
abbrev MeasurementSequence := @p079_l42

end
end Zorich.MathematicalAnalysis1.Chapter02

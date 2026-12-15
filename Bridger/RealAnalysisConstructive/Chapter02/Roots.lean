import Bridger.RealAnalysisConstructive.Chapter02.Singular
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Bridger.RealAnalysisConstructive.Chapter02
noncomputable section
open Set

variable {A B C D x y : ℝ} {n : ℕ}

theorem lemma_2_2_5 (x y : ℝ) (n : ℕ) :
    y^n-x^n = (∑ i ∈ Finset.range n, y^i*x^(n-1-i))*(y-x) :=
  (geom_sum₂_mul y x n).symm

def slope (n : ℕ) (x : ℝ) := n*x^(n-1)

lemma slopeSum (x : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, x^i*x^(n-1-i)) = slope n x := by
  calc
    _ = ∑ _i ∈ Finset.range n, x^(n-1) := by
      apply Finset.sum_congr rfl
      intro i t; have := Finset.mem_range.mp t
      rw [← pow_add,show i+(n-1-i)=n-1 by omega]
    _ = _ := by simp [slope]

theorem corollary_2_2_6 (n : ℕ) (a : 0 ≤ A) (l : A ≤ x) (o : x ≤ y) (r : y ≤ B) :
    slope n A*(y-x) ≤ y^n-x^n ∧ y^n-x^n ≤ slope n B*(y-x) := by
  rw [lemma_2_2_5,← slopeSum,← slopeSum]
  have u := a.trans l
  have v := u.trans o
  constructor <;> apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr o) <;>
    apply Finset.sum_le_sum <;> intro i hi
  · exact mul_le_mul (pow_le_pow_left₀ a (l.trans o) i) (pow_le_pow_left₀ a l _) (by positivity) (by positivity)
  · exact mul_le_mul (pow_le_pow_left₀ v r i) (pow_le_pow_left₀ u (o.trans r) _) (by positivity)
      (pow_nonneg (v.trans r) _)

lemma slopePos (p : 0 < n) (a : 0 < A) : 0 < slope n A := by unfold slope; positivity

theorem exercise_2_2_3 (p : 0 < n) (a : 0 < A) (o : A ≤ B) :
    Bi (fun x => x^n) A B (slope n A) (slope n B) := by
  apply of_bounds (slopePos p a)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le o _) (Nat.cast_nonneg n)
  · exact fun _ _ => corollary_2_2_6 n a.le

theorem p097_l42 (p : 0 < n) (a : 0 < C) (o : C ≤ D) :
    0 < min C 1 ∧ min C 1 ^ n ≤ C ∧ D ≤ max D 1 ^ n := by
  have h := lt_min a one_pos
  exact ⟨h,(pow_le_of_le_one h.le (min_le_right _ _) p.ne').trans (min_le_left _ _),
    (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) p.ne')⟩

theorem exercise_2_2_5 (p : 0 < n) (a : 0 < C) (o : C ≤ D) :
    ∃ g, SectionOn (fun x => x^n) g (min C 1) (max D 1) C D ∧
      Bi g C D (slope n (max D 1))⁻¹ (slope n (min C 1))⁻¹ := by
  obtain ⟨u,v,w⟩ := p097_l42 p a o
  have d : min C 1 ≤ max D 1 := (min_le_left _ _).trans (o.trans (le_max_left _ _))
  have h := exercise_2_2_3 p u d
  obtain ⟨g,s,_⟩ := theorem_2_2_1 d h
  have sub := Icc_subset_Icc v w
  have r : SectionOn (fun x => x^n) g (min C 1) (max D 1) C D :=
    ⟨fun _ t => s.1 (sub t),fun _ t => s.2 (sub t)⟩
  exact ⟨g,r,inverseBounds h r⟩

theorem exercise_2_2_4 (p : 0 < n) (a : 0 < C) : ∃ x : ℝ, 0 < x ∧ x^n = C := by
  obtain ⟨g,s,_⟩ := exercise_2_2_5 p a le_rfl
  have t : C ∈ Icc C C := ⟨le_rfl,le_rfl⟩
  exact ⟨g C,(lt_min a one_pos).trans_le (s.1 t).1,s.2 t⟩

theorem exercise_2_2_1 (a : 0 < C) :
    (∃ x : ℝ, 0 < x ∧ x^2 = C) ∧ ∃ y : ℝ, 0 < y ∧ y^3 = C :=
  ⟨exercise_2_2_4 (by decide) a,exercise_2_2_4 (by decide) a⟩

def root (n : ℕ) (z : ℝ) := z ^ (n⁻¹ : ℝ)

theorem rootBridge (p : 0 < n) (a : 0 ≤ x) (e : x^n = C) : x = root n C := by
  have c : 0 ≤ C := by rw [← e]; exact pow_nonneg a n
  have h : root n C ^ n = C := Real.rpow_inv_natCast_pow c p.ne'
  have b : 0 ≤ root n C := Real.rpow_nonneg c _
  rcases lt_trichotomy x (root n C) with u|u|u
  · exact False.elim ((pow_lt_pow_left₀ u a p.ne').ne (e.trans h.symm))
  · exact u
  · exact False.elim ((pow_lt_pow_left₀ u b p.ne').ne (h.trans e.symm))

lemma rootSlope (p : 0 < n) (a : 0 < C) (o : C ≤ D) :
    Bi (root n) C D (slope n (max D 1))⁻¹ (slope n (min C 1))⁻¹ := by
  obtain ⟨g,s,h⟩ := exercise_2_2_5 p a o
  have e {x : ℝ} (i : x ∈ Icc C D) : g x = root n x :=
    rootBridge p ((lt_min a one_pos).le.trans (s.1 i).1) (s.2 i)
  apply of_bounds h.pos h.ord
  intro x y l t r
  rw [← e (show x ∈ Icc C D from ⟨l,t.trans r⟩),← e (show y ∈ Icc C D from ⟨l.trans t,r⟩)]
  exact ⟨h.lo l t r,h.hi l t r⟩

theorem exercise_2_2_2 (a : 0 < C) (o : C ≤ D) :
    Bi Real.sqrt C D (2*max D 1)⁻¹ (2*min C 1)⁻¹ ∧
    Bi (root 3) C D (3*max D 1^2)⁻¹ (3*min C 1^2)⁻¹ := by
  have h : Real.sqrt = root 2 := by funext x; simp [Real.sqrt_eq_rpow,root,one_div]
  rw [h]; constructor
  · simpa [slope] using rootSlope (by decide : 0 < 2) a o
  · simpa [slope] using rootSlope (by decide : 0 < 3) a o

lemma positivePower (p : 0 < n) (B : ℝ) : PosSide (fun x => x^n) B :=
  fun _ a o => ⟨_,slopePos p a,(exercise_2_2_3 p a o).lo⟩

theorem exercise_2_2_6_even (p : 0 < n) (b : 0 < B) :
    ∃ g, SectionOn (fun x => x^n) g 0 B 0 (B^n) ∧
      ∀ P, 0 < P → P ≤ B^n → twoSided g P (B^n) :=
  theorem_2_2_7 b.le (zero_pow p.ne') (pow_pos b n) (positivePower p B)
    (slopePos p b) (fun _ _ l o r => (corollary_2_2_6 n le_rfl l o r).2)

lemma signedPowerUpper (n : ℕ) (a : 0 ≤ B) :
    Upper (fun x => x^n) (-B) B (slope n B) := by
  intro x y l t r
  rw [lemma_2_2_5,← slopeSum]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr t)
  apply Finset.sum_le_sum
  intro i _
  apply (le_abs_self _).trans
  rw [abs_mul,abs_pow,abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr ⟨l.trans t,r⟩) _)
    (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨l,t.trans r⟩) _) (by positivity) (by positivity)

theorem exercise_2_2_6_odd (p : 0 < n) (o : Odd n) (b : 0 < B) :
    ∃ g, SectionOn (fun x => x^n) g (-B) B (-(B^n)) (B^n) ∧
      (∀ P, 0 < P → P ≤ B^n → twoSided g P (B^n)) ∧
      (∀ Q, -(B^n) ≤ Q → Q < 0 → twoSided g (-(B^n)) Q) := by
  have neg : NegSide (fun x => x^n) (-B) := by
    intro F l r
    have h := exercise_2_2_3 p (neg_pos.mpr r) (show -F ≤ B by linarith)
    refine ⟨_,h.pos,?_⟩
    intro x y a t c
    have w := h.lo (neg_le_neg c) (neg_le_neg t) (show -x ≤ B by linarith)
    rw [o.neg_pow,o.neg_pow] at w; linarith
  have z : (0:ℝ)^n = 0 := zero_pow p.ne'
  have h := theorem_2_2_8_corrected (f := fun x : ℝ => x^n) (neg_lt_zero.mpr b) b z neg (positivePower p B)
    (slopePos p b) (signedPowerUpper n b.le) (fun x _ => ⟨fun t => by
      simpa only [z] using (o.strictMono_pow.monotone t),
      fun t => pow_nonneg t _⟩)
  rwa [o.neg_pow] at h

def signedRoot (n : ℕ) (z : ℝ) := root n (max z 0) - root n (max (-z) 0)

theorem definition_2_2_9 (p : 0 < n) (o : Odd n) (z : ℝ) :
    signedRoot n z ^ n = z ∧ signedRoot n (z^n) = z := by
  have e (x : ℝ) : signedRoot n x ^ n = x := by
    have r : root n 0 = 0 := (rootBridge p le_rfl (zero_pow p.ne' : (0:ℝ)^n = 0)).symm
    unfold signedRoot
    rcases le_total 0 x with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),r,sub_zero]
      exact Real.rpow_inv_natCast_pow h p.ne'
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),r,zero_sub,o.neg_pow]
      exact neg_eq_iff_eq_neg.mpr (Real.rpow_inv_natCast_pow (neg_nonneg.mpr h) p.ne')
  exact ⟨e z,o.strictMono_pow.injective (e (z^n))⟩

theorem p097_l27 (p : 0 < n) (z : ℝ) :
    (0 ≤ z → root n z ^ n = z ∧ root n (z^n) = z) ∧
    (Even n → z < 0 → ¬ ∃ x : ℝ, x^n = z) := by
  refine ⟨fun h => ⟨Real.rpow_inv_natCast_pow h p.ne',(rootBridge p h rfl).symm⟩,?_⟩
  rintro e h ⟨x,rfl⟩; exact h.not_ge (e.pow_nonneg x)

theorem p096_l38 (o : A < B) {f : ℝ → ℝ} (l : leftLip f A B) : ¬ Upper f A B 0 := by
  intro k
  obtain ⟨L,p,h⟩ := l
  linarith [k le_rfl o.le le_rfl,h le_rfl o.le le_rfl,mul_pos p (sub_pos.mpr o)]

theorem p096_l41_counterexample : rightLip Real.sqrt 0 0 := by
  refine ⟨1,one_pos,?_⟩
  intro x y a t b
  rw [show x = y by linarith]; simp

theorem p096_l47 (b : 0 < B) {K : ℝ} (k : 0 < K) :
    ∃ y ∈ Ioc (0:ℝ) B, K < Real.sqrt y/y := by
  obtain ⟨x,p,t,m,_⟩ := tiny (Real.sqrt_pos.2 b) (inv_pos.mpr k)
  refine ⟨x^2,⟨by positivity,(sq_le_sq₀ p.le (Real.sqrt_nonneg B)).mpr t |>.trans_eq (Real.sq_sqrt b.le)⟩,?_⟩
  rw [Real.sqrt_sq p.le,lt_div_iff₀ (by positivity)]
  rw [← one_div] at m
  have q := (lt_div_iff₀ k).mp m
  nlinarith [mul_lt_mul_of_pos_right q p]

theorem p096_l41_corrected (b : 0 < B) : ¬ rightLip Real.sqrt 0 B := by
  rintro ⟨K,k,h⟩
  obtain ⟨y,⟨u,r⟩,q⟩ := p096_l47 b k
  exact ((lt_div_iff₀ u).mp q).not_ge (by simpa using h le_rfl u.le r)

abbrev FactorPowers := @lemma_2_2_5
abbrev PowerSecants := @corollary_2_2_6
abbrev ZeroUpperObstruction := @p096_l38
abbrev SquareRootSecants := @p096_l47
abbrev SingletonRootBound := @p096_l41_counterexample
abbrev NoRootBound := @p096_l41_corrected
abbrev NonnegativeRoot := @p097_l27
abbrev OddRootInverse := @definition_2_2_9
abbrev RootInterpretation := @rootBridge
abbrev RootEndpoints := @p097_l42
abbrev TwoPositiveRoots := @exercise_2_2_1
abbrev SquareCubeRootSlopes := @exercise_2_2_2
abbrev PowerCertificate := @exercise_2_2_3
abbrev PositiveRoot := @exercise_2_2_4
abbrev PositiveRootInterval := @exercise_2_2_5
abbrev IncludeZero := @exercise_2_2_6_even
abbrev CrossZero := @exercise_2_2_6_odd

end
end Bridger.RealAnalysisConstructive.Chapter02

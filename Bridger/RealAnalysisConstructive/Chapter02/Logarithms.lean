import Bridger.RealAnalysisConstructive.Chapter02.ExpBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Bridger.RealAnalysisConstructive.Chapter02
noncomputable section
open Set

variable {A B C D c d z w α : ℝ}

theorem p109_l19 (p : 0 < A) (c : ℝ) : lowerExp A c = A^(c-1)*(A-1) := by
  rw [lowerExp,Real.rpow_sub_one p.ne']; field_simp <;> ring

lemma orderedExp (p : 0 < A) (o : c ≤ d) : lowerExp A c ≤ upperExp A d := by
  apply le_trans _ (increasingCoefficients p o).2
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos p c).le
  have h : (1-A⁻¹)*A ≤ (A-1)*A := by
    rw [sub_mul,inv_mul_cancel₀ p.ne']; nlinarith [sq_nonneg (A-1)]
  exact le_of_mul_le_mul_right h p

lemma expCertificate (a : 1 < A) (o : c ≤ d) :
    Bi (fun x : ℝ => A^x) c d (lowerExp A c) (upperExp A d) := by
  have p := zero_lt_one.trans a
  exact of_bounds (mul_pos (Real.rpow_pos_of_pos p c) (sub_pos.mpr ((inv_lt_one₀ p).mpr a)))
    (orderedExp p o) (fun _ _ => proposition_2_3_19 p)

theorem definition_2_3_23 (p : 0 < A) (a : A ≠ 1) :
    (∀ z : ℝ, 0 < z → A^Real.logb A z = z) ∧ (∀ x : ℝ, Real.logb A (A^x) = x) :=
  ⟨fun _ h => Real.rpow_logb p a h,fun _ => Real.logb_rpow p a⟩

theorem p109_l26 (a : 1 < A) (o : c ≤ d) :
    ∃ g, SectionOn (fun x : ℝ => A^x) g c d (A^c) (A^d) ∧
      EqOn g (Real.logb A) (Icc (A^c) (A^d)) ∧
      Bi (Real.logb A) (A^c) (A^d) (upperExp A d)⁻¹ (lowerExp A c)⁻¹ := by
  obtain ⟨g,s,h⟩ := theorem_2_2_1 o (expCertificate a o)
  have e : EqOn g (Real.logb A) (Icc (A^c) (A^d)) := by
    intro z t
    exact (Real.logb_rpow (x := g z) (zero_lt_one.trans a) a.ne').symm.trans
      (congrArg (Real.logb A) (s.2 t))
  refine ⟨g,s,e,of_bounds h.pos h.ord ?_⟩
  intro x y i j k
  rw [← e (show x ∈ Icc (A^c) (A^d) from ⟨i,j.trans k⟩),
      ← e (show y ∈ Icc (A^c) (A^d) from ⟨i.trans j,k⟩)]
  exact ⟨h.lo i j k,h.hi i j k⟩

theorem p109_l26_dec (p : 0 < A) (a : A < 1) (o : c ≤ d) :
    ∃ g, SectionOn (fun x : ℝ => A^x) g c d (A^d) (A^c) ∧
      EqOn g (Real.logb A) (Icc (A^d) (A^c)) ∧
      Lower (Real.logb A) (A^d) (A^c) (upperExp A d)⁻¹ ∧
      Upper (Real.logb A) (A^d) (A^c) (lowerExp A c)⁻¹ := by
  have k : upperExp A d < 0 := mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos p d) (sub_neg.mpr a)
  obtain ⟨g,s,l,h⟩ := theorem_2_2_4 (f := fun x : ℝ => A^x) o k (orderedExp p o)
    (fun _ _ i j m => (proposition_2_3_19 p i j m).1)
    (fun _ _ i j m => (proposition_2_3_19 p i j m).2)
  have e : EqOn g (Real.logb A) (Icc (A^d) (A^c)) := by
    intro z t
    exact (Real.logb_rpow (x := g z) p a.ne).symm.trans (congrArg (Real.logb A) (s.2 t))
  refine ⟨g,s,e,?_,?_⟩ <;> intro x y i j m <;>
    rw [← e (show x ∈ Icc (A^d) (A^c) from ⟨i,j.trans m⟩),
      ← e (show y ∈ Icc (A^d) (A^c) from ⟨i.trans j,m⟩)]
  · exact l i j m
  · exact h i j m

theorem exercise_2_3_5 (p : 0 < α) (n : ℕ) : 1+n*α ≤ (1+α)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih p.le,show 0 ≤ (n:ℝ)*α^2 by positivity]

theorem lemma_2_3_24 (p : 0 < α) {P : ℤ} (t : 0 ≤ P) : 1+P*α ≤ (1+α)^P := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le t
  simpa using exercise_2_3_5 p n

theorem lemma_2_3_25 (p : 0 < α) (C : ℝ) : ∃ P : ℕ, C < P*α := by
  obtain ⟨n,h⟩ := exists_nat_gt (C/α)
  exact ⟨n,(div_lt_iff₀ p).mp h⟩

theorem p109_l41_counterexample : ¬ (1:ℕ)*1 < 1*(1*1) := by decide
theorem p109_l41_strict (m n u v : ℕ) (i : 0 < n) (j : 0 < u) :
    m*v < (m*v+1)*(n*u) := by
  have h : 1 ≤ n*u := Nat.mul_pos i j
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (by simpa using Nat.mul_le_mul_left (m*v+1) h)

theorem p109_l41_corrected {m n u v : ℕ} (i : 0 < n) (j : 0 < u) (k : 0 < v)
    (h : C < (m:ℝ)/n) (p : (u:ℝ)/v < α) (t : 0 < C) :
    C < ((m*v:ℕ):ℝ)*α := by
  have mpos : 0 < (m:ℝ) := by
    have := (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp h
    exact (by positivity : 0 < C*n).trans this
  have a : C < (m:ℝ) := by
    have x : (1:ℝ) ≤ n := by exact_mod_cast i
    exact (lt_of_le_of_lt (by nlinarith : C ≤ C*n) ((lt_div_iff₀ (by positivity)).mp h))
  have b : 1 < (v:ℝ)*α := by
    have q : (1:ℝ) ≤ u := by exact_mod_cast j
    nlinarith [(div_lt_iff₀ (by positivity : 0 < (v:ℝ))).mp p]
  push_cast; nlinarith [mul_lt_mul_of_pos_left b mpos]

lemma symmetricLarge (a : 1 < A) (p : 0 < C) (D : ℝ) :
    ∃ n : ℕ, A^(-(n:ℤ)) < C ∧ D < A^(n:ℤ) := by
  have q := zero_lt_one.trans a
  obtain ⟨n,h⟩ := lemma_2_3_25 (sub_pos.mpr a) (max C⁻¹ D)
  have y := exercise_2_3_5 (sub_pos.mpr a) n
  rw [show 1+(A-1) = A by ring] at y
  have l : C⁻¹ < A^n := by linarith [(le_max_left _ _).trans_lt h]
  have r : D < A^n := by linarith [(le_max_right _ _).trans_lt h]
  refine ⟨n,?_,by rwa [zpow_natCast]⟩
  rw [zpow_neg,zpow_natCast]
  simpa using (inv_lt_inv₀ (pow_pos q n) (inv_pos.mpr p)).mpr l

theorem exercise_2_3_6_counterexample : ¬ ∃ n : ℤ, (1:ℝ)^(-n) < 1 ∧ (1:ℝ) < 1^n := by simp

theorem exercise_2_3_6_corrected (p : 0 < A) (a : A ≠ 1) (l : 0 < C) (o : C ≤ D) :
    ∃ n : ℤ, 0 < A^(-n) ∧ A^(-n) < C ∧ C ≤ D ∧ D < A^n := by
  rcases lt_or_gt_of_ne a with u|u
  · obtain ⟨n,i,j⟩ := symmetricLarge ((one_lt_inv₀ p).mpr u) l D
    rw [inv_zpow',neg_neg] at i
    rw [inv_zpow'] at j
    exact ⟨-(n:ℤ),zpow_pos p _,by simpa only [neg_neg] using i,o,j⟩
  · obtain ⟨n,i,j⟩ := symmetricLarge u l D
    exact ⟨n,zpow_pos p _,i,o,j⟩

theorem corollary_2_3_26 (p : 0 < A) (a : A ≠ 1) (l : 0 < C) (o : C ≤ D) :
    ∃ P Q : ℤ, 0 < A^(-P) ∧ A^(-P) ≤ C ∧ C ≤ D ∧ D ≤ A^Q := by
  obtain ⟨n,i,j,k,m⟩ := exercise_2_3_6_corrected p a l o
  exact ⟨n,n,i,j.le,k,m.le⟩

theorem p110_l03_counterexample :
    (1/2:ℝ)^(-(-1:ℤ)) < 1 ∧ (1:ℝ) < (1/2:ℝ)^(-1:ℤ) ∧
    Icc (-(-1:ℝ)) (-1) = ∅ := by
  exact ⟨by norm_num,by norm_num,Icc_eq_empty (by norm_num)⟩

theorem proposition_2_3_27 (p : 0 < A) (a : A ≠ 1) (l : 0 < C) (o : C ≤ D) :
    ∃ u v : ℝ, u ≤ v ∧ ∃ g, SectionOn (fun x : ℝ => A^x) g u v C D ∧
      EqOn g (Real.logb A) (Icc C D) := by
  obtain ⟨P,Q,_,i,_,j⟩ := corollary_2_3_26 p a l o
  rw [← Real.rpow_intCast,Int.cast_neg] at i
  rw [← Real.rpow_intCast] at j
  have sub := Icc_subset_Icc i j
  have w := i.trans (o.trans j)
  rcases lt_or_gt_of_ne a with t|t
  · have d := (Real.rpow_le_rpow_left_iff_of_base_lt_one p t).mp w
    obtain ⟨g,s,e,_⟩ := p109_l26_dec p t d
    exact ⟨_,_,d,g,⟨fun _ m => s.1 (sub m),fun _ m => s.2 (sub m)⟩,fun _ m => e (sub m)⟩
  · have d := (Real.rpow_le_rpow_left_iff t).mp w
    obtain ⟨g,s,e,_⟩ := p109_l26 t d
    exact ⟨_,_,d,g,⟨fun _ m => s.1 (sub m),fun _ m => s.2 (sub m)⟩,fun _ m => e (sub m)⟩

theorem exercise_2_3_7 (p : 0 < A) (a : A ≠ 1) (l : 0 < C) (o : C ≤ D) :
    (1 < A → Bi (Real.logb A) C D (D*(A-1))⁻¹ (C*(1-A⁻¹))⁻¹) ∧
    (A < 1 → Lower (Real.logb A) C D (C*(A-1))⁻¹ ∧ Upper (Real.logb A) C D (D*(1-A⁻¹))⁻¹) := by
  have r := l.trans_le o
  constructor
  · intro u
    obtain ⟨_,_,_,h⟩ := p109_l26 u ((Real.logb_le_logb u l r).mpr o)
    simpa only [lowerExp,upperExp,Real.rpow_logb p a l,Real.rpow_logb p a r] using h
  · intro u
    obtain ⟨_,_,_,h⟩ := p109_l26_dec p u ((Real.logb_le_logb_of_base_lt_one p u r l).mpr o)
    simpa only [lowerExp,upperExp,Real.rpow_logb p a l,Real.rpow_logb p a r] using h

theorem p110_l10 (p : 0 < A) (a : A ≠ 1) : Function.Injective (fun x : ℝ => A^x) :=
  Function.LeftInverse.injective (g := Real.logb A) (fun _ => Real.logb_rpow p a)

theorem exercise_2_3_8_a (p : 0 < A) (a : A ≠ 1) (h : 0 < z) (w : ℝ) :
    Real.logb A (z^w) = w*Real.logb A z := by
  apply p110_l10 p a
  dsimp only
  rw [Real.rpow_logb p a (Real.rpow_pos_of_pos h w),mul_comm,Real.rpow_mul p.le,Real.rpow_logb p a h]
theorem exercise_2_3_8_b (p : 0 < A) (a : A ≠ 1) (h : 0 < z) (k : 0 < w) :
    Real.logb A (z*w) = Real.logb A z + Real.logb A w := by
  apply p110_l10 p a
  dsimp only
  rw [Real.rpow_logb p a (mul_pos h k),Real.rpow_add p,Real.rpow_logb p a h,Real.rpow_logb p a k]
theorem exercise_2_3_8_c (p : 0 < A) (a : A ≠ 1) (h : 0 < z) (k : 0 < w) :
    Real.logb A (z/w) = Real.logb A z - Real.logb A w := by
  apply p110_l10 p a
  dsimp only
  rw [Real.rpow_logb p a (div_pos h k),Real.rpow_sub p,Real.rpow_logb p a h,Real.rpow_logb p a k]
theorem exercise_2_3_8_d (p : 0 < A) (a : A ≠ 1) (q : 0 < B) (b : B ≠ 1) (h : 0 < z) :
    Real.logb B z = Real.logb A z / Real.logb A B := by
  have ne : Real.logb A B ≠ 0 := by
    intro t
    have e := Real.rpow_logb p a q
    rw [t,Real.rpow_zero] at e
    exact b e.symm
  rw [eq_div_iff ne,← exercise_2_3_8_a p a q,Real.rpow_logb q b h]

abbrev proposition_2_3_28_1 := @exercise_2_3_8_a
abbrev proposition_2_3_28_2 := @exercise_2_3_8_b
abbrev proposition_2_3_28_3 := @exercise_2_3_8_c
abbrev proposition_2_3_28_4 := @exercise_2_3_8_d

abbrev ShiftCoefficient := @p109_l19
abbrev LogInverse := @definition_2_3_23
abbrev RisingLogInverse := @p109_l26
abbrev FallingLogInverse := @p109_l26_dec
abbrev IntegerBernoulli := @lemma_2_3_24
abbrev MultipleAbove := @lemma_2_3_25
abbrev UnitCrossProduct := @p109_l41_counterexample
abbrev StrictMultiplier := @p109_l41_strict
abbrev RationalMultiplier := @p109_l41_corrected
abbrev IntegerBracket := @corollary_2_3_26
abbrev LogOnInterval := @proposition_2_3_27
abbrev ReversedBracket := @p110_l03_counterexample
abbrev CancelExponential := @p110_l10
abbrev InductBernoulli := @exercise_2_3_5
abbrev NoUnitBracket := @exercise_2_3_6_counterexample
abbrev StrictPowerBracket := @exercise_2_3_6_corrected
abbrev TargetLogBounds := @exercise_2_3_7
abbrev LogPower := @exercise_2_3_8_a
abbrev LogProduct := @exercise_2_3_8_b
abbrev LogQuotient := @exercise_2_3_8_c
abbrev ChangeBase := @exercise_2_3_8_d
abbrev LogLawPower := @proposition_2_3_28_1
abbrev LogLawProduct := @proposition_2_3_28_2
abbrev LogLawQuotient := @proposition_2_3_28_3
abbrev LogLawBase := @proposition_2_3_28_4

end
end Bridger.RealAnalysisConstructive.Chapter02

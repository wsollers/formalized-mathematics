import Bridger.RealAnalysisConstructive.Chapter05.Comparison
import Mathlib.NumberTheory.Real.Irrational

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Finset Chapter02 Chapter04

variable {a b c x y : ℝ} {S : Set ℝ} {f g h : ℝ → ℝ}

lemma ucSegment (s : OrdConnected S) (k : ContinuousOn f S) (i : a ∈ S) (j : b ∈ S) :
    UC f (Icc a b) := contUC (k.mono (s.out i j))

theorem p190_l03 (s : OrdConnected S) (k : ContinuousOn f S)
    (i : a ∈ S) (j : b ∈ S) (t : c ∈ S) (r : c ≤ a) (w : c ≤ b) :
    area f a b = area f c b-area f c a := by
  rcases le_total a b with o|o
  · linarith [p186_l103 (show a ∈ Icc c b from ⟨r,o⟩) (ucSegment s k t j)]
  · linarith [p186_l103 (show b ∈ Icc c a from ⟨w,o⟩) (ucSegment s k t i),areaFlip f a b]
abbrev CommonLowerEndpoint := @p190_l03

theorem proposition_5_2_1 (s : OrdConnected S) (k : ContinuousOn f S)
    (i : a ∈ S) (j : b ∈ S) (t : c ∈ S) :
    area f a c + area f c b = area f a b := by
  have v : min (min a b) c ∈ S := by
    rcases min_choice (min a b) c with r|r
    · rw [r]; rcases min_choice a b with e|e <;> rwa [e]
    · rwa [r]
  have l := (min_le_left (min a b) c).trans (min_le_left _ _)
  have r := (min_le_left (min a b) c).trans (min_le_right _ _)
  have u := min_le_right (min a b) c
  rw [p190_l03 s k i t v l u,p190_l03 s k t j v u r,p190_l03 s k i j v l r]
  ring
abbrev ArbitraryCut := @proposition_5_2_1

theorem corollary_5_2_2 (s : OrdConnected S) (k : UC f S) (p : ℕ → ℝ) (n : ℕ)
    (m : ∀ i ≤ n, p i ∈ S) :
    area f (p 0) (p n) = ∑ i ∈ range n, area f (p i) (p (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← ih (fun i v => m i (by omega))]
    exact (proposition_5_2_1 s (p156_l04.mp k).continuousOn (m 0 (by omega))
      (m _ le_rfl) (m n (by omega))).symm
abbrev UnorderedChain := @corollary_5_2_2

theorem corollary_5_2_3 (s : OrdConnected S) (k : UC f S) (i : a ∈ S) (j : x ∈ S)
    (t : y ∈ S) : area f a y-area f a x = area f x y := by
  linarith [proposition_5_2_1 s (p156_l04.mp k).continuousOn i t j]
abbrev PrimitiveDifference := @corollary_5_2_3

theorem proposition_5_2_4_counterexample :
    ContinuousOn (fun _ : ℝ => (1:ℝ)) (Icc 0 0) ∧ (∀ _x ∈ Icc (0:ℝ) 0, (0:ℝ) ≤ 1) ∧
    (∃ _x ∈ Icc (0:ℝ) 0, (0:ℝ) < 1) ∧ ¬ 0 < area (fun _ => 1) 0 0 := by
  simp
abbrev PositivePointNoLength := @proposition_5_2_4_counterexample

theorem proposition_5_2_4_corrected (o : a < b) (k : ContinuousOn f (Icc a b))
    (m : ∀ x ∈ Icc a b, 0 ≤ f x) (i : c ∈ Icc a b) (p : 0 < f c) :
    0 < area f a b := by
  rw [areaEq o.le k]
  exact intervalIntegral.integral_pos o k (fun x j => m x (Ioc_subset_Icc_self j)) ⟨c,i,p⟩
abbrev PositivePatchIntegral := @proposition_5_2_4_corrected

theorem corollary_5_2_5_counterexample :
    ContinuousOn (fun _ : ℝ => (1:ℝ)) (Icc 0 0) ∧ (∀ _x ∈ Icc (0:ℝ) 0, (0:ℝ) ≤ 1) ∧
    area (fun _ => 1) 0 0 = 0 ∧ ¬ EqOn (fun _ => 1) (fun _ => (0:ℝ)) (Icc (0:ℝ) 0) := by
  simp [EqOn]
abbrev ZeroIntegralAtSingleton := @corollary_5_2_5_counterexample

theorem corollary_5_2_5_corrected (o : a < b) (k : ContinuousOn f (Icc a b))
    (m : ∀ x ∈ Icc a b, 0 ≤ f x) (z : area f a b = 0) : EqOn f (fun _ => 0) (Icc a b) :=
  fun x i => le_antisymm (le_of_not_gt fun t =>
    (proposition_5_2_4_corrected o k m i t).ne' z) (m x i)
abbrev ZeroIntegralRigidity := @corollary_5_2_5_corrected

theorem corollary_5_2_6 (o : a ≤ b) (u : ContinuousOn g (Icc a b))
    (v : ContinuousOn f (Icc a b)) (w : ContinuousOn h (Icc a b))
    (r : ∀ x ∈ Icc a b, f x ∈ Icc (g x) (h x)) :
    area f a b ∈ Icc (area g a b) (area h a b) :=
  ⟨areaMono o u v (fun x i => (r x i).1),areaMono o v w (fun x i => (r x i).2)⟩
abbrev IntegralSandwich := @corollary_5_2_6

def definition_5_2_7 (g h : ℝ → ℝ) (S : Set ℝ) :=
  (∀ x ∈ S, h x ≤ g x) ∨ (∀ x ∈ S, g x ≤ h x)
abbrev Noncrossing := definition_5_2_7

theorem lemma_5_2_8 (k : ContinuousOn f (uIcc a b)) (m : ∀ x ∈ uIcc a b, 0 ≤ f x) :
    |area f a b| = area f (min a b) (max a b) := by
  have r : 0 ≤ area f (min a b) (max a b) := by
    rw [areaEq (min_le_max) k]
    exact intervalIntegral.integral_nonneg min_le_max m
  rcases le_total a b with o|o
  · rw [min_eq_left o,max_eq_right o] at r ⊢; exact abs_of_nonneg r
  · rw [min_eq_right o,max_eq_left o] at r ⊢
    rw [areaFlip f b a,abs_neg,abs_of_nonneg r]
abbrev NonnegativeOrientation := @lemma_5_2_8

def twoValues (x : ℝ) : ℝ := by
  classical
  exact if Irrational x then 2 else 1

lemma denseGap {n : ℕ} {l u : ℝ} (T : Strip twoValues n a b l u) : b-a ≤ u-l := by
  induction T with
  | nil => simp
  | @cons n a b c l u L U ac h t ih =>
    rcases ac.eq_or_lt with rfl|o
    · simpa using ih
    obtain ⟨x,p,q⟩ := exists_rat_btwn o
    obtain ⟨y,k,r,s⟩ := exists_irrational_btwn o
    have A := (h _ ⟨p.le,q.le⟩).1
    have B := (h _ ⟨r.le,s.le⟩).2
    have nx : ¬ Irrational (x:ℝ) := fun z => z ⟨x,rfl⟩
    simp [twoValues,k,nx] at A B
    nlinarith

theorem proposition_5_2_9_counterexample :
    ContinuousOn (fun _ : ℝ => (1:ℝ)) (uIcc 0 1) ∧
    ContinuousOn (fun _ : ℝ => (2:ℝ)) (uIcc 0 1) ∧
    Noncrossing (fun _ => 1) (fun _ => 2) (uIcc 0 1) ∧
    (∀ x ∈ Set.uIcc (0:ℝ) 1, twoValues x ∈ uIcc (1:ℝ) 2) ∧ ¬ Fine (IntegralFamily twoValues 0 1) := by
  refine ⟨continuousOn_const,continuousOn_const,.inr (by intro x i; norm_num),?_,?_⟩
  · intro x _
    unfold twoValues; split <;> simp
  · intro h
    obtain ⟨I,⟨_,T⟩,t⟩ := h 1 one_pos
    exact t.not_ge (by simpa [span] using denseGap T)
abbrev BetweenButNotIntegrable := @proposition_5_2_9_counterexample

lemma sandwichOrdered (o : a ≤ b) (u : ContinuousOn g (Icc a b))
    (v : ContinuousOn f (Icc a b)) (w : ContinuousOn h (Icc a b))
    (t : Noncrossing g h (Icc a b)) (r : ∀ x ∈ Icc a b, f x ∈ uIcc (g x) (h x)) :
    area f a b ∈ uIcc (area g a b) (area h a b) := by
  rcases t with t|t
  · rw [uIcc_of_ge (areaMono o w u t)]
    exact corollary_5_2_6 o w v u fun x i => by simpa only [uIcc_of_ge (t x i)] using r x i
  · rw [uIcc_of_le (areaMono o u w t)]
    exact corollary_5_2_6 o u v w fun x i => by simpa only [uIcc_of_le (t x i)] using r x i

theorem proposition_5_2_9_corrected (u : ContinuousOn g (uIcc a b))
    (v : ContinuousOn f (uIcc a b)) (w : ContinuousOn h (uIcc a b))
    (t : Noncrossing g h (uIcc a b)) (r : ∀ x ∈ uIcc a b, f x ∈ uIcc (g x) (h x)) :
    area f a b ∈ uIcc (area g a b) (area h a b) := by
  rcases le_total a b with o|o
  · rw [uIcc_of_le o] at u v w t r
    exact sandwichOrdered o u v w t r
  · rw [uIcc_of_ge o] at u v w t r
    have j := sandwichOrdered o u v w t r
    rw [areaFlip f b a,areaFlip g b a,areaFlip h b a]
    simp only [Set.mem_uIcc] at j ⊢
    rcases j with ⟨l,k⟩|⟨l,k⟩
    · exact .inr ⟨neg_le_neg k,neg_le_neg l⟩
    · exact .inl ⟨neg_le_neg k,neg_le_neg l⟩
abbrev IntegralBetweenness := @proposition_5_2_9_corrected

theorem p191_l42 (u : ContinuousOn g (uIcc a b)) (v : ContinuousOn f (uIcc a b))
    (w : ContinuousOn h (uIcc a b)) (t : Noncrossing g h (uIcc a b))
    (r : ∀ x ∈ uIcc a b, f x ∈ uIcc (g x) (h x)) :
    |area h a b-area g a b| = |area h a b-area f a b| + |area f a b-area g a b| := by
  rcases mem_uIcc.mp (proposition_5_2_9_corrected u v w t r) with ⟨l,k⟩|⟨l,k⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (l.trans k)),abs_of_nonneg (sub_nonneg.mpr k),
      abs_of_nonneg (sub_nonneg.mpr l)]; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (l.trans k)),abs_of_nonpos (sub_nonpos.mpr l),
      abs_of_nonpos (sub_nonpos.mpr k)]; ring
abbrev IntegralDistanceSplit := @p191_l42

end
end Bridger.RealAnalysisConstructive.Chapter05

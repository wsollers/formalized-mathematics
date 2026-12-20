import Trench.IntroductionToRealAnalysis.Chapter03.Fundamental
import Trench.IntroductionToRealAnalysis.Chapter02.EndpointTaylor

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Real
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn segmentIncrement)
open Trench.IntroductionToRealAnalysis.Chapter02 (partialJet p107_l35)
variable {a b c : ℝ} {F G H f g : ℝ → ℝ}

theorem exercise_3_3_16_a :
    ∃ F G H, Antiderivative F (fun _ => 0) 0 1 ∧ Antiderivative G (fun _ => 0) 0 1 ∧
      Antiderivative H (fun _ => 0+0) 0 1 ∧ H 0 ≠ F 0+G 0 := by
  have t (c : ℝ) : Antiderivative (fun _ => c) (fun _ => 0) 0 1 :=
    ⟨continuousOn_const,fun x _ => hasDerivAt_const x c⟩
  exact ⟨_,_,fun _ => 1,t 0,t 0,by simpa using t 1,by norm_num⟩
abbrev IndependentConstantsPreventLiteralAddition := exercise_3_3_16_a -- 161:3-18

theorem exercise_3_3_16_b (i : Antiderivative F f a b) (j : Antiderivative G g a b) :
    Antiderivative H (fun t => f t+g t) a b ↔
      ∃ U V, Antiderivative U f a b ∧ Antiderivative V g a b ∧ H = fun t => U t+V t := by
  constructor
  · intro k
    refine ⟨F,fun t => H t-F t,i,⟨k.1.sub i.1,fun x hx => ?_⟩,by ext; ring⟩
    simpa using! (k.2 x hx).sub (i.2 x hx)
  rintro ⟨U,V,l,r,rfl⟩
  exact ⟨l.1.add r.1,fun x hx => (l.2 x hx).add (r.2 x hx)⟩
abbrev AddPrimitiveFamilies := @exercise_3_3_16_b -- 161:19-20

theorem exercise_3_3_17 :
    (c ≠ 0 → (Antiderivative H (fun t => c*f t) a b ↔
      ∃ U, Antiderivative U f a b ∧ H = fun t => c*U t)) ∧
    (Antiderivative (fun _ => 1) (fun _ => 0*f 0) a b ∧
      ¬ ∃ U : ℝ → ℝ, (fun _ : ℝ => (1:ℝ)) = fun t => 0*U t) := by
  refine ⟨fun n => ⟨fun k => ⟨fun t => H t/c,⟨k.1.div_const _,fun x hx => ?_⟩,
    by ext; field_simp⟩,?_⟩,⟨continuousOn_const,fun t _ => by simpa using hasDerivAt_const t (1:ℝ)⟩,?_⟩
  · simpa [n] using (k.2 x hx).div_const c
  · rintro ⟨U,k,rfl⟩
    exact ⟨continuousOn_const.mul k.1,fun x hx => (k.2 x hx).const_mul _⟩
  rintro ⟨U,w⟩; simpa using congrFun w 0
abbrev ScalePrimitiveFamilyExceptAtZero := @exercise_3_3_17 -- 161:21-28

variable {D : ℕ → ℝ → ℝ} {n : ℕ}

theorem exercise_3_3_18_a
    (d : ∀ k ≤ n, DerivativesOn (D k) (D (k+1)) (Icc a b)) (h : RI (D (n+1)) a b) :
    D 0 b = partialJet D n a b +
      area (fun t => D (n+1) t*(b-t)^n) a b / (n.factorial:ℝ) := by
  induction n with
  | zero =>
    simpa [partialJet,p107_l35,corollary_3_3_13 (d 0 le_rfl) h] using
      (show D 0 b = D 0 a+(D 0 b-D 0 a) by ring)
  | succ n ih =>
    have I := d (n+1) le_rfl
    have J := lemma_5_2_7 h.1 (f := D (n+1)) (fun x hx => (I x hx).continuousWithinAt)
    have P := ih (fun k l => d k (Nat.le_succ_of_le l)) J
    let u := fun t : ℝ => (b-t)^(n+1)
    let v := fun t : ℝ => -((n:ℝ)+1)*(b-t)^n
    have T : DerivativesOn u v (Icc a b) := by
      intro x _
      apply HasDerivAt.hasDerivWithinAt
      convert! ((hasDerivAt_id' x).const_sub b).fun_pow (n+1) using 1
      simp [v]; ring
    have C := theorem_3_3_15 I T h (lemma_5_2_7 h.1 (by unfold v; fun_prop))
    have L := (J.mul (lemma_5_2_7 h.1 (f := fun t => (b-t)^n) (by fun_prop))).scale (-((n:ℝ)+1))
    rw [show (fun t => D (n+1) t*v t) = (fun t => -((n:ℝ)+1)*(D (n+1) t*(b-t)^n)) by
      ext; unfold v; ring,L.2,show (fun t => u t*D (n+1+1) t) =
        (fun t => D (n+1+1) t*(b-t)^(n+1)) from funext fun _ => mul_comm _ _] at C
    simp [u] at C
    unfold partialJet p107_l35 at P ⊢
    rw [Finset.sum_range_succ]
    simp only [Nat.factorial_succ]
    push_cast
    rw [P]
    have j : (n.factorial:ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith [congrArg (fun x => (n.factorial:ℝ) * x) C]
abbrev TaylorByRepeatedParts := @exercise_3_3_18_a -- 161:29-42

theorem exercise_3_3_18_b (e : a < b)
    (d : ∀ k ≤ n, DerivativesOn (D k) (D (k+1)) (Icc a b)) (h : RI (D (n+1)) a b) :
    ∃ z ∈ Ioo a b, area (fun t => D (n+1) t*(b-t)^n) a b / (n.factorial:ℝ) =
      D (n+1) z / ((n+1).factorial:ℝ) * (b-a)^(n+1) := by
  have w := Chapter02.theorem_2_5_5 (n := n) (F := D) e.ne
  rw [uIcc_of_le e.le,uIoo_of_lt e] at w
  obtain ⟨z,hz,r⟩ := w (fun x hx => (d 0 (Nat.zero_le _) x hx).continuousWithinAt)
    (fun k hk => (d k hk a (left_mem_Icc.mpr e.le)).continuousWithinAt)
    (fun k hk x hx => (d k hk x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
  exact ⟨z,hz,by linarith [exercise_3_3_18_a d h]⟩
abbrev IntegralAndLagrangeRemaindersAgree := @exercise_3_3_18_b -- 161:43-44

theorem exercise_3_3_19 (i : DerivativesOn F f (Icc a b)) (j : RI f a b)
    (w : ∀ x ∈ Icc a b, 0 ≤ f x) (k : ContinuousOn g (Icc a b)) (A : F a = 0)
    (N : ∃ t ∈ Icc a b, F t ≠ 0) (P : ∀ t ∈ Ioo a b, 0 < g t) :
    ∃! c, c ∈ Icc a b ∧ area (fun x => F x*g x) a b = F a*area g a c+F b*area g c b := by
  obtain ⟨t,ht,nt⟩ := N
  have m : MonotoneOn F (Icc a b) := by
    intro x hx y hy e
    rcases e.eq_or_lt with rfl|l
    · exact le_rfl
    obtain ⟨z,_,hz,q⟩ := segmentIncrement ordConnected_Icc i hx hy l
    exact sub_nonneg.mp (q.symm ▸ mul_nonneg (w z hz) (sub_nonneg.mpr l.le))
  have B : 0 < F b := (lt_of_le_of_ne (A ▸ m (left_mem_Icc.mpr j.1) ht ht.1) nt.symm).trans_le
    (m ht (right_mem_Icc.mpr j.1) ht.2)
  have S : StrictAntiOn (fun x => area g x b) (Icc a b) := by
    intro x hx y hy e
    obtain ⟨z,u,v⟩ := exists_between e
    have r := lemma_5_2_7 j.1 k
    have G : ∀ s ∈ Icc x y, 0 ≤ g s := by
      have c := k.mono (Icc_subset_Icc hx.1 hy.2)
      intro s hs
      have R : Ioo x y ⊆ Icc x y ∩ g ⁻¹' Ici 0 := fun t ht =>
        ⟨Ioo_subset_Icc_self ht,(P t ⟨hx.1.trans_lt ht.1,ht.2.trans_le hy.2⟩).le⟩
      exact (closure_minimal R (c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
        (by rwa [closure_Ioo e.ne])).2
    dsimp only
    rw [exercise_5_2_8 r hx hy (right_mem_Icc.mpr j.1)]
    exact lt_add_of_pos_left _ ((exercise_3_3_13 e (theorem_3_3_8 r hx.1 e.le hy.2) G).2
      z ⟨u.le,v.le⟩ ((k.mono (Icc_subset_Icc hx.1 hy.2)) z ⟨u.le,v.le⟩)
      (P _ ⟨hx.1.trans_lt u,v.trans_le hy.2⟩))
  obtain ⟨c,hc,R⟩ := theorem_3_3_16 i j w k
  refine ⟨c,⟨hc,R⟩,fun x hx => S.injOn hx.1 hc (mul_left_cancel₀ B.ne' ?_)⟩
  simpa [A] using hx.2.symm.trans R
abbrev UniqueSecondMeanCut := @exercise_3_3_19 -- 161:45-48

theorem example_3_3_3 : area (fun t => sin t/(2+cos t)) 0 (5*π) = log 3 := by
  have K (t : ℝ) : 0 < 2+cos t := by linarith [neg_one_le_cos t]
  rw [everywhere (f := fun t => sin t/(2+cos t)) (F := fun t => -log (2+cos t))
    (continuous_sin.div (continuous_const.add continuous_cos) (fun t => (K t).ne')) ?_]
  · rw [show 5*π = (2:ℕ)* (2*π) + π by norm_num; ring,add_comm _ π,
      cos_add_nat_mul_two_pi,cos_pi,cos_zero]; norm_num
  intro t; simpa [neg_div] using! (((hasDerivAt_cos t).const_add 2).log (K t).ne').neg
abbrev RepeatedCosineExcursions := example_3_3_3 -- 156:66-157:18

end Trench.IntroductionToRealAnalysis.Chapter03

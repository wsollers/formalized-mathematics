import Bartle.RealAnalysis.Chapter06.Straddle
import Bartle.RealAnalysis.Chapter05.Uniform
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

import Mathlib.Topology.Order.OrderClosedExtr

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Filter Topology Real Chapter04 Chapter05
variable {f g D : ℝ → ℝ} {I : Set ℝ} {a b c d k : ℝ}

abbrev p180_l15 (f : ℝ → ℝ) (I : Set ℝ) (c : ℝ) := IsLocalMaxOn f I c
abbrev p180_l16 (f : ℝ → ℝ) (I : Set ℝ) (c : ℝ) := IsLocalMinOn f I c
abbrev p180_l17 (f : ℝ → ℝ) (I : Set ℝ) (c : ℝ) := IsLocalExtrOn f I c

theorem theorem_6_2_1 (h : I ∈ 𝓝 c) (m : IsLocalExtrOn f I c)
    (p : HasDerivWithinAt f d I c) : d = 0 :=
  (m.isLocalExtr h).hasDerivAt_eq_zero (p.hasDerivAt h)

theorem corollary_6_2_2 (_ : ContinuousOn f I) (h : I ∈ 𝓝 c) (m : IsLocalExtrOn f I c) :
    ¬ DifferentiableWithinAt ℝ f I c ∨ HasDerivWithinAt f 0 I c := by
  by_cases t : DifferentiableWithinAt ℝ f I c
  · exact .inr (t.hasDerivWithinAt.congr_deriv (theorem_6_2_1 h m t.hasDerivWithinAt))
  exact .inl t

theorem p180_l23 (u : c ∈ Icc (0:ℝ) 1) :
    (IsLocalMinOn id (Icc 0 1) c ↔ c = 0) ∧ (IsLocalMaxOn id (Icc 0 1) c ↔ c = 1) ∧
    HasDerivWithinAt id 1 (Icc 0 1) c := by
  have D : HasDerivWithinAt id 1 (Icc 0 1) c := hasDerivWithinAt_id _ _
  have edge (h : IsLocalExtrOn id (Icc 0 1) c) : c = 0 ∨ c = 1 := by
    by_contra! H
    exact one_ne_zero (theorem_6_2_1
      (Icc_mem_nhds (lt_of_le_of_ne u.1 H.1.symm) (lt_of_le_of_ne u.2 H.2)) h D)
  refine ⟨⟨fun m => ?_,fun h => h.symm ▸ (show IsLocalMinOn id (Icc (0:ℝ) 1) 0 from
    eventually_mem_nhdsWithin.mono fun _ t => t.1)⟩,⟨fun m => ?_,fun h => h.symm ▸
    (show IsLocalMaxOn id (Icc (0:ℝ) 1) 1 from eventually_mem_nhdsWithin.mono fun _ t => t.2)⟩,D⟩
  · rcases edge (.inl m) with h|rfl
    · exact h
    obtain ⟨x,l,w⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[<] 1, x < 1)
      (m.filter_mono (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one)))).exists
    exact False.elim (l.not_ge w)
  rcases edge (.inr m) with rfl|h
  · obtain ⟨x,l,w⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x)
      (m.filter_mono (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one)))).exists
    exact False.elim (l.not_ge w)
  exact h

theorem p180_l57 : IsLocalMinOn (abs : ℝ → ℝ) (Icc (-1) 1) 0 ∧
    ¬ DifferentiableWithinAt ℝ (abs : ℝ → ℝ) (Icc (-1) 1) 0 :=
  ⟨Eventually.of_forall fun _ => by simp,fun h => p171_l22.2
    (h.differentiableAt (Icc_mem_nhds (by norm_num) (by norm_num)))⟩

abbrev Slopes (f D : ℝ → ℝ) (a b : ℝ) := ∀ x ∈ Ioo a b, HasDerivAt f (D x) x
abbrev Relative (f D : ℝ → ℝ) (I : Set ℝ) := ∀ x ∈ I, HasDerivWithinAt f (D x) I x

theorem theorem_6_2_3 (l : a < b) (C : ContinuousOn f (Icc a b)) (H : Slopes f D a b)
    (u : f a = 0) (v : f b = 0) : ∃ c ∈ Ioo a b, D c = 0 := by
  simpa [u,v] using exists_hasDerivAt_eq_slope f D l C H

theorem figure_6_2_1 (C : ContinuousOn f (Icc a b)) (H : Slopes f D a b)
    (u : f a = 0) (v : f b = 0) (t : c ∈ Ioo a b) (p : 0 < f c) :
    ∃ z ∈ Ioo a b, IsMaxOn f (Icc a b) z ∧ 0 < f z ∧ D z = 0 := by
  obtain ⟨z,h,m⟩ := isCompact_Icc.exists_isMaxOn ⟨c,Ioo_subset_Icc_self t⟩ C
  have q := p.trans_le (m (Ioo_subset_Icc_self t))
  have w : z ∈ Ioo a b := ⟨lt_of_le_of_ne h.1 (by rintro rfl; linarith),
    lt_of_le_of_ne h.2 (by rintro rfl; linarith)⟩
  exact ⟨z,w,m,q,(m.isLocalMax (Icc_mem_nhds w.1 w.2)).hasDerivAt_eq_zero (H z w)⟩

theorem theorem_6_2_4 (l : a < b) (C : ContinuousOn f (Icc a b)) (H : Slopes f D a b) :
    ∃ c ∈ Ioo a b, f b - f a = D c * (b-a) := by
  obtain ⟨c,m,e⟩ := exists_hasDerivAt_eq_slope f D l C H
  exact ⟨c,m,((eq_div_iff (sub_ne_zero.mpr l.ne')).mp e).symm⟩

theorem figure_6_2_2 (l : a < b) (C : ContinuousOn f (Icc a b)) (H : Slopes f D a b) :
    let m := (f b-f a)/(b-a)
    let r := fun x => f x-f a-m*(x-a)
    r a = 0 ∧ r b = 0 ∧ ∃ x ∈ Ioo a b, D x = m ∧ HasDerivAt r 0 x := by
  obtain ⟨x,h,e⟩ := theorem_6_2_4 l C H
  dsimp
  rw [e,mul_div_cancel_right₀ _ (sub_ne_zero.mpr l.ne')]
  refine ⟨by ring,by ring,x,h,rfl,?_⟩
  simpa [Pi.sub_def] using ((H x h).sub_const (f a)).sub (((hasDerivAt_id' x).sub_const a).const_mul (D x))

theorem theorem_6_2_5 (C : ContinuousOn f (Icc a b)) (H : Slopes f (fun _ => 0) a b) :
    ∀ x ∈ Icc a b, f x = f a := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl|l
  · rfl
  obtain ⟨_,_,e⟩ := theorem_6_2_4 l (C.mono (Icc_subset_Icc le_rfl hx.2))
    (D := fun _ => 0) (fun t ht => H t ⟨ht.1,ht.2.trans_le hx.2⟩)
  linarith

theorem corollary_6_2_6 (C : ContinuousOn f (Icc a b)) (C' : ContinuousOn g (Icc a b))
    (H : Slopes f D a b) (K : Slopes g D a b) : ∃ k, ∀ x ∈ Icc a b, f x = g x+k := by
  refine ⟨f a-g a,fun x hx => ?_⟩
  have e := theorem_6_2_5 (C.sub C') (fun y hy => by simpa using (H y hy).sub (K y hy)) x hx
  exact sub_eq_iff_eq_add'.mp e

theorem segment (i : OrdConnected I) (h : Relative f D I) (u : a ∈ I) (v : b ∈ I) (l : a < b) :
    ∃ c ∈ I, f b - f a = D c * (b-a) := by
  have C : ContinuousOn f I := fun x hx => (h x hx).continuousWithinAt
  obtain ⟨x,hx,e⟩ := theorem_6_2_4 l (C.mono (i.out u v)) (D := D)
    (fun t ht => (h t (i.out u v (Ioo_subset_Icc_self ht))).hasDerivAt
      (mem_of_superset (Icc_mem_nhds ht.1 ht.2) (i.out u v)))
  exact ⟨x,i.out u v (Ioo_subset_Icc_self hx),e⟩

theorem theorem_6_2_7_a (i : OrdConnected I) (h : DifferentiableOn ℝ f I) :
    MonotoneOn f I ↔ ∀ x ∈ I, 0 ≤ derivWithin f I x := by
  refine ⟨fun m _ _ => m.derivWithin_nonneg,fun p x hx y hy l => ?_⟩
  rcases l.eq_or_lt with rfl|t
  · exact le_rfl
  obtain ⟨z,hz,e⟩ := segment i (fun x hx => (h x hx).hasDerivWithinAt) hx hy t
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (p z hz) (sub_nonneg.mpr l))

theorem theorem_6_2_7_b (i : OrdConnected I) (h : DifferentiableOn ℝ f I) :
    AntitoneOn f I ↔ ∀ x ∈ I, derivWithin f I x ≤ 0 := by
  refine ⟨fun m _ _ => m.derivWithin_nonpos,fun p x hx y hy l => ?_⟩
  rcases l.eq_or_lt with rfl|t
  · exact le_rfl
  obtain ⟨z,hz,e⟩ := segment i (fun x hx => (h x hx).hasDerivWithinAt) hx hy t
  exact sub_nonpos.mp (e.symm ▸ mul_nonpos_of_nonpos_of_nonneg (p z hz) (sub_nonneg.mpr l))

theorem p183_l22 : StrictMono (fun t : ℝ => t^3) ∧ StrictAnti (fun t : ℝ => -(t^3)) ∧
    HasDerivAt (fun t : ℝ => t^3) 0 0 ∧ HasDerivAt (fun t : ℝ => -(t^3)) 0 0 := by
  have h : StrictMono (fun t : ℝ => t^3) := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow
  exact ⟨h,fun _ _ l => neg_lt_neg (h l),flatMonomial (by decide),by simpa [Pi.neg_def] using (p174_l11 0).neg⟩

def p183_l25 (f : ℝ → ℝ) (c : ℝ) := ∃ s ∈ 𝓝 c, MonotoneOn f s

theorem theorem_6_2_8_a (l : a < c) (r : c < b) (C : ContinuousOn f (Ioo a b))
    (L : Slopes f D a c) (R : Slopes f D c b)
    (p : ∀ x ∈ Ioo a c, 0 ≤ D x) (q : ∀ x ∈ Ioo c b, D x ≤ 0) : IsLocalMax f c := by
  apply isLocalMax_of_mono_anti l r
  · intro x hx y hy h
    rcases h.eq_or_lt with rfl|t
    · exact le_rfl
    obtain ⟨z,hz,e⟩ := theorem_6_2_4 t (C.mono (Icc_subset_Ioo hx.1 (hy.2.trans_lt r)))
      (D := D) (fun w hw => L w ⟨hx.1.trans hw.1,hw.2.trans_le hy.2⟩)
    rw [← sub_nonneg,e]
    exact mul_nonneg (p z ⟨hx.1.trans hz.1,hz.2.trans_le hy.2⟩) (sub_nonneg.mpr h)
  intro x hx y hy h
  rcases h.eq_or_lt with rfl|t
  · exact le_rfl
  obtain ⟨z,hz,e⟩ := theorem_6_2_4 t (C.mono (Icc_subset_Ioo (l.trans_le hx.1) hy.2))
    (D := D) (fun w hw => R w ⟨hx.1.trans_lt hw.1,hw.2.trans hy.2⟩)
  rw [← sub_nonpos,e]
  exact mul_nonpos_of_nonpos_of_nonneg (q z ⟨hx.1.trans_lt hz.1,hz.2.trans hy.2⟩) (sub_nonneg.mpr h)

theorem theorem_6_2_8_b (l : a < c) (r : c < b) (C : ContinuousOn f (Ioo a b))
    (L : Slopes f D a c) (R : Slopes f D c b)
    (p : ∀ x ∈ Ioo a c, D x ≤ 0) (q : ∀ x ∈ Ioo c b, 0 ≤ D x) : IsLocalMin f c :=
  (theorem_6_2_8_a l r C.neg (D := -D) (fun x h => (L x h).neg)
    (fun x h => (R x h).neg) (fun x h => neg_nonneg.mpr (p x h))
    (fun x h => neg_nonpos.mpr (q x h))).mono fun _ h => neg_le_neg_iff.mp h

theorem lemma_6_2_11_a (h : HasDerivWithinAt f d I c) (p : 0 < d) :
    ∃ δ > 0, ∀ x ∈ I, c < x → x < c+δ → f c < f x := by
  obtain ⟨δ,t,H⟩ := radius.mp (p170_l39.mp h) d p
  refine ⟨δ,t,fun x hx l r => sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr l)).mp ?_)⟩
  linarith [(abs_lt.mp (H x hx l.ne' (by rw [abs_of_pos (sub_pos.mpr l)]; linarith))).1]

theorem lemma_6_2_11_b (h : HasDerivWithinAt f d I c) (p : d < 0) :
    ∃ δ > 0, ∀ x ∈ I, c-δ < x → x < c → f c < f x := by
  obtain ⟨δ,t,H⟩ := radius.mp (p170_l39.mp h) (-d) (neg_pos.mpr p)
  refine ⟨δ,t,fun x hx l r => ?_⟩
  have u : (f x-f c)/(x-c) < 0 := by
    linarith [(abs_lt.mp (H x hx r.ne (by rw [abs_of_neg (sub_neg.mpr r)]; linarith))).2]
  rw [div_lt_iff_of_neg (sub_neg.mpr r),zero_mul] at u
  exact sub_pos.mp u

theorem p186_l09 (i : OrdConnected I) (h : Relative f D I) : OrdConnected (D '' I) :=
  i.image_hasDerivWithinAt h

theorem theorem_6_2_12 (l : a ≤ b) (h : Relative f D (Icc a b))
    (t : D a < k ∧ k < D b ∨ D b < k ∧ k < D a) : ∃ c ∈ Ioo a b, D c = k :=
  t.elim (fun u => exists_hasDerivWithinAt_eq_of_gt_of_lt l h u.1 u.2)
    (fun u => exists_hasDerivWithinAt_eq_of_lt_of_gt l h u.2 u.1)

theorem example_6_2_13 : ¬ ∃ f, Relative f Real.sign (Icc (-1) 1) := by
  rintro ⟨f,h⟩
  obtain ⟨x,_,e⟩ := theorem_6_2_12 (by norm_num) h (k := 1/2)
    (Or.inl (by norm_num [Real.sign_of_neg,Real.sign_of_pos]))
  rcases lt_trichotomy x 0 with p|rfl|p
  · rw [Real.sign_of_neg p] at e; norm_num at e
  · norm_num at e
  rw [Real.sign_of_pos p] at e; norm_num at e

abbrev RelativeMaximum := @p180_l15
abbrev RelativeMinimum := @p180_l16
abbrev RelativeExtremum := @p180_l17
abbrev FermatInteriorExtremum := @theorem_6_2_1
abbrev InteriorAlternatives := @corollary_6_2_2
abbrev IdentityEnds := @p180_l23
abbrev SingularMinimum := @p180_l57
abbrev RolleZeros := @theorem_6_2_3
abbrev HorizontalAtPeak := @figure_6_2_1
abbrev MeanValueIncrement := @theorem_6_2_4
abbrev ParallelSecant := @figure_6_2_2
abbrev FlatSegment := @theorem_6_2_5
abbrev SameDerivative := @corollary_6_2_6
abbrev IncreasingSign := @theorem_6_2_7_a
abbrev DecreasingSign := @theorem_6_2_7_b
abbrev StrictNotPositive := @p183_l22
abbrev IncreasingNear := @p183_l25
abbrev FirstDerivativeMaximum := @theorem_6_2_8_a
abbrev FirstDerivativeMinimum := @theorem_6_2_8_b
abbrev PositiveRight := @lemma_6_2_11_a
abbrev NegativeLeft := @lemma_6_2_11_b
abbrev DerivativeInterval := @p186_l09
abbrev Darboux := @theorem_6_2_12
abbrev SignNotDerivative := @example_6_2_13

end
end Bartle.RealAnalysis.Chapter06

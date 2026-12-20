import Trench.IntroductionToRealAnalysis.Chapter03.Algebra

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter
open Lebl.BasicAnalysis1.Chapter04 (InteriorD DerivativesOn segmentIncrement)
open scoped Topology
variable {a b c d x y M : ℝ} {f g F G : ℝ → ℝ}

abbrev theorem_3_3_8 := @corollary_5_2_3
abbrev RestrictionToClosedSubintervals := @theorem_3_3_8 -- 149:63-150:22
theorem theorem_3_3_9 (i : RI f a b) (j : RI f b c) :
    Has f a c (area f a b + area f b c) :=
  Has.join ⟨i,rfl⟩ ⟨j,rfl⟩
abbrev ConcatenateIntegrals := @theorem_3_3_9 -- 150:24-34
abbrev exercise_3_3_8 := @theorem_3_3_9
abbrev AdjacentIntervalLaw := @exercise_3_3_8 -- 160:38-39
abbrev p150_l35 := p188_l49
abbrev ReversalAndZeroLength := p150_l35 -- 150:35-49
abbrev exercise_3_3_9 := @exercise_5_2_8
abbrev AdditionForAnyEndpointOrder := @exercise_3_3_9 -- 160:40-52

theorem exercise_3_3_10 (h : RI f a b) (p : Part a b) : area f a b = cellTotal p (area f) := by
  induction p with
  | point => exact (point _ _).2
  | cell => rfl
  | join p q l r =>
    obtain ⟨i,j⟩ := (proposition_5_2_2 p.le q.le).1.mp h
    rw [(theorem_3_3_9 i j).2,l i,r j]; rfl
abbrev IntegrateCellByCell := @exercise_3_3_10 -- 160:53-66

theorem theorem_3_3_10 (h : RI f a b) (i : c ∈ Icc a b) :
    ContinuousOn (area f c) (Icc a b) ∧ ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |area f c x-area f c y| ≤ K*|x-y| :=
  ⟨(remark_5_3_4 h i).1,p202_l16 h i⟩
abbrev LipschitzIndefiniteIntegral := @theorem_3_3_10 -- 150:50-151:22

theorem theorem_3_3_11 (h : RI f a b) (i : c ∈ Icc a b) (j : x ∈ Icc a b)
    (k : ContinuousWithinAt f (Icc a b) x) :
    HasDerivWithinAt (area f c) (f x) (Icc a b) x := (remark_5_3_4 h i).2 x j k
abbrev DifferentiateAtRelativeContinuityPoints := @theorem_3_3_11 -- 151:23-76
theorem exercise_3_3_14 (h : RI f a b) (i : c ∈ Icc a b) :
    (ContinuousWithinAt f (Icc a b) a → HasDerivWithinAt (area f c) (f a) (Icc a b) a) ∧
    (ContinuousWithinAt f (Icc a b) b → HasDerivWithinAt (area f c) (f b) (Icc a b) b) :=
  ⟨theorem_3_3_11 h i (left_mem_Icc.mpr h.1),theorem_3_3_11 h i (right_mem_Icc.mpr h.1)⟩
abbrev BothInwardPrimitiveDerivatives := @exercise_3_3_14 -- 160:83-84

theorem exercise_3_3_15 (h : RI f a b) (i : c ∈ Icc a b) :
    let H := fun x => area f x c
    ContinuousOn H (Icc a b) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |H x-H y| ≤ K*|x-y|) ∧
    ∀ x ∈ Icc a b, ContinuousWithinAt f (Icc a b) x → HasDerivWithinAt H (-f x) (Icc a b) x := by
  intro H
  obtain ⟨k,M,t,w⟩ := theorem_3_3_10 h i
  rw [show H = fun x => -area f c x from funext fun x => (p188_l49 f x c).1]
  exact ⟨k.neg,⟨M,t,fun x hx y hy => by simpa [neg_sub_neg,abs_sub_comm,← sub_eq_neg_add] using w x hx y hy⟩,
    fun x hx l => (theorem_3_3_11 h i hx l).neg⟩
abbrev MovingLowerEndpoint := @exercise_3_3_15 -- 160:85-91

abbrev theorem_3_3_12 := @theorem_5_3_1
abbrev EvaluateByInteriorDerivative := @theorem_3_3_12 -- 152:60-153:22
abbrev p152_l77 := @p200_l23
abbrev EndpointIncrementIsATaggedSum := @p152_l77 -- 152:69-153:10
theorem corollary_3_3_13 (d : DerivativesOn F f (Icc a b)) (i : RI f a b) :
    area f a b = F b-F a := theorem_3_3_12 (fun x hx => (d x hx).continuousWithinAt)
      (fun x hx => (d x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)) i
abbrev IntegrateTheDerivative := @corollary_3_3_13 -- 153:23-28

def p153_l29 (F f : ℝ → ℝ) (a b : ℝ) := ContinuousOn F (Icc a b) ∧ InteriorD F f a b
abbrev Antiderivative := p153_l29 -- 153:29-32

theorem p153_l33 (i : Antiderivative F f a b) (c : ℝ) :
    Antiderivative (fun x => F x+c) f a b ∧
    ∀ G, Antiderivative G f a b → ∃ k, ∀ x ∈ Icc a b, F x-G x = k := by
  refine ⟨⟨i.1.add continuousOn_const,fun x hx => (i.2 x hx).add_const c⟩,fun G j =>
    ⟨F a-G a,fun x hx => ?_⟩⟩
  have l := Icc_subset_Icc (le_refl a) hx.2
  have e := theorem_3_3_12 ((i.1.sub j.1).mono l) (f := fun _ => 0)
    (fun t ht => by
      have k : t ∈ Ioo a b := ⟨ht.1,ht.2.trans_le hx.2⟩
      simpa only [sub_self] using (i.2 _ k).sub (j.2 _ k)) (example_5_1_11 hx.1 0).1
  rw [(example_5_1_11 hx.1 0).2, Pi.sub_apply, Pi.sub_apply] at e
  linarith
abbrev PrimitivesDifferByConstants := @p153_l33 -- 153:33-35

theorem theorem_3_3_14 (e : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    Antiderivative (area f a) f a b ∧ ∀ F, Antiderivative F f a b → Has f a b (F b-F a) := by
  have i := lemma_5_2_7 e h
  have k := theorem_5_3_3 i
  exact ⟨⟨k.1,fun x hx => (k.2 x (Ioo_subset_Icc_self hx) (h x (Ioo_subset_Icc_self hx))).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)⟩,fun _ w => ⟨i,theorem_3_3_12 w.1 w.2 i⟩⟩
abbrev ExistenceAndEvaluationByAnyPrimitive := @theorem_3_3_14 -- 153:36-154:8

theorem exercise_3_3_11 (h : ContinuousOn f (Icc a b)) (p : Part a b) :
    p.tag f (area f a b) := by
  have i := (theorem_3_3_14 p.le h).1
  simpa [(point f a).2] using p152_l77 i.1 i.2 p
abbrev ExactTagsForContinuousFunctions := @exercise_3_3_11 -- 160:67-70

theorem derivative_bound (d : DerivativesOn f g (Icc a b)) (k : ∀ x ∈ Icc a b, |g x| ≤ M)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : |f x-f y| ≤ M*|x-y| := by
  have t {u v : ℝ} (i : u ∈ Icc a b) (j : v ∈ Icc a b) (e : u < v) :
      |f v-f u| ≤ M*|v-u| := by
    obtain ⟨_,_,l,r⟩ := segmentIncrement ordConnected_Icc d i j e
    rw [r,abs_mul]; exact mul_le_mul_of_nonneg_right (k _ l) (abs_nonneg _)
  rcases lt_trichotomy x y with w|rfl|w
  · rw [abs_sub_comm,abs_sub_comm x]; exact t hx hy w
  · simp
  exact t hy hx w

theorem exercise_3_3_12 (d : DerivativesOn f g (Icc a b)) (k : ∀ x ∈ Icc a b, |g x| ≤ M)
    (p : Part a b) (h : p.tag f x) : |x-area f a b| ≤ M*(b-a)*p123_l17 p := by
  have u := exercise_3_3_11 (f := f) (fun x hx => (d x hx).continuousWithinAt) p
  have m := (abs_nonneg _).trans (k a (left_mem_Icc.mpr p.le))
  suffices ∀ {l r}, a ≤ l → r ≤ b → ∀ (q : Part l r) (s t), q.tag f s → q.tag f t →
      |s-t| ≤ M*(r-l)*p123_l17 q from this le_rfl le_rfl p _ _ h u
  intro l r L R q
  induction q with
  | point => intro s t i j; simp [show s = 0 from i,show t = 0 from j]
  | @cell l r e =>
    rintro _ _ ⟨s,i,rfl⟩ ⟨t,j,rfl⟩
    rw [← sub_mul,abs_mul,abs_of_pos (sub_pos.mpr e)]
    have z : |s-t| ≤ r-l := abs_le.mpr ⟨by linarith [i.1,j.2],by linarith [i.2,j.1]⟩
    exact mul_le_mul_of_nonneg_right ((derivative_bound d k (Icc_subset_Icc L R i)
      (Icc_subset_Icc L R j)).trans (mul_le_mul_of_nonneg_left z m)) (sub_nonneg.mpr e.le)
  | @join l c r p q i j =>
    rintro _ _ ⟨_,_,s,t,rfl⟩ ⟨_,_,s',t',rfl⟩
    rw [add_sub_add_comm,p123_l17]
    apply (abs_add_le _ _).trans
    apply (add_le_add (i L (q.le.trans R) _ _ s s') (j (L.trans p.le) R _ _ t t')).trans
    rw [show M*(r-l) = M*(c-l)+M*(r-c) by ring,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg m (sub_nonneg.mpr p.le)))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg m (sub_nonneg.mpr q.le)))
abbrev SampleErrorBoundByDerivativeAndMesh := @exercise_3_3_12 -- 160:71-78

theorem exercise_3_3_13 (e : a < b) (h : RI f a b) (k : ∀ x ∈ Icc a b, 0 ≤ f x) :
    0 ≤ area f a b ∧ ∀ x ∈ Icc a b, ContinuousWithinAt f (Icc a b) x → 0 < f x →
      0 < area f a b := by
  refine ⟨h.nonneg k,fun x hx C t => ?_⟩
  by_contra! w
  have H : EqOn (area f a) (fun _ => 0) (Icc a b) := by
    intro y hy
    obtain ⟨l,r⟩ := (proposition_5_2_2 hy.1 hy.2).1.mp h
    have L := l.nonneg (fun z hz => k z ⟨hz.1,hz.2.trans hy.2⟩)
    have R := r.nonneg (fun z hz => k z ⟨hy.1.trans hz.1,hz.2⟩)
    exact le_antisymm (by linarith [(theorem_3_3_9 l r).2]) L
  have D := (theorem_5_3_3 h).2 x hx C
  have Z := (hasDerivWithinAt_const x (Icc a b) (0:ℝ)).congr H (H hx)
  exact t.ne (UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc e x hx) Z D)
abbrev StrictPositivityAtOneContinuityPoint := @exercise_3_3_13 -- 160:79-82

theorem theorem_3_3_15 (i : DerivativesOn F f (Icc a b)) (j : DerivativesOn G g (Icc a b))
    (l : RI f a b) (r : RI g a b) :
    area (fun x => F x*g x) a b = F b*G b-F a*G a-area (fun x => G x*f x) a b := by
  have L := lemma_5_2_7 l.1 (f := F) (fun x hx => (i x hx).continuousWithinAt)
  have R := lemma_5_2_7 r.1 (f := G) (fun x hx => (j x hx).continuousWithinAt)
  have w := theorem_3_3_1 (l.mul R) (L.mul r)
  have k := corollary_3_3_13 (F := fun x => F x*G x) (fun x hx => (i x hx).mul (j x hx)) w.1
  rw [show (fun x => G x*f x) = (fun x => f x*G x) from funext fun _ => mul_comm _ _]
  linarith [w.2]
abbrev IntegrationByPartsWithIntegrableDerivatives := @theorem_3_3_15 -- 154:9-34

theorem theorem_3_3_16 (i : DerivativesOn F f (Icc a b)) (j : RI f a b)
    (w : ∀ x ∈ Icc a b, 0 ≤ f x) (k : ContinuousOn g (Icc a b)) :
    ∃ c ∈ Icc a b, area (fun x => F x*g x) a b = F a*area g a c+F b*area g c b := by
  have u := lemma_5_2_7 j.1 k
  have p := theorem_3_3_15 i (exercise_5_3_4 k (left_mem_Icc.mpr j.1)) j u
  obtain ⟨c,hc,r⟩ := theorem_3_3_7 (theorem_5_3_3 u).1 j w
  refine ⟨c,hc,?_⟩
  rw [p,r,corollary_3_3_13 i j,(point g a).2,(proposition_5_2_2 hc.1 hc.2).2 u]; ring
abbrev SecondMeanValueFromWeightedPrimitive := @theorem_3_3_16 -- 154:35-155:40

theorem p155_l30_counterexample :
    let g := fun _ : ℝ => (1:ℝ)
    area id 0 2 = id 2 * area g 1 2 ∧
      area id 0 2 ≠ id 2 * (area g 0 2 - area g 1 0) := by
  intro g
  have k := ((exercise_5_1_13 (show (0:ℝ) ≤ 2 by norm_num) _).mpr
    (example_3_1_2 (by norm_num))).2
  rw [k,(p188_l49 g 1 0).1]
  norm_num [g,(example_5_1_11 zero_le_one 1).2,(example_5_1_11 one_le_two 1).2,
    (example_5_1_11 (show (0:ℝ) ≤ 2 by norm_num) 1).2]
abbrev ReversingTheRemovedPrefixChangesItsSign := p155_l30_counterexample -- 155:24-34

theorem p155_l30_corrected (h : RI g a b) (k : c ∈ Icc a b) :
    area g a b - area g a c = area g c b := by
  linarith [(proposition_5_2_2 k.1 k.2).2 h]
abbrev RemoveForwardPrefixToGetSuffix := @p155_l30_corrected -- 155:24-40

theorem theorem_3_3_17 (i : DerivativesOn G g (Icc c d)) (j : RI g c d)
    (k : MapsTo G (Icc c d) (Icc a b)) (l : ContinuousOn f (Icc a b)) :
    Has (fun t => f (G t)*g t) c d (area f (G c) (G d)) := by
  have h : ContinuousOn G (Icc c d) := fun x hx => (i x hx).continuousWithinAt
  have w := (lemma_5_2_7 j.1 (l.comp h k)).mul j
  have p := exercise_5_3_4 l (k (left_mem_Icc.mpr j.1))
  have r := corollary_3_3_13 (F := area f (G c) ∘ G)
    (fun x hx => (p _ (k hx)).comp x (i x hx) k) w
  exact ⟨w,by simpa [Function.comp,(point f (G c)).2] using r⟩
abbrev SubstitutionWithIntegrableDerivative := @theorem_3_3_17 -- 155:43-156:14

end Trench.IntroductionToRealAnalysis.Chapter03

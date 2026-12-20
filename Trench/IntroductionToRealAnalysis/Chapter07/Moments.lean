import Trench.IntroductionToRealAnalysis.Chapter07.Iteration
import Trench.IntroductionToRealAnalysis.Chapter03.Criteria
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Set
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s : Set (X ι)} {t : Set (X κ)}
  {f : X ι → ℝ} {g : X κ → ℝ} {a b : X ι}

lemma gapCharacterization (h : Riemann s f) :
    ∀ ε : ℝ, 0 < ε → ∃ P, U s f P - L s f P < ε :=
  (proposition_10_1_12 h.1 h.2.1).mp h

lemma smallTag (r : Riemann s f) {P Q : Grid ι} {ε : ℝ}
    (l : U s f P - L s f P < ε) (k : P ⊆ Q) {x} (h : Tags s Q x) :
    dist (sample s Q f x) (RInt s f) < ε := by
  obtain ⟨a,b⟩ := bracketsTag r.2.1 h
  obtain ⟨v,_,w⟩ := bracket r.1 r.2.1 Q
  obtain ⟨m,n⟩ := proposition_10_1_5 r.1 r.2.1 k
  rw [Real.dist_eq,abs_lt]
  change -ε < sample s Q f x - lower s f ∧ sample s Q f x - lower s f < ε
  constructor <;> linarith [r.2.2]

lemma ignoredSum (t : Set (X κ)) (c : IsCompact t) (f : X ι → ℝ)
    (P : Grid ι) (Q : Grid κ) (A : Set ℝ → ℝ) :
    ProductSum s t (fun x _ => f x) A P Q = DarbouxSum s P f A * volume.real t := by
  unfold ProductSum p105_l03 DarbouxSum p092_l22
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (p092_l50 c Q).2,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (Block t Q j).Nonempty
  · have E : Function.uncurry (fun x (_ : X κ) => f x) '' (Block s P i ×ˢ Block t Q j) =
        f '' Block s P i := by
      ext y; constructor
      · rintro ⟨x,m,rfl⟩; exact ⟨x.1,m.1,rfl⟩
      rintro ⟨x,m,rfl⟩; exact ⟨(x,h.choose),⟨m,h.choose_spec⟩,rfl⟩
    rw [E]; ring
  simp [not_nonempty_iff_eq_empty.mp h]

open Lebl.BasicAnalysis1.Chapter05 (RI proposition_5_1_13)

private lemma liftGap {a b : ℝ} {f : ℝ → ℝ} (h : RI f a b) {ε : ℝ} (e : 0 < ε)
    (v : ℝ) (p : 0 ≤ v) :
    ∃ P, (U (segmentBox a b) (fun x => f (x 0)) P -
      L (segmentBox a b) (fun x => f (x 0)) P)*v < ε := by
  have small := (Chapter03.theorem_3_2_7 h.1 h.2.1).mp ((Chapter03.p124_l03 h.1).mpr h)
  have r := (p091_l07 h.1 f).2.2.1.mpr ((proposition_5_1_13 h.2.1).mpr small)
  obtain ⟨P,l⟩ := gapCharacterization r (ε/(v+1)) (by positivity)
  obtain ⟨a,b,c⟩ := bracket r.1 r.2.1 P
  exact ⟨P,by linarith [(lt_div_iff₀ (by positivity : 0 < v+1)).mp l]⟩

theorem exercise_7_1_30_a {a b c d : ℝ} {F G : ℝ → ℝ}
    (p : a < b) (w : c < d) (r : RI F a b) (q : RI G c d) :
    let R := crossBox (segmentBox a b) (segmentBox c d)
    Riemann R (fun x => F (x (.inl 0))) ∧ Riemann R (fun x => G (x (.inr 0))) := by
  intro R
  let f := fun x : Line => F (x 0)
  let g := fun x : Line => G (x 0)
  have lift (H : Line → Line → ℝ) (B : Limited R (flatten H))
      (gap : ∀ ε : ℝ, 0 < ε → ∃ P Q,
        ProductSum (segmentBox a b) (segmentBox c d) H sSup P Q -
        ProductSum (segmentBox a b) (segmentBox c d) H sInf P Q < ε) :
      Riemann R (flatten H) := by
    have k : ∀ i, Sum.elim (fun _ : Fin 1 => a) (fun _ : Fin 1 => c) i <
        Sum.elim (fun _ => b) (fun _ => d) i := by intro i; cases i; exact p; exact w
    have z : ∀ ε : ℝ, 0 < ε → ∃ P, U R (flatten H) P - L R (flatten H) P < ε := by
      intro ε e
      obtain ⟨P,Q,u⟩ := gap ε e
      obtain ⟨K,l,m⟩ := combineGrids P Q
      refine ⟨K,?_⟩
      rw [U,L,p105_l14 _ isCompact_Icc,p105_l14 _ isCompact_Icc,l,m]
      exact u
    unfold R segmentBox at *
    rw [boxCross] at B z ⊢
    obtain ⟨I,t⟩ := (theorem_7_1_12 k B).mpr z
    exact ((theorem_7_1_11 k).mp t).1
  obtain ⟨C,i,j⟩ := ((p091_l07 r.1 F).2.2.1.mpr r).2.1
  obtain ⟨D,l,m⟩ := ((p091_l07 q.1 G).2.2.1.mpr q).2.1
  constructor
  · refine lift (fun x _ => f x) ⟨C,i,fun x hx => j _ hx.1⟩ ?_
    intro ε e
    obtain ⟨P,u⟩ := liftGap r e (volume.real (segmentBox c d)) measureReal_nonneg
    exact ⟨P,∅,by rw [ignoredSum _ isCompact_Icc,ignoredSum _ isCompact_Icc,← sub_mul]; exact u⟩
  refine lift (flip (fun x _ => g x)) ⟨D,l,fun x hx => m _ hx.2⟩ ?_
  intro ε e
  obtain ⟨Q,u⟩ := liftGap q e (volume.real (segmentBox a b)) measureReal_nonneg
  exact ⟨∅,Q,by rw [swapSum,swapSum,ignoredSum _ isCompact_Icc,ignoredSum _ isCompact_Icc,
    ← sub_mul]; exact u⟩

theorem exercise_7_1_30_b {a b c d : ℝ} {F G : ℝ → ℝ}
    (p : a < b) (w : c < d) (r : RI F a b) (q : RI G c d) :
    Riemann (crossBox (segmentBox a b) (segmentBox c d))
      (fun x => F (x (.inl 0))*G (x (.inr 0))) := by
  obtain ⟨u,v⟩ := exercise_7_1_30_a p w r q
  rw [boxCross] at u v ⊢
  have region {α : Type} [Fintype α] {l h : X α} {H : X α → ℝ}
      (t : Riemann (Icc l h) H) : OnRegion (Icc l h) H :=
    ⟨l,h,Subset.rfl,(p096_l60 t (fun _ hx => indicator_of_mem hx _)).1⟩
  have t := (p125_l10 (theorem_7_1_27 (region u) (region v)) Subset.rfl).1
  exact (p096_l60 t (fun _ hx => (indicator_of_mem hx _).symm)).1

lemma pairedSample (q : IsCompact t) (P : Grid (ι ⊕ κ)) {u v}
    (hu : Tags s (lg P) u) (hv : Tags t (rg P) v) :
    ∃ w, Tags (crossBox s t) P w ∧
      sample (crossBox s t) P (tensor f g) w = sample s (lg P) f u * sample t (rg P) g v := by
  let w d := Sum.elim (u (splitCode P d).1) (v (splitCode P d).2)
  refine ⟨w,fun d h => ?_,?_⟩
  · rw [splitBlock] at h ⊢
    obtain ⟨x,hx⟩ := h
    exact ⟨hu _ ⟨_,hx.1⟩,hv _ ⟨_,hx.2⟩⟩
  unfold sample p448_l16
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp (splitCode P)]
  refine Finset.sum_congr (by ext; simp) ?_
  intro d _
  have m : MeasurePreserving (axes ι κ) := volume_measurePreserving_sumPiEquivProdPi _
  have e (S : Set (X ι × X κ)) : volume.real (axes ι κ ⁻¹' S) = volume.real S :=
    congrArg ENNReal.toReal (m.measure_preimage_equiv S)
  rw [splitBlock,e,p105_l23 _ _ (blockClosed q.isClosed _ _).measurableSet]
  simp only [tensor,w,Sum.elim_inl,Sum.elim_inr]
  ring

theorem exercise_7_1_30_c (r : Riemann s f) (q : Riemann t g) :
    RInt (crossBox s t) (tensor f g) = RInt s f * RInt t g := by
  have d := (exercise_10_4_12 r q).1
  by_contra ne
  let ε := dist (RInt (crossBox s t) (tensor f g)) (RInt s f*RInt t g)/2
  have e : 0 < ε := half_pos (dist_pos.mpr ne)
  have h : ContinuousAt (fun z : ℝ × ℝ => z.1*z.2) (RInt s f,RInt t g) := by fun_prop
  obtain ⟨δ,l,w⟩ := Metric.continuousAt_iff.mp h ε e
  obtain ⟨A,a⟩ := gapCharacterization r δ l
  obtain ⟨B,b⟩ := gapCharacterization q δ l
  obtain ⟨K,k,m⟩ := combineGrids A B
  obtain ⟨P,p⟩ := gapCharacterization d ε e
  let Q := P ∪ K
  have sl : A ⊆ lg Q := by
    rw [← k]; exact fun _ z => Finset.mem_preimage.mpr (Finset.mem_union_right _ (Finset.mem_preimage.mp z))
  have sr : B ⊆ rg Q := by
    rw [← m]; exact fun _ z => Finset.mem_preimage.mpr (Finset.mem_union_right _ (Finset.mem_preimage.mp z))
  obtain ⟨x,hx⟩ := tagsExist s (lg Q)
  obtain ⟨y,hy⟩ := tagsExist t (rg Q)
  obtain ⟨u,hu,v⟩ := pairedSample (f := f) (g := g) q.1 Q hx hy
  have i := smallTag d p (show P ⊆ Q from Finset.subset_union_left) hu
  have j : dist (sample (crossBox s t) Q (tensor f g) u) (RInt s f*RInt t g) < ε := by
    rw [v]
    exact w (x := (sample s (lg Q) f x,sample t (rg Q) g y))
      (by rw [Prod.dist_eq]; exact max_lt (smallTag r a sl hx) (smallTag q b sr hy))
  rw [dist_comm] at i
  have z := (dist_triangle _ _ _).trans_lt (add_lt_add i j)
  unfold ε at z
  linarith

lemma boxProduct (a b : X ι) (F : ι → ℝ → ℝ) :
    (∫ x in Icc a b, ∏ i, F i (x i)) = ∏ i, ∫ u in Icc (a i) (b i), F i u := by
  change (∫ x, ∏ i, F i (x i) ∂(Measure.pi fun _ : ι => (volume : Measure ℝ)).restrict (Icc a b)) = _
  rw [← pi_univ_Icc,Measure.restrict_pi_pi,integral_fintype_prod_eq_prod]

lemma coordinate (h : a ≤ b) (i : ι) (p : ℝ → ℝ) (m : ℝ)
    (w : (∫ u in Icc (a i) (b i), p u) = (b i-a i)*m) :
    (∫ x in Icc a b, p (x i)) = BoxVolume a b*m := by
  let F := fun j : ι => if j = i then p else fun _ => (1 : ℝ)
  have z (x : X ι) : (∏ j, F j (x j)) = p (x i) := by
    simp [F,ite_apply]
  have v (j : ι) : (∫ u in Icc (a j) (b j), F j u) =
      (b j-a j)*(if j = i then m else 1) := by
    by_cases e : j = i
    · simpa [F,e] using w
    simp [F,e,setIntegral_const,Real.volume_real_Icc_of_le (h j)]
  have k := boxProduct a b F
  simpa only [z,v,Finset.prod_mul_distrib,Fintype.prod_ite_eq',BoxVolume,p091_l17] using k

lemma linearMoment (h : a ≤ b) (c : X ι) :
    (∫ x in Icc a b, ∑ i, c i*x i) = BoxVolume a b/2 * ∑ i, c i*(a i+b i) := by
  rw [integral_finsetSum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    erw [integral_const_mul,coordinate h i id ((a i+b i)/2) (by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (h i)]
      change (∫ x in a i..b i, x) = _
      rw [integral_id]; ring)]
    ring
  exact fun i _ => (show Continuous (fun x : X ι => c i*x i) by fun_prop).continuousOn.integrableOn_compact
    isCompact_Icc

theorem exercise_7_2_19_a (h : a ≤ b) :
    let F := fun x : X ι => ∑ i, x i
    Riemann (Icc a b) F ∧ RInt (Icc a b) F = BoxVolume a b/2 * ∑ i, (a i+b i) := by
  intro F
  have r := theorem_10_1_15 (s := Icc a b) (f := F) isCompact_Icc (by unfold F; fun_prop)
  exact ⟨r,(bridge r).trans (by simpa [F] using linearMoment h (fun _ => 1))⟩

theorem exercise_7_2_19_b (h : a ≤ b) :
    let F := fun x : X ι => ∑ i, (x i)^2
    Riemann (Icc a b) F ∧ RInt (Icc a b) F =
      BoxVolume a b/3 * ∑ i, ((a i)^2+a i*b i+(b i)^2) := by
  intro F
  have r := theorem_10_1_15 (s := Icc a b) (f := F) isCompact_Icc (by unfold F; fun_prop)
  refine ⟨r,(bridge r).trans ?_⟩
  unfold F
  rw [integral_finsetSum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [coordinate h i (fun u => u^2) (((a i)^2+a i*b i+(b i)^2)/3) (by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (h i),integral_pow]
      norm_num; ring)]
    ring
  exact fun i _ => (show Continuous (fun x : X ι => (x i)^2) by fun_prop).continuousOn.integrableOn_compact
    isCompact_Icc

theorem exercise_7_2_19_c (h : a ≤ b) :
    let F := fun x : X ι => ∏ i, x i
    Riemann (Icc a b) F ∧ RInt (Icc a b) F =
      (1/2 : ℝ)^Fintype.card ι * ∏ i, ((b i)^2-(a i)^2) := by
  intro F
  have r := theorem_10_1_15 (s := Icc a b) (f := F) isCompact_Icc (by unfold F; fun_prop)
  refine ⟨r,(bridge r).trans ?_⟩
  have v (i : ι) : (∫ x in Icc (a i) (b i), x) = 1/2*((b i)^2-(a i)^2) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (h i),integral_id]
    ring
  simpa [v,Finset.prod_mul_distrib,F] using boxProduct a b (fun _ x => x)

abbrev IndependentCoordinateIntegrability := @exercise_7_1_30_a -- 472:16-29
abbrev MultiplyCoordinateLifts := @exercise_7_1_30_b -- 472:30-32
abbrev ConsistentlyPairedTags := @exercise_7_1_30_c -- 472:33-45
abbrev BoxCoordinateSum := @exercise_7_2_19_a -- 494:3-6
abbrev BoxSumOfSquares := @exercise_7_2_19_b -- 494:7-11
abbrev BoxCoordinateProduct := @exercise_7_2_19_c -- 494:12-14
end Trench.IntroductionToRealAnalysis.Chapter07

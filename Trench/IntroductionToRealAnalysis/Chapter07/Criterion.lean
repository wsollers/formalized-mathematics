import Trench.IntroductionToRealAnalysis.Chapter07.Refinement

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Set Filter
open scoped Topology Classical ENNReal
variable {ι : Type} [Fintype ι] {a b : X ι} {s : Set (X ι)} {f : X ι → ℝ} {I : ℝ}

lemma positiveCell (p : ∀ i, a i < b i) (P : Grid ι) {x} (hx : x ∈ Icc a b) :
    ∃ d, x ∈ Block (Icc a b) P d ∧ 0 < volume.real (Block (Icc a b) P d) := by
  let B := Block (Icc a b) P
  let F := {d // 0 < volume.real (B d)}
  let T := ⋃ d : F, B d.val
  have ct : IsClosed T := isClosed_iUnion_of_finite fun _ => blockClosed isClosed_Icc _ _
  have h : OpenBox a b ⊆ T := by
    intro y hy
    by_contra ey
    have o : IsOpen (OpenBox a b \ T) :=
      (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).sdiff ct
    have z := o.measure_pos volume (show (OpenBox a b \ T).Nonempty from ⟨y,hy,ey⟩)
    have n : ∀ᵐ u, ∀ d, volume.real (B d) ≤ 0 → u ∉ B d := by
      apply ae_all_iff.mpr; intro d
      by_cases e : volume.real (B d) ≤ 0
      · have fin := measure_ne_top_of_subset (show B d ⊆ Icc a b from fun _ v => v.1)
          isCompact_Icc.measure_lt_top.ne (μ := volume)
        exact (avoids ((measureReal_eq_zero_iff fin).mp (e.antisymm measureReal_nonneg))).mono
          fun _ k _ => k
      exact Eventually.of_forall fun _ q => False.elim (e q)
    haveI : NeZero (volume.restrict (OpenBox a b \ T)) :=
      ⟨fun h => z.ne' (by simpa [Measure.restrict_apply_univ] using congrArg (fun μ : Measure (X ι) => μ univ) h)⟩
    obtain ⟨u,hu,nu⟩ := ((ae_restrict_mem o.measurableSet).and
      (ae_restrict_of_ae n)).exists
    have w : u ∈ Icc a b :=
      ⟨fun i => (hu.1 i trivial).1.le,fun i => (hu.1 i trivial).2.le⟩
    exact hu.2 (mem_iUnion.mpr ⟨⟨code P u,lt_of_not_ge fun l =>
      nu _ l (inCell P w)⟩,inCell P w⟩)
  have k : x ∈ closure (OpenBox a b) := by
    rw [OpenBox,p091_l16,closure_pi_set]
    intro i _
    dsimp only; rw [closure_Ioo (p i).ne]
    exact ⟨hx.1 i,hx.2 i⟩
  obtain ⟨d,hd⟩ := mem_iUnion.mp (closure_minimal h ct k)
  exact ⟨d,hd,d.property⟩

theorem p451_l21 (p : ∀ i, a i < b i) (h : ¬ Limited (Icc a b) f)
    (P : Grid ι) (M : ℝ) (m : 0 < M) :
    ∃ u ∈ sums (Icc a b) f P, ∃ v ∈ sums (Icc a b) f P, M ≤ |u-v| := by
  obtain ⟨t,k⟩ := tagsExist (Icc a b) P
  let W := fun d => volume.real (Block (Icc a b) P d)
  let C := fun d => |f (t d)| + M / W d
  have nn (d) : 0 ≤ C d := by
    have : 0 ≤ W d := measureReal_nonneg
    unfold C; positivity
  by_contra! bad
  apply h
  refine ⟨∑ d, C d,Finset.sum_nonneg fun d _ => nn d,fun x hx => ?_⟩
  obtain ⟨d,u,v⟩ := positiveCell p P hx
  let r := Function.update t d x
  have l : Tags (Icc a b) P r := by
    intro i hi
    by_cases e : i = d
    · simpa [r,e] using u
    simpa [r,e] using k i hi
  have j := bad _ ⟨r,l,rfl⟩ _ ⟨t,k,rfl⟩
  have e : sample (Icc a b) P f r - sample (Icc a b) P f t = (f x-f (t d))*W d := by
    unfold sample p448_l16
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single d]
    · simp [r,W,sub_mul]
    · intro i _ ne; simp [r,ne]
    simp
  rw [e,abs_mul,abs_of_pos (show 0 < W d from v)] at j
  have j' := (lt_div_iff₀ (show 0 < W d from v)).mpr j
  apply le_trans _ (Finset.single_le_sum (f := C) (fun i _ => nn i) (Finset.mem_univ d))
  unfold C
  linarith [abs_sub_abs_le_abs_sub (f x) (f (t d))]

theorem theorem_7_1_3 (p : ∀ i, a i < b i) (h : ¬ Limited (Icc a b) f) :
    ¬ ∃ z, Tagged (Icc a b) f z := by
  rintro ⟨z,t⟩
  obtain ⟨δ,d,k⟩ := t 1 one_pos
  obtain ⟨P,r⟩ := fineGrid (s := Icc a b) isCompact_Icc d
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,l⟩ := p451_l21 p h P 2 (by norm_num)
  exact l.not_gt (abs_lt.mpr (by constructor <;> linarith [abs_lt.mp (k P r u hu),abs_lt.mp (k P r v hv)]))

abbrev p453_l13 := @proposition_10_1_2
abbrev p453_l20 := @proposition_10_1_6

theorem theorem_7_1_7 (c : IsCompact s) (h : Limited s f) : lower s f ≤ upper s f :=
  (bracket c h ∅).2.1

theorem theorem_7_1_8 (p : ∀ i, a i < b i) (t : Tagged (Icc a b) f I) :
    lower (Icc a b) f = I ∧ upper (Icc a b) f = I := by
  have h : Limited (Icc a b) f := Classical.byContradiction fun k => theorem_7_1_3 p k ⟨I,t⟩
  have est (ε : ℝ) (e : 0 < ε) :
      I - ε ≤ lower (Icc a b) f ∧ upper (Icc a b) f ≤ I + ε := by
    obtain ⟨δ,d,k⟩ := t ε e
    obtain ⟨P,r⟩ := fineGrid (s := Icc a b) isCompact_Icc d
    obtain ⟨l,_,u⟩ := bracket isCompact_Icc h P
    constructor
    · apply le_trans _ l
      apply (theorem_7_1_5_b isCompact_Icc h P).2
      rintro _ ⟨x,hx,rfl⟩
      linarith [abs_lt.mp (k P r x hx)]
    apply u.trans
    apply (theorem_7_1_5_a isCompact_Icc h P).2
    rintro _ ⟨x,hx,rfl⟩
    linarith [abs_lt.mp (k P r x hx)]
  have l : I ≤ lower (Icc a b) f := le_of_not_gt fun e => by
    linarith [(est _ (half_pos (sub_pos.mpr e))).1]
  have u : upper (Icc a b) f ≤ I := le_of_not_gt fun e => by
    linarith [(est _ (half_pos (sub_pos.mpr e))).2]
  have w := theorem_7_1_7 isCompact_Icc h
  exact ⟨(w.trans u).antisymm l,u.antisymm (l.trans w)⟩

theorem lemma_7_1_9 (p : ∀ i, a i < b i) (h : Limited (Icc a b) f)
    {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P, Fine (Icc a b) P δ →
      let s := Icc a b
      upper s f ≤ U s f P ∧ U s f P < upper s f + ε ∧
      L s f P ≤ lower s f ∧ lower s f - ε < L s f P := by
  let s := Icc a b
  obtain ⟨_,⟨Q,rfl⟩,u⟩ := exists_lt_of_csInf_lt (s := range (U s f))
    (range_nonempty _) (show upper s f < upper s f + ε/2 by linarith)
  obtain ⟨_,⟨R,rfl⟩,l⟩ := exists_lt_of_lt_csSup (s := range (L s f))
    (range_nonempty _) (show lower s f - ε/2 < lower s f by linarith)
  obtain ⟨M,m,bnd⟩ := h
  let C := 1 + |cost a b M Q| + |cost a b M R|
  have c : 0 < C := by unfold C; positivity
  let δ := ε/2/C
  have d : 0 < δ := by unfold δ; positivity
  have v : C * δ = ε/2 := mul_div_cancel₀ _ c.ne'
  have h : Limited s f := ⟨M,m,bnd⟩
  refine ⟨δ,d,fun P k => ?_⟩
  have r : MeshLE s P δ := fun i x hx y hy => (k i x hx y hy).le
  obtain ⟨a₁,_,a₂⟩ := bracket isCompact_Icc h P
  refine ⟨a₂,?_,a₁,?_⟩
  · have w : cost a b M Q ≤ C := by
      unfold C; linarith [le_abs_self (cost a b M Q),abs_nonneg (cost a b M R)]
    have z := (proposition_10_1_5 isCompact_Icc h (show Refines Q (P ∪ Q) from
      Finset.subset_union_right)).2
    linarith [(lemma_7_1_6 p m bnd d r Q).2.1,mul_le_mul_of_nonneg_right w d.le]
  have w : cost a b M R ≤ C := by
    unfold C; linarith [le_abs_self (cost a b M R),abs_nonneg (cost a b M Q)]
  have z := (proposition_10_1_5 isCompact_Icc h (show Refines R (P ∪ R) from
    Finset.subset_union_right)).1
  linarith [(lemma_7_1_6 p m bnd d r R).2.2.2,mul_le_mul_of_nonneg_right w d.le]

theorem theorem_7_1_10 (p : ∀ i, a i < b i) (h : Limited (Icc a b) f)
    (l : lower (Icc a b) f = I) (u : upper (Icc a b) f = I) : Tagged (Icc a b) f I := by
  intro ε e
  obtain ⟨δ,d,k⟩ := lemma_7_1_9 p h e
  refine ⟨δ,d,fun P r t ht => abs_lt.mpr ?_⟩
  obtain ⟨_,m,_,n⟩ := k P r
  constructor <;> linarith [bracketsTag h ht]

theorem theorem_7_1_11 (p : ∀ i, a i < b i) :
    Tagged (Icc a b) f I ↔ Riemann (Icc a b) f ∧ RInt (Icc a b) f = I := by
  constructor
  · intro t
    obtain ⟨l,u⟩ := theorem_7_1_8 p t
    exact ⟨⟨isCompact_Icc,Classical.byContradiction fun k => theorem_7_1_3 p k ⟨I,t⟩,l.trans u.symm⟩,l⟩
  rintro ⟨r,l⟩
  exact theorem_7_1_10 p r.2.1 l (r.2.2.symm.trans l)

theorem theorem_7_1_12 (p : ∀ i, a i < b i) (h : Limited (Icc a b) f) :
    (∃ z, Tagged (Icc a b) f z) ↔
      ∀ ε : ℝ, 0 < ε → ∃ P, U (Icc a b) f P - L (Icc a b) f P < ε := by
  simp_rw [theorem_7_1_11 p]
  simp [← proposition_10_1_12 isCompact_Icc h]

theorem theorem_7_1_13 (p : ∀ i, a i < b i) (c : ContinuousOn f (Icc a b)) :
    Tagged (Icc a b) f (RInt (Icc a b) f) :=
  (theorem_7_1_11 p).mpr ⟨theorem_10_1_15 isCompact_Icc c,rfl⟩

abbrev exercise_7_1_7 := @lemma_7_1_6
abbrev exercise_7_1_8 := @theorem_7_1_7
abbrev exercise_7_1_9 := @theorem_7_1_8
abbrev exercise_7_1_10 := @lemma_7_1_9
abbrev exercise_7_1_11 := @theorem_7_1_10
abbrev exercise_7_1_12 := @theorem_7_1_12
abbrev ArbitrarySampleSeparation := @p451_l21 -- 451:21-452:19
abbrev UnboundedOnFullBox := @theorem_7_1_3 -- 451:18-20
abbrev GlobalGridBounds := @p453_l13 -- 453:13-19
abbrev GlobalEnvelopeBounds := @p453_l20 -- 453:20-31
abbrev DarbouxOrdering := @theorem_7_1_7 -- 456:40-48
abbrev TagsForceBothEnvelopes := @theorem_7_1_8 -- 456:50-61
abbrev FineSumsApproachEnvelopes := @lemma_7_1_9 -- 457:3-19
abbrev EnvelopeAgreementForcesTags := @theorem_7_1_10 -- 457:21-33
abbrev TaggedDarbouxEquivalence := @theorem_7_1_11 -- 457:34-42
abbrev ArbitrarilySmallGridGaps := @theorem_7_1_12 -- 457:45-49
abbrev ContinuousTaggedIntegral := @theorem_7_1_13 -- 457:52-458:38
abbrev LowerRefinementCost := @exercise_7_1_7 -- 470:56-57
abbrev CompareMultipleEnvelopes := @exercise_7_1_8 -- 470:58-59
abbrev IdentifyBothLimits := @exercise_7_1_9 -- 470:60-61
abbrev ApproximateByEveryFineGrid := @exercise_7_1_10 -- 470:62-63
abbrev RecoverCommonValue := @exercise_7_1_11 -- 470:64-65
abbrev SingleGridTest := @exercise_7_1_12 -- 470:66-67
end Trench.IntroductionToRealAnalysis.Chapter07

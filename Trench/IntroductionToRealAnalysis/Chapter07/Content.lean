import Trench.IntroductionToRealAnalysis.Chapter07.Criterion
import Trench.IntroductionToRealAnalysis.Chapter07.BoxProducts

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Boxes MeasureTheory Set Filter Bornology
open scoped Topology Classical ENNReal
variable {ι : Type} [Fintype ι] {s t u : Set (X ι)} {a b : X ι} {f : X ι → ℝ}

def definition_7_1_14 (s : Set (X ι)) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ (a b : ℕ → X ι) (F : Finset ℕ),
    (∀ i ∈ F, a i ≤ b i) ∧ s ⊆ ⋃ i ∈ F, Icc (a i) (b i) ∧
    ∑ i ∈ F, volume (Icc (a i) (b i)) < ε
abbrev Small := @definition_7_1_14

lemma Small.data (z : Small s) : IsBounded s ∧ volume (closure s) = 0 := by
  have cover (ε : ℝ≥0∞) (e : 0 < ε) : ∃ K, IsCompact K ∧ closure s ⊆ K ∧ volume K < ε := by
    obtain ⟨a,b,F,_,k,r⟩ := z ε e
    have c := F.isCompact_biUnion (f := fun i => Icc (a i) (b i)) fun _ _ => isCompact_Icc
    exact ⟨_,c,closure_minimal k c.isClosed,(measure_biUnion_finset_le _ _).trans_lt r⟩
  obtain ⟨K,c,h,_⟩ := cover 1 one_pos
  refine ⟨c.isBounded.subset (subset_closure.trans h),le_bot_iff.mp (le_of_not_gt fun e => ?_)⟩
  obtain ⟨T,_,l,r⟩ := cover _ e
  exact r.not_ge (measure_mono l)

lemma Small.null (z : Small s) : volume s = 0 := measure_mono_null subset_closure z.data.2

variable [Nonempty ι]

lemma small_iff : Small s ↔ IsBounded s ∧ volume (closure s) = 0 := by
  refine ⟨Small.data,?_⟩
  rintro ⟨b,h⟩ ε e
  have n : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨J,F,u,v,p,k,l⟩ := nullCover b.isCompact_closure h
    (ENNReal.toReal_pos (lt_min e one_pos).ne' n)
  have S : ∑ i ∈ F, volume (Icc (u i) (v i)) < ε := by
    rw [show ∑ i ∈ F, volume (Icc (u i) (v i)) =
        ENNReal.ofReal (∑ i ∈ F, volume.real (Icc (u i) (v i))) by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
      exact Finset.sum_congr rfl fun i _ => (ofReal_measureReal isCompact_Icc.measure_lt_top.ne).symm]
    exact ((ENNReal.ofReal_lt_iff_lt_toReal (Finset.sum_nonneg fun _ _ => measureReal_nonneg) n).mpr
      l).trans_le (min_le_left _ _)
  let q (c : J → X ι) (m : ℕ) := if h : m < F.card then c (F.equivFin.symm ⟨m,h⟩) else 0
  refine ⟨q u,q v,Finset.range F.card,fun i m => ?_,fun z m => ?_,?_⟩
  · simp only [q,dif_pos (Finset.mem_range.mp m)]
    exact p _ (Subtype.coe_prop _)
  · obtain ⟨i,w,m⟩ := mem_iUnion₂.mp (k (subset_closure m))
    exact mem_iUnion₂.mpr ⟨F.equivFin ⟨i,w⟩,Finset.mem_range.mpr (Fin.is_lt _),by simpa [q] using m⟩
  · rw [← Finset.sum_coe_sort F (fun i => volume (Icc (u i) (v i))),← F.equivFin.symm.sum_comp] at S
    rw [Finset.sum_range]
    convert S using 2 with i
    simp [q]

theorem example_7_1_3 (k : s.Finite) : Small s :=
  small_iff.mpr ⟨k.isBounded,by rw [k.isClosed.closure_eq]; exact k.countable.measure_zero _⟩

theorem exercise_7_1_14_a (p : Small s) (q : Small t) : Small (s ∪ t) :=
  small_iff.mpr ⟨p.data.1.union q.data.1,by rw [closure_union]; exact measure_union_null p.data.2 q.data.2⟩

theorem exercise_7_1_14_b (p : Small s) (k : t ⊆ s) : Small t :=
  fun ε e => by
    obtain ⟨a,b,F,q,h,l⟩ := p ε e
    exact ⟨a,b,F,q,k.trans h,l⟩

theorem exercise_7_1_14_c (p : Small s) : Small (closure s) :=
  small_iff.mpr ⟨p.data.1.closure,by rw [closure_closure]; exact p.data.2⟩

theorem lemma_7_1_15 {α : Type} [Finite α] (S : α → Set (X ι)) (p : ∀ i, Small (S i)) :
    Small (⋃ i, S i) := by
  have h : ∀ F : Finset α, Small (⋃ i ∈ F, S i) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simpa using example_7_1_3 (finite_empty : (∅ : Set (X ι)).Finite)
    | @insert a F _ ih => simpa using exercise_7_1_14_a (p a) ih
  letI := Fintype.ofFinite α
  simpa using h Finset.univ

theorem exercise_7_1_15 (h : p447_l09 a b) : Small (Icc a b) := by
  obtain ⟨i,e⟩ := h
  refine small_iff.mpr ⟨isCompact_Icc.isBounded,?_⟩
  rw [isClosed_Icc.closure_eq]
  exact measure_mono_null (fun x hx => (hx.2 i).antisymm (e.ge.trans (hx.1 i)))
    (Measure.pi_hyperplane (fun _ => (volume : Measure ℝ)) i (b i))

theorem exercise_7_1_13 :
    let E := range fun x : Fin 2 → ℤ => fun i => (x i : ℝ)
    E.Countable ∧ E.Infinite ∧ ¬ Small E := by
  intro E
  have u : ¬ IsBounded E := by
    intro b
    obtain ⟨x,y,h⟩ := enclose b
    obtain ⟨n,k⟩ := exists_int_gt (y 0)
    exact k.not_ge ((h (mem_range_self (fun _ => n))).2 0)
  exact ⟨countable_range _,fun e => u e.isBounded,fun e => u e.data.1⟩

theorem theorem_7_1_16 (c : IsCompact s) (h : Limited s f) (z : Small t)
    (k : ContinuousOn f (s \ t)) : Riemann s f :=
  exceptNull c h isClosed_closure z.data.2
    (k.mono (fun _ h => ⟨h.1,fun m => h.2 (subset_closure m)⟩))

theorem example_7_1_6 :
    Riemann (Icc (0 : X (Fin 2)) 1) (fun x => if x 0 < x 1 then x 0+x 1 else 5) := by
  apply ofRegular isCompact_Icc
  · refine ⟨5,by norm_num,fun x hx => ?_⟩
    have a : 0 ≤ x 0 := hx.1 0
    have b : 0 ≤ x 1 := hx.1 1
    have c : x 0 ≤ 1 := hx.2 0
    have d : x 1 ≤ 1 := hx.2 1
    dsimp only; split <;> rw [abs_le] <;> constructor <;> linarith
  filter_upwards [avoids (graphNull id continuous_id)] with x hx _
  have ne : x 1 ≠ x 0 := hx
  apply ContinuousAt.continuousWithinAt
  rcases ne.lt_or_gt with l|l
  · apply (continuousAt_const (y := (5 : ℝ))).congr
    filter_upwards [(isOpen_lt (continuous_apply (A := fun _ : Fin 2 => ℝ) 1) (continuous_apply (A := fun _ : Fin 2 => ℝ) 0)).mem_nhds l]
      with y hy using (if_neg (not_lt_of_ge (le_of_lt hy))).symm
  apply (show ContinuousAt (fun y : X (Fin 2) => y 0+y 1) x by fun_prop).congr
  filter_upwards [(isOpen_lt (continuous_apply (A := fun _ : Fin 2 => ℝ) 0) (continuous_apply (A := fun _ : Fin 2 => ℝ) 1)).mem_nhds l]
    with y hy using (if_pos hy).symm

abbrev definition_7_1_17 := @OnRegion
abbrev p462_l31 := @RegionInt
abbrev definition_7_1_18 := @Boxes.Content

theorem theorem_7_1_19 (b : IsBounded s) (h : Limited s f) (z : Small t)
    (k : ContinuousOn f (s \ t)) (v : Small (frontier s)) : OnRegion s f := by
  apply (regionChar (fromBoundary b v.null)).mpr
  refine ⟨h,?_⟩
  filter_upwards [avoids z.data.2] with x hx w
  exact (k x ⟨w,fun u => hx (subset_closure u)⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (show tᶜ ∈ 𝓝 x from mem_nhds_iff.mpr ⟨_,compl_subset_compl.mpr subset_closure,
        isClosed_closure.isOpen_compl,hx⟩)))

def definition_7_1_20 (s : Set (X (Fin n))) :=
  1 < n ∧ ∃ m : ℕ, 0 < m ∧ m < n ∧ ∃ (D : Set (X (Fin m))) (G : X (Fin m) → X (Fin n)),
    IsCompact D ∧ (∀ x ∈ D, ContDiffAt ℝ 1 G x) ∧ G '' D = s

def p463_l30 (s : Set (X (Fin n))) :=
  1 < n ∧ ∃ (D : Set (X (Fin 1))) (G : X (Fin 1) → X (Fin n)),
    IsCompact D ∧ (∀ x ∈ D, ContDiffAt ℝ 1 G x) ∧ G '' D = s

theorem theorem_7_1_21 {n : ℕ} {S : Set (X (Fin n))} (v : definition_7_1_20 S) :
    Small S := by
  obtain ⟨hn,m,_,hm,D,G,c,h,rfl⟩ := v
  letI : NeZero n := ⟨by omega⟩
  have comp := c.image_of_continuousOn (show ContinuousOn G D from
    fun x hx => (h x hx).continuousAt.continuousWithinAt)
  refine small_iff.mpr ⟨comp.isBounded,?_⟩
  rw [comp.isClosed.closure_eq]
  let pad := fun (x : X (Fin m)) (i : Fin n) => if e : i.val < m then x ⟨i,e⟩ else 0
  let take := fun (y : X (Fin n)) (j : Fin m) => y (Fin.castLE hm.le j)
  have inv (x) : take (pad x) = x := by ext j; simp [take,pad]
  have z : volume (pad '' D) = 0 := by
    apply measure_mono_null _ (Measure.pi_hyperplane (fun _ => (volume : Measure ℝ)) (⟨m,hm⟩ : Fin n) 0)
    rintro _ ⟨x,_,rfl⟩; simp [pad]
  have diff : DifferentiableOn ℝ (G ∘ take) (pad '' D) := by
    rintro _ ⟨x,hx,rfl⟩
    have k : DifferentiableAt ℝ G (take (pad x)) := by
      rw [inv]; exact (h x hx).differentiableAt one_ne_zero
    exact (k.comp _ (show DifferentiableAt ℝ take (pad x) by unfold take; fun_prop)).differentiableWithinAt
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume diff z)
  rintro _ ⟨x,hx,rfl⟩; exact ⟨pad x,mem_image_of_mem _ hx,by simp [inv]⟩

theorem theorem_7_1_22 {n : ℕ} [NeZero n] {S T : Set (X (Fin n))} {F : X (Fin n) → ℝ}
    {α : Type} [Finite α] (A : α → Set (X (Fin n))) (p : ∀ i, definition_7_1_20 (A i))
    (v : frontier S ⊆ ⋃ i, A i) (b : IsBounded S) (h : Limited S F)
    (z : Small T) (k : ContinuousOn F (S \ T)) : OnRegion S F :=
  theorem_7_1_19 b h z k (exercise_7_1_14_b (lemma_7_1_15 A fun i => theorem_7_1_21 (p i)) v)

theorem example_7_1_9 :
    definition_7_1_20 {x : X (Fin 4) | 0 ≤ x ∧ x 0+x 1 = 1 ∧ x 2+x 3 = 1} := by
  refine ⟨by decide,2,by decide,by decide,Icc 0 1,
    fun u => ![u 0,1-u 0,u 1,1-u 1],isCompact_Icc,fun x _ => ?_,?_⟩
  · rw [contDiffAt_pi]; intro i; fin_cases i <;> simp <;> fun_prop
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨fun i => ?_,by simp,by simp⟩
    fin_cases i <;> simp [sub_nonneg,show u 0 ≤ 1 from hu.2 0,show u 1 ≤ 1 from hu.2 1,
      show 0 ≤ u 0 from hu.1 0,show 0 ≤ u 1 from hu.1 1]
  rintro ⟨k,e,d⟩
  refine ⟨![x 0,x 2],⟨fun i => ?_,fun i => ?_⟩,?_⟩
  · fin_cases i <;> simp [show 0 ≤ x 0 from k 0,show 0 ≤ x 2 from k 2]
  · fin_cases i <;> simp <;> linarith [show 0 ≤ x 1 from k 1,show 0 ≤ x 3 from k 3]
  ext i; fin_cases i <;> simp <;> linarith

abbrev ArbitrarilySmallFiniteBoxCovers := @definition_7_1_14 -- 458:43-56
abbrev FiniteCloudNull := @example_7_1_3 -- 458:57-63
abbrev FiniteUnionNull := @lemma_7_1_15 -- 460:15-15
abbrev ExceptionalSetCriterion := @theorem_7_1_16 -- 460:18-461:53
abbrev DiagonalJumpIntegrable := @example_7_1_6 -- 462:3-21
abbrev IntegrableByZeroExtension := @definition_7_1_17 -- 462:24-39
abbrev IntegralOfZeroExtension := @p462_l31 -- 462:31-39
abbrev IntegrateOneForContent := @definition_7_1_18 -- 463:8-16
abbrev SmallBoundaryAndExceptions := @theorem_7_1_19 -- 463:17-25
abbrev SmoothCompactParametricImage := @definition_7_1_20 -- 463:28-30
abbrev OneParameterCurve := @p463_l30 -- 463:30-30
abbrev ComplementaryPairsSurface := @example_7_1_9 -- 464:3-18
abbrev LowerDimensionHasZeroContent := @theorem_7_1_21 -- 464:19-61
abbrev FiniteSurfaceBoundary := @theorem_7_1_22 -- 465:3-5
abbrev UnboundedIntegerLattice := @exercise_7_1_13 -- 470:68-69
abbrev TwoNullSets := @exercise_7_1_14_a -- 470:70-73
abbrev NullityInherited := @exercise_7_1_14_b -- 470:74-75
abbrev ClosurePreservesZeroContent := @exercise_7_1_14_c -- 470:76-77
abbrev FlatBoxHasZeroContent := @exercise_7_1_15 -- 470:78-79
end Trench.IntroductionToRealAnalysis.Chapter07

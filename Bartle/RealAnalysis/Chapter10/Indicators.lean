import Bartle.RealAnalysis.Chapter10.Measurability

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Real Filter Topology MeasureTheory
open scoped Classical
variable {a b c d M : ℝ} {f g h : ℝ → ℝ} {u : ℕ → ℝ → ℝ}

theorem hint_10_4_13_a {v : ℕ → ℝ → ℝ} (H : ∀ n, Steps (u n) (Icc a b))
    (K : ∀ n, Steps (v n) (Icc a b))
    (T : ∀ᵐ x ∂localVol a b, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (R : ∀ᵐ x ∂localVol a b, Tendsto (fun n => v n x) atTop (𝓝 (g x))) :
    (∀ n, Steps (fun x => max (u n x) (v n x)) (Icc a b) ∧ Steps (fun x => min (u n x) (v n x)) (Icc a b)) ∧
    ∀ᵐ x ∂localVol a b, Tendsto (fun n => max (u n x) (v n x)) atTop (𝓝 (max (f x) (g x))) ∧
      Tendsto (fun n => min (u n x) (v n x)) atTop (𝓝 (min (f x) (g x))) := by
  refine ⟨fun n => ⟨refineSteps max (H n) (K n),refineSteps min (H n) (K n)⟩,?_⟩
  filter_upwards [T,R] with x i j using ⟨i.max j,i.min j⟩

theorem exercise_10_4_13_a (_ : a < b) (H : BookMeas f a b) (K : BookMeas g a b) :
    BookMeas (fun x => max (f x) (g x)) a b ∧ BookMeas (fun x => min (f x) (g x)) a b := by
  obtain ⟨u,h,T⟩ := H; obtain ⟨v,k,R⟩ := K
  obtain ⟨S,U⟩ := hint_10_4_13_a h k T R
  exact ⟨⟨_,fun n => (S n).1,U.mono fun _ i => i.1⟩,⟨_,fun n => (S n).2,U.mono fun _ i => i.2⟩⟩

theorem exercise_10_4_13_b (p : a < b) (H : BookMeas f a b) (K : BookMeas g a b) (J : BookMeas h a b) :
    BookMeas (fun x => middle (f x) (g x) (h x)) a b :=
  (exercise_10_4_13_a p (exercise_10_4_13_a p (exercise_10_4_13_a p H K).1 (exercise_10_4_13_a p K J).1).2
    (exercise_10_4_13_a p J H).1).2

theorem boundedMeas (p : a < b) (H : BookMeas f a b) (B : ∀ x ∈ Icc a b, |f x| ≤ M) : Leb f a b :=
  (p302_l35 p).mpr ((integrable_const (μ := localVol a b) M).mono' ((measBridge p).mp H)
    ((ae_restrict_mem measurableSet_Icc).mono fun x i => by simpa using B x i))

theorem exercise_10_4_14_a (p : a < b) (H : ∀ n, BookMeas (u n) a b) (B : ∀ n x, x ∈ Icc a b → |u n x| ≤ M)
    (T : ∀ᵐ x ∂localVol a b, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : BookMeas f a b := by
  have G n := (boundedMeas p (H n) (B n)).1
  obtain ⟨L,k,_⟩ := theorem_10_4_5 (I := closed a b p) (f := f) (u := u) (v := fun n => GI (u n) a b)
    (fun n => (finiteValue p).mpr ((G n).val p.le)) T ((finiteValue p).mpr (constG (-M) a b))
    ((finiteValue p).mpr (constG M a b)) (fun n => (ae_restrict_mem measurableSet_Icc).mono fun _ i => abs_le.mp (B n _ i))
  exact theorem_10_4_11 p ⟨L,(finiteValue p).mp k⟩

theorem exercise_10_4_14_b (H : ∀ n, BookMeas (u n) a b) :
    ∀ n, BookMeas (arctan ∘ u n) a b ∧ ∀ x, |arctan (u n x)| ≤ π/2 := fun n =>
  ⟨theorem_10_4_9_b (H n) continuous_arctan,fun x => abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩⟩

theorem exercise_10_4_14_c (p : a < b) (H : ∀ n, BookMeas (u n) a b)
    (T : ∀ᵐ x ∂localVol a b, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : BookMeas f a b := by
  have A := exercise_10_4_14_b H
  have K := exercise_10_4_14_a p (f := arctan ∘ f) (u := fun n => arctan ∘ u n)
    (fun n => (A n).1) (fun n x _ => (A n).2 x) (T.mono fun _ i => continuous_arctan.continuousAt.tendsto.comp i)
  obtain ⟨s,B,U⟩ := K
  refine ⟨fun n => tan ∘ s n,fun n => ?_,?_⟩
  · obtain ⟨o,J,j,E,V⟩ := B n; refine ⟨o,J,j,E,fun I i => ?_⟩
    obtain ⟨m,c,w⟩ := V I i; exact ⟨m,tan c,fun _ l => congrArg tan (w _ l)⟩
  filter_upwards [U] with t i; simpa [Function.comp_def] using (continuousAt_tan.mpr (cos_arctan_pos (f t)).ne').tendsto.comp i

/-- Subset membership is explicit; complements below are relative to the interval. -/
def InSigma (E : Set ℝ) (a b : ℝ) := E ⊆ Icc a b ∧ BookMeas (elementary E) a b
def measureB (E : Set ℝ) (a b : ℝ) := GI (elementary E) a b
variable {E F : Set ℝ} {U V : ℕ → Set ℝ}

theorem indBounds (E : Set ℝ) (x : ℝ) : 0 ≤ elementary E x ∧ elementary E x ≤ 1 := by
  simp [elementary,Set.indicator]; split_ifs <;> norm_num

theorem exercise_10_4_15_a (p : a < b) (s : E ⊆ Icc a b) : InSigma E a b ↔ G (elementary E) a b := by
  refine ⟨fun h => (boundedMeas (M := 1) p h.2 (fun x _ => ?_)).1,fun h => ⟨s,theorem_10_4_11 p h⟩⟩
  rw [abs_of_nonneg (indBounds _ _).1]; exact (indBounds _ _).2

theorem exercise_10_4_15_b (p : a < b) (i : a ≤ c) (j : c ≤ d) (k : d ≤ b) : InSigma ∅ a b ∧
    InSigma (Icc c d) a b ∧ InSigma (Ico c d) a b ∧ InSigma (Ioc c d) a b ∧ InSigma (Ioo c d) a b := by
  have W {I : Set ℝ} (s : Ioo c d ⊆ I) (r : I ⊆ Icc c d) :=
    (exercise_10_4_15_a p (r.trans (Icc_subset_Icc i k))).mpr ⟨_,theorem_10_1_3 p (lemma_7_2_4 i j k s r)⟩
  exact ⟨⟨empty_subset _,(measBridge p).mpr (by simpa [elementary] using (aestronglyMeasurable_const (b := (0:ℝ)) (μ := localVol a b)))⟩,W Ioo_subset_Icc_self Subset.rfl,
    W Ioo_subset_Ico_self Ico_subset_Icc_self,W Ioo_subset_Ioc_self Ioc_subset_Icc_self,W Subset.rfl Ioo_subset_Icc_self⟩

theorem hint_10_4_15_c : EqOn (elementary (Icc a b \ E)) (fun x => 1-elementary E x) (Icc a b) := by
  intro x i; by_cases j : x ∈ E <;> simp [elementary,i,j]

theorem exercise_10_4_15_c (p : a < b) (s : E ⊆ Icc a b) : InSigma E a b ↔ InSigma (Icc a b \ E) a b := by
  have V {S : Set ℝ} (h : InSigma S a b) := (exercise_10_4_15_a p (diff_subset (t := S))).mpr
    ((G.sub ⟨_,constG 1 a b⟩ ((exercise_10_4_15_a p h.1).mp h)).congr hint_10_4_15_c.symm)
  have eq : Icc a b \ (Icc a b \ E) = E := by
    ext t; simp only [mem_diff]; exact ⟨fun h => by by_contra k; exact h.2 ⟨h.1,k⟩,fun h => ⟨s h,fun k => k.2 h⟩⟩
  exact ⟨V,fun h => eq ▸ V h⟩

theorem hint_10_4_15_d (E F : Set ℝ) : elementary (E ∪ F) = (fun x => max (elementary E x) (elementary F x)) ∧
    elementary (E ∩ F) = (fun x => min (elementary E x) (elementary F x)) := by
  constructor <;> funext t <;> by_cases i : t ∈ E <;> by_cases j : t ∈ F <;> norm_num [elementary,i,j]

theorem exercise_10_4_15_d (p : a < b) (i : InSigma E a b) (j : InSigma F a b) :
    InSigma (E ∪ F) a b ∧ InSigma (E ∩ F) a b ∧ InSigma (E \ F) a b := by
  have X {R : Set ℝ} (k : InSigma R a b) : InSigma (E ∩ R) a b :=
    ⟨inter_subset_left.trans i.1,by rw [(hint_10_4_15_d ..).2]; exact (exercise_10_4_13_a p i.2 k.2).2⟩
  refine ⟨⟨union_subset i.1 j.1,by rw [(hint_10_4_15_d ..).1]; exact (exercise_10_4_13_a p i.2 j.2).1⟩,X j,?_⟩
  simpa [← inter_diff_assoc,inter_eq_left.mpr i.1] using X ((exercise_10_4_15_c p j.1).mp j)

theorem hint_10_4_15_e (m : Monotone U) (x : ℝ) : Monotone (fun n => elementary (U n) x) ∧
    Tendsto (fun n => elementary (U n) x) atTop (𝓝 (elementary (⋃ n, U n) x)) := by
  constructor
  · intro i j k; by_cases h : x ∈ U i
    · simp [elementary,h,m k h]
    simpa [elementary,h] using (indBounds (U j) x).1
  by_cases i : x ∈ ⋃ n, U n
  · obtain ⟨n,j⟩ := mem_iUnion.mp i; apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with k z; simp [elementary,i,m z j]
  simp [elementary,i,show ∀ n, x ∉ U n from fun n h => i (mem_iUnion.mpr ⟨n,h⟩)]

theorem exercise_10_4_15_e (p : a < b) (H : ∀ n, InSigma (U n) a b) (J : ∀ n, InSigma (V n) a b)
    (m : Monotone U) (k : Antitone V) : InSigma (⋃ n, U n) a b ∧ InSigma (⋂ n, V n) a b := by
  refine ⟨⟨iUnion_subset fun n => (H n).1,theorem_10_4_9_c p (fun n => (H n).2)
    (Eventually.of_forall fun x => (hint_10_4_15_e m x).2)⟩,iInter_subset V 0 |>.trans (J 0).1,
    theorem_10_4_9_c p (fun n => (J n).2) (Eventually.of_forall fun x => ?_)⟩
  by_cases i : x ∈ ⋂ n, V n
  · simp [elementary,i,mem_iInter.mp i]
  obtain ⟨n,j⟩ := not_forall.mp (mt mem_iInter.mpr i); apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with t z; simp [elementary,i,show x ∉ V t from fun h => j (k z h)]

def unions (U : ℕ → Set ℝ) (n : ℕ) := ⋃ i < n, U i

theorem hint_10_4_15_f (p : a < b) (H : ∀ n, InSigma (U n) a b) :
    (∀ n, InSigma (unions U n) a b) ∧ Monotone (unions U) ∧ ⋃ n, unions U n = ⋃ n, U n := by
  refine ⟨?_,fun m n i x j => ?_,?_⟩
  · intro n; induction n with
    | zero => simpa [unions] using (exercise_10_4_15_b p le_rfl p.le le_rfl).1
    | succ n ih => simpa only [unions,Set.biUnion_lt_succ] using (exercise_10_4_15_d p ih (H n)).1
  · simp only [unions,mem_iUnion] at *; obtain ⟨t,r,j⟩ := j; exact ⟨t,r.trans_le i,j⟩
  ext x; simp only [unions,mem_iUnion]; exact ⟨fun ⟨_,n,_,i⟩ => ⟨n,i⟩,fun ⟨n,i⟩ => ⟨n+1,n,by omega,i⟩⟩

theorem exercise_10_4_15_f (p : a < b) (H : ∀ n, InSigma (U n) a b) :
    InSigma (⋃ n, U n) a b ∧ InSigma (⋂ n, U n) a b := by
  have W {V : ℕ → Set ℝ} (J : ∀ n, InSigma (V n) a b) : InSigma (⋃ n, V n) a b := by
    obtain ⟨A,m,z⟩ := hint_10_4_15_f p J; rw [← z]
    exact (exercise_10_4_15_e p A (V := fun _ => V 0) (fun _ => J 0) m antitone_const).1
  refine ⟨W H,(exercise_10_4_15_c p ((iInter_subset U 0).trans (H 0).1)).mpr ?_⟩
  rw [diff_iInter]; exact W (fun n => (exercise_10_4_15_c p (H n).1).mp (H n))

theorem InSigma.val (p : a < b) (i : InSigma E a b) : HasG (elementary E) a b (measureB E a b) :=
  ((exercise_10_4_15_a p i.1).mp i).val p.le

theorem exercise_10_4_16_a (p : a < b) (i : InSigma E a b) : measureB ∅ a b = 0 ∧ 0 ≤ measureB E a b ∧ measureB E a b ≤ b-a := by
  exact ⟨by simpa [measureB,elementary] using (constG 0 a b).val p.le,
    G.pos ⟨_,i.val p⟩ p.le (fun x _ => (indBounds _ x).1),by simpa using theorem_10_1_5_c p.le (i.val p) (constG 1 a b) (fun x _ => (indBounds _ x).2)⟩

theorem exercise_10_4_16_b (p : a < b) (i : a ≤ c) (j : c ≤ d) (k : d ≤ b) :
    measureB (Icc c d) a b = d-c ∧ measureB (Ico c d) a b = d-c ∧ measureB (Ioc c d) a b = d-c ∧ measureB (Ioo c d) a b = d-c := by
  have W {I : Set ℝ} (s : Ioo c d ⊆ I) (r : I ⊆ Icc c d) := (theorem_10_1_3 p (lemma_7_2_4 i j k s r)).val p.le
  exact ⟨W Ioo_subset_Icc_self Subset.rfl,W Ioo_subset_Ico_self Ico_subset_Icc_self,
    W Ioo_subset_Ioc_self Ioc_subset_Icc_self,W Subset.rfl Ioo_subset_Icc_self⟩

theorem exercise_10_4_16_c (p : a < b) (i : InSigma E a b) : measureB (Icc a b \ E) a b = b-a-measureB E a b := by
  simpa [measureB] using (((constG 1 a b).sub (i.val p)).congr hint_10_4_15_c.symm).val p.le

theorem hint_10_4_16_d (E F : Set ℝ) : (fun x => elementary (E ∪ F) x+elementary (E ∩ F) x) =
    fun x => elementary E x+elementary F x := by
  rw [(hint_10_4_15_d E F).1,(hint_10_4_15_d E F).2]; funext; exact max_add_min ..
theorem exercise_10_4_16_d (p : a < b) (i : InSigma E a b) (j : InSigma F a b) :
    measureB (E ∪ F) a b+measureB (E ∩ F) a b = measureB E a b+measureB F a b := by
  obtain ⟨h,k,_⟩ := exercise_10_4_15_d p i j
  exact theorem_10_1_2 p.le (((h.val p).add (k.val p)).congr (fun x _ => congrFun (hint_10_4_16_d E F) x)) ((i.val p).add (j.val p))
theorem exercise_10_4_16_e (p : a < b) (i : InSigma E a b) (j : InSigma F a b) (d : Disjoint E F) :
    measureB (E ∪ F) a b = measureB E a b+measureB F a b := by
  simpa [disjoint_iff_inter_eq_empty.mp d,(exercise_10_4_16_a p i).1] using exercise_10_4_16_d p i j

theorem exercise_10_4_16_f (p : a < b) (H : ∀ n, InSigma (U n) a b) (m : Monotone U) :
    Tendsto (fun n => measureB (U n) a b) atTop (𝓝 (measureB (⋃ n, U n) a b)) := by
  have A := (exercise_10_4_15_f p H).1
  exact (theorem_10_4_4 (I := closed a b p) (u := fun n => elementary (U n)) (f := elementary (⋃ n, U n))
    (fun n => (finiteValue p).mpr ((H n).val p)) (.inl fun x _ => (hint_10_4_15_e m x).1)
    (Eventually.of_forall fun x => (hint_10_4_15_e m x).2)).2 _ ((finiteValue p).mpr (A.val p))

theorem hint_10_4_16_g (p : a < b) (H : ∀ n, InSigma (U n) a b) (d : Pairwise fun i j => Disjoint (U i) (U j))
    (n : ℕ) : measureB (unions U n) a b = ∑ i ∈ Finset.range n, measureB (U i) a b := by
  induction n with
  | zero => simpa [unions] using (exercise_10_4_16_a p (H 0)).1
  | succ n ih =>
    have k : Disjoint (unions U n) (U n) := by
      simp only [unions,disjoint_iUnion_left]; exact fun i j => d j.ne
    rw [Finset.sum_range_succ,← ih,← exercise_10_4_16_e p ((hint_10_4_15_f p H).1 n) (H n) k]; simp only [unions,Set.biUnion_lt_succ]

theorem exercise_10_4_16_g (p : a < b) (H : ∀ n, InSigma (U n) a b) (d : Pairwise fun i j => Disjoint (U i) (U j)) :
    HasSum (fun i => measureB (U i) a b) (measureB (⋃ i, U i) a b) := by
  obtain ⟨A,m,E⟩ := hint_10_4_15_f p H
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => (exercise_10_4_16_a p (H n)).2.1) _).mpr
  simpa [E,hint_10_4_16_g p H d] using exercise_10_4_16_f p A m

abbrev BoundedMeasurableAbsolute := @boundedMeas
abbrev StepExtremaLimits := @hint_10_4_13_a
abbrev MeasurableExtrema := @exercise_10_4_13_a
abbrev MeasurableMedian := @exercise_10_4_13_b
abbrev BoundedLimitByDomination := @exercise_10_4_14_a
abbrev BoundedArctangentTransform := @exercise_10_4_14_b
abbrev UndoArctangentLocally := @exercise_10_4_14_c
abbrev IndicatorMeasurableSet := @InSigma
abbrev IndicatorGaugeCriterion := @exercise_10_4_15_a
abbrev MeasurableIntervalTypes := @exercise_10_4_15_b
abbrev RelativeComplementCriterion := @exercise_10_4_15_c
abbrev MeasurableSetOperations := @exercise_10_4_15_d
abbrev MonotoneSetLimits := @exercise_10_4_15_e
abbrev CountableSetOperations := @exercise_10_4_15_f
abbrev IndicatorGaugeMeasure := @measureB
abbrev EmptyAndBoundedMeasure := @exercise_10_4_16_a
abbrev FourIntervalLengths := @exercise_10_4_16_b
abbrev ComplementLength := @exercise_10_4_16_c
abbrev GaugeInclusionExclusion := @exercise_10_4_16_d
abbrev DisjointGaugeAdditivity := @exercise_10_4_16_e
abbrev IncreasingMeasureLimit := @exercise_10_4_16_f
abbrev GaugeCountableAdditivity := @exercise_10_4_16_g
abbrev RelativeComplementIndicator := @hint_10_4_15_c
abbrev BinaryIndicatorIdentities := @hint_10_4_15_d
abbrev IncreasingIndicatorLimit := @hint_10_4_15_e
abbrev IncreasingFiniteUnions := @hint_10_4_15_f
abbrev IndicatorUnitBounds := @indBounds
abbrev IndicatorSumIdentity := @hint_10_4_16_d
abbrev FiniteDisjointPrefixSizes := @hint_10_4_16_g

end
end Bartle.RealAnalysis.Chapter10

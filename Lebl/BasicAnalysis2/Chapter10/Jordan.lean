import Lebl.BasicAnalysis2.Chapter10.Outer

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set MeasureTheory Function Filter Bornology
open scoped Topology Classical ENNReal
variable {ι : Type} [Fintype ι] {s t u : Set (X ι)} {f g : X ι → ℝ} {x a b : X ι}

def p123_l08 (s : Set (X ι)) := s.indicator (fun _ => (1 : ℝ))
abbrev Chi := @p123_l08 -- 123:8-14 The characteristic function has real values.
def p123_l15 (s : Set (X ι)) := ∃ a b, s ⊆ Icc a b ∧ Riemann (Icc a b) (Chi s)
abbrev Jordan := @p123_l15 -- 123:15-17 Test the characteristic function on one enclosing box.
def p123_l28 (s : Set (X ι)) := Whole (Chi s)
abbrev Content := @p123_l28 -- 123:28-33 Jordan content is the common integral of the indicator.
def definition_10_5_4 (s : Set (X ι)) (f : X ι → ℝ) :=
  ∃ a b, s ⊆ Icc a b ∧ Riemann (Icc a b) (s.indicator f)
abbrev OnRegion := @definition_10_5_4 -- 124:86-125:9 Integrability on a Jordan set via extension by zero.
def p125_l03 (s : Set (X ι)) (f : X ι → ℝ) := Whole (s.indicator f)
abbrev RegionInt := @p125_l03 -- 125:3-9 Integrate the zero extension, without selecting a preferred box.

lemma supportBox (k : s ⊆ Icc a b) (f : X ι → ℝ) : tsupport (s.indicator f) ⊆ Icc a b :=
  closure_minimal (fun x hx => k (by by_contra u; simp [support,u] at hx)) isClosed_Icc

theorem p125_l10 (h : OnRegion s f) (k : s ⊆ Icc a b) :
    Riemann (Icc a b) (s.indicator f) ∧ RegionInt s f = RInt (Icc a b) (s.indicator f) := by
  obtain ⟨_,_,sub,r⟩ := h
  have v := (exercise_10_1_9 r (supportBox sub f) isCompact_Icc (supportBox k f)).1
  exact ⟨v,wholeValue v (supportBox k f)⟩
abbrev RegionIndependent := @p125_l10 -- 125:10-13 Every enclosing box gives the same result.

theorem p123_l18 (h : Jordan s) (k : s ⊆ Icc a b) :
    Riemann (Icc a b) (Chi s) ∧ Content s = RInt (Icc a b) (Chi s) :=
  p125_l10 (f := fun _ => 1) h k
abbrev ContentIndependent := @p123_l18 -- 123:17-27 Transfer the indicator integral to any containing rectangle.

lemma boundedJordan (h : Jordan s) : IsBounded s := by
  obtain ⟨_,_,k,_⟩ := h; exact isCompact_Icc.isBounded.subset k
lemma enclose (h : IsBounded s) : ∃ a b, s ⊆ Icc a b := by
  have k (i : ι) := h.isCompact_closure.image (continuous_apply i)
  choose a l using fun i => (k i).bddBelow
  choose b r using fun i => (k i).bddAbove
  exact ⟨a,b,fun _ z => ⟨fun i => l i (mem_image_of_mem _ (subset_closure z)),
    fun i => r i (mem_image_of_mem _ (subset_closure z))⟩⟩

lemma outside (z : x ∉ closure s) (f : X ι → ℝ) : ContinuousAt (s.indicator f) x := by
  apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds z] with y hy
  exact indicator_of_notMem (fun v => hy (subset_closure v)) _

lemma globally (h : OnRegion s f) : ∀ᵐ x, ContinuousAt (s.indicator f) x := by
  obtain ⟨a,b,k,r⟩ := h
  filter_upwards [localized r (boxNull a b)] with x hx
  by_cases z : x ∈ Icc a b
  · exact hx z
  exact outside (fun v => z (closure_minimal k isClosed_Icc v)) f

theorem p123_l36 : ContinuousAt (Chi s) x ↔ x ∉ frontier s := by
  constructor
  · intro c z
    by_cases k : x ∈ s
    · have h : 0 < Chi s x := by simp [Chi,p123_l08,k]
      apply z.2
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [c.eventually (lt_mem_nhds h)] with y hy
      by_contra v
      simpa [Chi,p123_l08,v] using (show 0 < Chi s y from hy)
    have h : Chi s x < 1 := by simp [Chi,p123_l08,k]
    obtain ⟨y,hy,u⟩ := mem_closure_iff_nhds.mp z.1 _ (c.eventually (gt_mem_nhds h))
    simpa [Chi,p123_l08,u] using (show Chi s y < 1 from hy)
  intro z
  by_cases k : x ∈ closure s
  · have v : x ∈ interior s := by rw [← closure_sdiff_frontier]; exact ⟨k,z⟩
    apply (continuousAt_const (y := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp v] with y hy using indicator_of_mem hy _
  exact outside k _
abbrev IndicatorContinuous := @p123_l36 -- 123:36-41 The ambient discontinuity set of an indicator is exactly the frontier.

lemma nullBoundary (h : Jordan s) : volume (frontier s) = 0 := by
  have z : ∀ᵐ x, x ∉ frontier s :=
    (globally (f := fun _ => 1) h).mono fun _ c => p123_l36.mp c
  simpa [ae_iff] using z

lemma fromBoundary (h : IsBounded s) (z : volume (frontier s) = 0) : Jordan s := by
  obtain ⟨a,b,k⟩ := enclose h
  refine ⟨a,b,k,ofRegular isCompact_Icc ⟨1,zero_le_one,fun x _ => ?_⟩
    ((avoids z).mono fun _ u _ => (p123_l36.mpr u).continuousWithinAt)⟩
  by_cases v : x ∈ s <;> simp [Chi,p123_l08,v]

theorem proposition_10_5_1 (h : IsBounded s) : Jordan s ↔ volume (frontier s) = 0 :=
  ⟨nullBoundary,fromBoundary h⟩
abbrev JordanCriterion := @proposition_10_5_1 -- 123:34-42 Boundedness and zero outer volume of the frontier characterize Jordan sets.

lemma minusNull (h : Jordan s) (z : volume (frontier t) = 0) : Jordan (s \ t) :=
  fromBoundary ((boundedJordan h).subset sdiff_subset) (by
    rw [sdiff_eq]; exact null_frontier_inter (nullBoundary h) (by simpa using z))
lemma joinJordan (h : Jordan s) (k : Jordan t) : Jordan (s ∪ t) :=
  fromBoundary ((boundedJordan h).union (boundedJordan k)) (by
    rw [← frontier_compl,compl_union]
    exact null_frontier_inter (by simpa using nullBoundary h) (by simpa using nullBoundary k))

theorem proposition_10_5_2 (h : Jordan s) (k : Jordan t) :
    Jordan (closure s) ∧ Jordan (interior s) ∧ Jordan (s ∪ t) ∧ Jordan (s ∩ t) ∧ Jordan (s \ t) :=
  ⟨fromBoundary (boundedJordan h).closure (measure_mono_null frontier_closure_subset (nullBoundary h)),
    fromBoundary ((boundedJordan h).subset interior_subset)
      (measure_mono_null frontier_interior_subset (nullBoundary h)),
    joinJordan h k,fromBoundary ((boundedJordan h).subset inter_subset_left)
      (null_frontier_inter (nullBoundary h) (nullBoundary k)),minusNull h (nullBoundary k)⟩
abbrev JordanOperations := @proposition_10_5_2 -- 123:43-48 Closure, interior, union, intersection and difference preserve Jordan measurability.
abbrev exercise_10_5_1 := @proposition_10_5_2
abbrev ProveJordanOperations := @exercise_10_5_1 -- 127:18-19 All five operations by frontier containment.

lemma regionBridge (j : Jordan s) (r : OnRegion s f) : RegionInt s f = ∫ x in s, f x := by
  obtain ⟨a,b,k,h⟩ := r
  rw [RegionInt,p125_l03,wholeValue h (supportBox k f),bridge h,
    ← integral_indicator₀ (nullMeasurableSet_of_null_frontier (nullBoundary j))]
  simpa using (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := s.indicator f)
    (μ := volume) MeasurableSet.univ (subset_univ (Icc a b))
    (fun _ z => indicator_of_notMem (fun v => z.2 (k v)) _)).symm

lemma contentVolume (h : Jordan s) : Content s = volume.real s := by
  change RegionInt s (fun _ => 1) = _
  simpa [setIntegral_const] using regionBridge (f := fun _ => 1) h h
theorem proposition_10_5_3 [Nonempty ι] (h : Jordan s) :
    ENNReal.ofReal (Content s) = Outer s := by
  rw [contentVolume h,outerVolume,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top_of_subset subset_closure
      (boundedJordan h).isCompact_closure.measure_lt_top.ne)]
abbrev JordanEqualsOuter := @proposition_10_5_3 -- 124:5-80 Jordan volume agrees with the open rectangle outer volume.

lemma regionChar (j : Jordan s) : OnRegion s f ↔ Limited s f ∧ Regular s f := by
  constructor
  · intro r
    have c := globally r
    obtain ⟨a,b,k,h⟩ := r
    obtain ⟨M,m,v⟩ := h.2.1
    refine ⟨⟨M,m,fun x hx => by simpa [hx] using v x (k hx)⟩,?_⟩
    filter_upwards [c] with x u hx
    exact u.continuousWithinAt.congr (fun _ hy => (indicator_of_mem hy _).symm)
      (indicator_of_mem hx _).symm
  rintro ⟨⟨M,m,v⟩,c⟩
  obtain ⟨a,b,k⟩ := enclose (boundedJordan j)
  refine ⟨a,b,k,ofRegular isCompact_Icc ⟨M,m,fun x _ => ?_⟩ ?_⟩
  · by_cases z : x ∈ s
    · simpa [z] using v x z
    simp [z,m]
  filter_upwards [avoids (nullBoundary j),c] with x z h _
  by_cases u : x ∈ closure s
  · have l : x ∈ interior s := by rw [← closure_sdiff_frontier]; exact ⟨u,z⟩
    have n := mem_interior_iff_mem_nhds.mp l
    apply ContinuousAt.continuousWithinAt
    apply ((h (interior_subset l)).continuousAt n).congr_of_eventuallyEq
    filter_upwards [n] with y hy using indicator_of_mem hy _
  exact (outside u f).continuousWithinAt

theorem p125_l14 (j : Jordan s) (k : s ⊆ Icc a b) (r : Riemann (Icc a b) f) :
    OnRegion s f ∧ RegionInt s f = RInt (Icc a b) (fun x => f x * Chi s x) := by
  have v := (regionChar j).mpr ⟨r.2.1.mono k,
    (regularOfRiemann r).mono fun _ h hx => (h (k hx)).mono k⟩
  have e : (fun x => f x * Chi s x) = s.indicator f := by
    funext x; by_cases hx : x ∈ s <;> simp [Chi,p123_l08,hx]
  rw [e]; exact ⟨v,(p125_l10 v k).2⟩
abbrev RestrictJordan := @p125_l14 -- 125:14-24 Restrict by multiplication with the characteristic function.

theorem proposition_10_5_5 (j : Jordan s) (b : Limited s f) (c : ContinuousOn f s) :
    OnRegion s f := (regionChar j).mpr ⟨b,Eventually.of_forall c⟩
abbrev ContinuousRegion := @proposition_10_5_5 -- 125:25-31 Bounded continuity suffices even for nonclosed Jordan regions.

def p125_l32 (s : Set (X ι)) (p : X ι → Prop) := ∀ᵐ x, x ∈ s → p x
abbrev Almost := @p125_l32 -- 125:32-34 A property may fail on a null subset only.

theorem proposition_10_5_6 (j : Jordan s) (r : OnRegion s f) (q : OnRegion s g) (α : ℝ) :
    (Almost s (fun x => f x = 0) → RegionInt s f = 0) ∧
    (Almost s (fun x => f x = g x) → RegionInt s f = RegionInt s g) ∧
    (OnRegion s (f+g) ∧ RegionInt s (f+g) = RegionInt s f + RegionInt s g) ∧
    (OnRegion s (fun x => α*f x) ∧ RegionInt s (fun x => α*f x) = α*RegionInt s f) ∧
    (Almost s (fun x => f x ≤ g x) → RegionInt s f ≤ RegionInt s g) := by
  obtain ⟨a,b,k⟩ := enclose (boundedJordan j)
  obtain ⟨rf,vf⟩ := p125_l10 r k
  obtain ⟨rg,vg⟩ := p125_l10 q k
  have e : s.indicator (f+g) = fun x => s.indicator f x + s.indicator g x := by
    funext x; by_cases u : x ∈ s <;> simp [u]
  have d : s.indicator (fun x => α*f x) = fun x => α*s.indicator f x := by
    funext x; by_cases u : x ∈ s <;> simp [u]
  have rs : OnRegion s (f+g) := ⟨a,b,k,by rw [e]; exact (proposition_10_1_10 rf rg α).2.1⟩
  have rm : OnRegion s (fun x => α*f x) :=
    ⟨a,b,k,by rw [d]; exact (proposition_10_1_10 rf rg α).1.1⟩
  refine ⟨fun h => ?_,fun h => ?_,⟨rs,?_⟩,⟨rm,?_⟩,fun h => ?_⟩
  · rw [regionBridge j r,integral_congr_ae (g := fun _ => 0),integral_zero]
    exact (ae_restrict_iff'₀ (nullMeasurableSet_of_null_frontier (nullBoundary j))).mpr h
  · rw [regionBridge j r,regionBridge j q]
    exact integral_congr_ae ((ae_restrict_iff'₀
      (nullMeasurableSet_of_null_frontier (nullBoundary j))).mpr h)
  · rw [(p125_l10 rs k).2,e,vf,vg,(proposition_10_1_10 rf rg α).2.2]
  · rw [(p125_l10 rm k).2,d,vf,(proposition_10_1_10 rf rg α).1.2]
  rw [vf,vg,bridge rf,bridge rg]
  apply integral_mono_ae (integrable rf) (integrable rg)
  filter_upwards [ae_restrict_of_ae h] with x hx
  by_cases z : x ∈ s
  · simpa [z] using hx z
  simp [z]
abbrev RegionRules := @proposition_10_5_6 -- 125:38-64 Almost-everywhere zero, equality and order; addition and scaling with existence.
abbrev exercise_10_5_8 := @proposition_10_5_6
abbrev ProveRegionRules := @exercise_10_5_8 -- 127:54-55 Use zero extensions on a common box.

theorem proposition_10_5_7 (j : Jordan s) (l : Jordan t) (d : Disjoint s t)
    (r : OnRegion s f) (q : OnRegion t f) :
    OnRegion (s ∪ t) f ∧ RegionInt (s ∪ t) f = RegionInt s f + RegionInt t f := by
  obtain ⟨a,b,k⟩ := enclose (boundedJordan (joinJordan j l))
  have m := subset_union_left.trans k
  have n := subset_union_right.trans k
  obtain ⟨rf,vf⟩ := p125_l10 r m
  obtain ⟨rg,vg⟩ := p125_l10 q n
  have e : (s ∪ t).indicator f = fun x => s.indicator f x + t.indicator f x := by
    funext x; by_cases z : x ∈ s
    · simp [z,Set.disjoint_left.mp d z]
    by_cases w : x ∈ t <;> simp [z,w]
  have u : OnRegion (s ∪ t) f := ⟨a,b,k,by rw [e]; exact (proposition_10_1_10 rf rg 1).2.1⟩
  exact ⟨u,by rw [(p125_l10 u k).2,e,vf,vg,(proposition_10_1_10 rf rg 1).2.2]⟩
abbrev RegionAdditivity := @proposition_10_5_7 -- 125:66-77 Disjoint Jordan pieces assemble into an integrable union with additive integral.
abbrev exercise_10_5_9 := @proposition_10_5_7
abbrev ProveRegionAdditivity := @exercise_10_5_9 -- 127:56-57 Sum the two disjoint zero extensions.

theorem exercise_10_5_2 (b : IsBounded s) (c : Convex ℝ s) : Jordan s :=
  fromBoundary b (c.addHaar_frontier volume)
abbrev ConvexJordan := @exercise_10_5_2 -- 127:20-20 The null-frontier theorem for convex sets handles empty interior too.
theorem exercise_10_5_5_a (c : IsClosed t) (n : volume t = 0) (b : IsBounded t) : Jordan t :=
  fromBoundary b (measure_mono_null (frontier_subset_iff_isClosed.mpr c) n)
abbrev ClosedNullJordan := @exercise_10_5_5_a -- 127:44-45 Bounded closed null sets are Jordan measurable.
theorem exercise_10_5_5_b (j : Jordan s) (c : IsClosed t) (n : volume t = 0) : Jordan (s \ t) :=
  minusNull j (measure_mono_null (frontier_subset_iff_isClosed.mpr c) n)
abbrev RemoveClosedNull := @exercise_10_5_5_b -- 127:46-46 The removed closed null set need not be bounded.

theorem exercise_10_1_10 (a b c d : X ι) :
    Riemann (Icc c d) (Chi (Icc a b)) ∧
    RInt (Icc c d) (Chi (Icc a b)) = volume.real (Icc a b ∩ Icc c d) := by
  have j := fromBoundary (isCompact_Icc.isBounded.subset inter_subset_left)
    (null_frontier_inter (boxNull a b) (boxNull c d))
  obtain ⟨r,e⟩ := p123_l18 j inter_subset_right
  have h : Riemann (Icc c d) (Chi (Icc a b)) := by
    refine ofRegular isCompact_Icc ⟨1,zero_le_one,fun x _ => ?_⟩ ?_
    · by_cases z : x ∈ Icc a b <;> simp [Chi,p123_l08,z]
    exact (avoids (boxNull a b)).mono fun _ u _ => (p123_l36.mpr u).continuousWithinAt
  refine ⟨h,?_⟩
  rw [← contentVolume j,e,bridge h,bridge r]
  exact setIntegral_congr_fun measurableSet_Icc fun x hx => by simp [Chi,p123_l08,hx,indicator]
abbrev RectangleIndicator := @exercise_10_1_10 -- 101:67-70 Integrating a rectangle indicator gives the volume of intersection.

end Lebl.BasicAnalysis2.Chapter10

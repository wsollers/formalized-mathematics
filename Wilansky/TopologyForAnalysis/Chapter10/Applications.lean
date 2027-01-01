import Wilansky.TopologyForAnalysis.Chapter10.Finiteness
import Wilansky.TopologyForAnalysis.Chapter10.Pasting
import Wilansky.TopologyForAnalysis.Chapter08.SeparationTests

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Filter Topology TopologicalSpace Chapter03 Chapter04 Chapter05 Chapter07 Chapter08
open scoped Function
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def lowerSets : TopologicalSpace ℕ where
  IsOpen U := ∀ m n : ℕ, m ≤ n → n ∈ U → m ∈ U
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ left right m n le hit := ⟨left m n le hit.1,right m n le hit.2⟩
  isOpen_sUnion _ opened m n le hit := by
    obtain ⟨U,member,inside⟩ := mem_sUnion.mp hit
    exact mem_sUnion.mpr ⟨U,member,opened U member m n le inside⟩

theorem p212_l33_counterexample :
    letI := lowerSets
    NormalSpace ℕ ∧ Pseudocompact ℕ ∧ ¬ CountablyCompactSpace ℕ ∧
      finiteFamilyTest (@IsOpen ℕ _) ∧ ¬ finiteFamilyTest (fun _ : Set ℕ => True) := by
  letI := lowerSets
  obtain ⟨normal,bounded,failure⟩ := problem_8_5_103_counterexample
  refine ⟨normal,bounded,failure,?_,fun finite => failure (theorem_10_2_5_a.mpr finite)⟩
  intro collection opened finite _
  obtain ⟨N,near,few⟩ := finite 0
  apply ((few.image Subtype.val).insert ∅).subset
  intro U member
  rcases U.eq_empty_or_nonempty with empty | ⟨x,hit⟩
  · exact Or.inl empty
  exact Or.inr ⟨⟨U,member⟩,⟨0,opened U member 0 x (Nat.zero_le x) hit,mem_of_mem_nhds near⟩,rfl⟩
abbrev NormalNonSeparatedFamilyTestsDiffer := p212_l33_counterexample

-- `[CompletelyRegularSpace X]` added because of Errata Wilansky-069.
theorem problem_10_2_108_corrected [CompletelyRegularSpace X] (bounded : Pseudocompact X)
    {S : Set X} (regularClosed : closure (interior S) = S) : Pseudocompact S := by
  by_contra failure
  obtain ⟨U,opened,inhabited,discrete,_⟩ := problem_10_2_110 failure
  have closed : IsClosed S := regularClosed ▸ isClosed_closure
  choose V ambient trace using fun n => isOpen_induced_iff.mp (opened n)
  let W := fun n => V n ∩ interior S
  have localized := problem_10_2_10 closed (discreteFinite discrete)
  apply finiteOpenSequence bounded (U := W) (localized.subset ?_)
    (fun n => (ambient n).inter isOpen_interior)
  · intro n
    obtain ⟨x,hit⟩ := inhabited n
    rw [← trace] at hit
    exact mem_closure_iff.mp (show x.val ∈ closure (interior S) by
      rw [regularClosed]; exact x.property) _ (ambient n) hit
  · rintro n x ⟨hit,inside⟩
    exact ⟨⟨x,interior_subset inside⟩,by rw [← trace]; exact hit,rfl⟩
abbrev RegularClosedInCompletelyRegularPseudocompact := @problem_10_2_108_corrected

private abbrev Fork := Option (ℕ × Bool)
private def forkTopology : TopologicalSpace Fork where
  IsOpen U := ∀ n, some (n,false) ∈ U → some (n,true) ∈ U ∧ none ∈ U
  isOpen_univ _ _ := ⟨trivial,trivial⟩
  isOpen_inter _ _ left right n hit :=
    ⟨⟨(left n hit.1).1,(right n hit.2).1⟩,⟨(left n hit.1).2,(right n hit.2).2⟩⟩
  isOpen_sUnion sets opened n hit := by
    obtain ⟨U,member,inside⟩ := mem_sUnion.mp hit
    exact ⟨mem_sUnion.mpr ⟨U,member,(opened U member n inside).1⟩,
      mem_sUnion.mpr ⟨U,member,(opened U member n inside).2⟩⟩

theorem problem_10_2_108_counterexample :
    letI := forkTopology
    Pseudocompact Fork ∧ ∃ S : Set Fork, closure (interior S) = S ∧ ¬ Pseudocompact S := by
  letI := forkTopology
  let S : Set Fork := {none}ᶜ
  have leaf (n : ℕ) : some (n,true) ⤳ (some (n,false) : Fork) :=
    specializes_iff_forall_open.mpr fun _ opened hit => (opened n hit).1
  have vertex (n : ℕ) : none ⤳ (some (n,false) : Fork) :=
    specializes_iff_forall_open.mpr fun _ opened hit => (opened n hit).2
  refine ⟨?_,S,Subset.antisymm ?_ ?_,?_⟩
  · intro f
    have constant : ∀ x : Fork, f none = f x := by
      rintro (_ | ⟨n,(_ | _)⟩)
      · rfl
      · exact ((vertex n).map f.continuous).eq
      · exact ((vertex n).map f.continuous).eq.trans ((leaf n).map f.continuous).eq.symm
    exact ⟨⟨_,by rintro _ ⟨x,rfl⟩; exact (constant x).ge⟩,
      ⟨_,by rintro _ ⟨x,rfl⟩; exact (constant x).le⟩⟩
  · exact closure_minimal interior_subset (show IsOpen ({none} : Set Fork) from
      fun _ impossible => by cases impossible).isClosed_compl
  · have inside (n : ℕ) : some (n,true) ∈ interior S :=
      interior_maximal (singleton_subset_iff.mpr (by simp [S]))
        (show IsOpen ({some (n,true)} : Set Fork) from fun _ impossible => by
          simp at impossible) rfl
    rintro (_ | ⟨n,(_ | _)⟩) hit
    · exact (hit rfl).elim
    · exact closure_mono (singleton_subset_iff.mpr (inside n))
        (specializes_iff_mem_closure.mp (leaf n))
    · exact subset_closure (inside n)
  · let value : Fork → ℝ := fun point => point.elim 0 (fun pair => pair.1)
    have continuous : Continuous (fun x : S => value x.val) := by
      apply continuous_def.mpr
      intro U _
      apply isOpen_induced_iff.mpr
      refine ⟨insert none (value ⁻¹' U),fun n hit => ⟨?_,.inl rfl⟩,?_⟩
      · exact .inr (hit.resolve_left (by simp))
      · ext x
        exact or_iff_right (show x.val ≠ none from x.property)
    intro bounded
    obtain ⟨bound,upper⟩ := (bounded ⟨_,continuous⟩).1
    obtain ⟨n,large⟩ := exists_nat_gt bound
    exact large.not_ge (upper ⟨⟨some (n,true),by simp [S]⟩,rfl⟩)
abbrev RegularClosedNeedNotInheritPseudocompactness := problem_10_2_108_counterexample

abbrev problem_10_2_108_closed := problem_7_1_116
abbrev ClosedSubspacePseudocompactnessFails := problem_10_2_108_closed

theorem problem_10_2_109 [T1Space X] :
    (∃ basis : Set (Set X), IsTopologicalBasis basis ∧
      LocallyFinite (Subtype.val : basis → Set X)) ↔ DiscreteTopology X := by
  classical
  constructor
  · rintro ⟨basis,generates,finite⟩
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    let incident := {U : basis | x ∈ U.val}
    have few : incident.Finite := finite.point_finite x
    have equal : ({x} : Set X) = ⋂ U ∈ few.toFinset, U.val := by
      ext y
      constructor
      · rintro rfl
        exact mem_iInter₂.mpr fun U hit => few.mem_toFinset.mp hit
      · intro belongs
        by_contra different
        obtain ⟨V,basic,hit,inside⟩ := generates.mem_nhds_iff.mp
          (isOpen_compl_singleton.mem_nhds (show x ≠ y from Ne.symm different))
        exact inside (mem_iInter₂.mp belongs ⟨V,basic⟩ (few.mem_toFinset.mpr hit)) rfl
    rw [equal]
    exact isOpen_biInter_finset fun U _ => generates.isOpen U.property
  · intro discrete
    refine ⟨range (fun x : X => ({x} : Set X)),
      isTopologicalBasis_of_isOpen_of_nhds (fun _ _ => isOpen_discrete _)
        (fun x _ hit _ => ⟨_,mem_range_self x,rfl,singleton_subset_iff.mpr hit⟩),
      LocallyFinite.on_range ?_⟩
    intro x
    exact ⟨{x},(isOpen_discrete _).mem_nhds rfl,(finite_singleton x).subset
      (by rintro y ⟨_,rfl,hit⟩; exact hit)⟩
abbrev LocallyFiniteBasisIffDiscrete := @problem_10_2_109

abbrev problem_10_2_112 := @p168_l28
abbrev TychonoffBetaAddedPointsNotFirstCountable := @problem_10_2_112

theorem problem_10_2_116 [CompletelyRegularSpace X] : Pseudocompact X ↔
    ∀ U : ℕ → Set X, Antitone U → (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
      (⋂ n, closure (U n)).Nonempty := by
  constructor
  · intro bounded U shrinking opened inhabited
    by_contra empty
    apply finiteOpenSequence bounded _ opened inhabited
    intro x
    obtain ⟨n,outside⟩ : ∃ n, x ∉ closure (U n) := by
      by_contra! all
      exact empty ⟨x,mem_iInter.mpr all⟩
    refine ⟨_,isClosed_closure.isOpen_compl.mem_nhds outside,(finite_Iio n).subset ?_⟩
    rintro m ⟨y,hit,miss⟩
    exact lt_of_not_ge fun later => miss (subset_closure (shrinking later hit))
  · intro meets
    by_contra failure
    obtain ⟨test,large⟩ := p212_l45 failure
    let U (n : ℕ) := {x | (n : ℝ) < test x}
    have shrinking : Antitone U := by
      intro m n earlier x hit
      change (m : ℝ) < test x
      exact lt_of_le_of_lt (Nat.cast_le.mpr earlier) (show (n : ℝ) < test x from hit)
    obtain ⟨x,member⟩ := meets U shrinking
      (fun _ => isOpen_lt continuous_const test.continuous) (fun n => large n)
    obtain ⟨n,above⟩ := exists_nat_gt (test x)
    exact above.not_ge (closure_minimal (show U n ⊆ {x | (n : ℝ) ≤ test x} from
      fun y hit => (show (n : ℝ) < test y from hit).le) (isClosed_le continuous_const test.continuous)
      (mem_iInter.mp member n))
abbrev PseudocompactViaNestedOpenSets := @problem_10_2_116

theorem problem_10_2_117 [CompactSpace Y] [T2Space Y] {e : X → Y}
    (embedding : IsEmbedding e) (dense : DenseRange e) (bounded : Pseudocompact X)
    {y : Y} (added : y ∉ range e) : ¬ FirstCountableAt y := by
  intro small
  obtain ⟨F,zeros⟩ := (problem_4_3_5 y).mpr (deltaOfCountable small)
  have nonzero (x : X) : F (e x) ≠ 0 :=
    fun root => added ⟨x,(Set.ext_iff.mp zeros _).mpr root⟩
  let g : C(X,ℝ) := ⟨fun x => |F (e x)|⁻¹,
    (F.continuous.comp embedding.continuous).abs.inv₀ fun x => abs_ne_zero.mpr (nonzero x)⟩
  obtain ⟨bound,upper⟩ := (bounded g).1
  have closed : IsClosed {z | 1 ≤ bound * |F z|} :=
    isClosed_le continuous_const (continuous_const.mul F.continuous.abs)
  have inside : range e ⊆ {z | 1 ≤ bound * |F z|} := by
    rintro _ ⟨x,rfl⟩
    apply (div_le_iff₀ (abs_pos.mpr (nonzero x))).mp
    rw [one_div]; exact upper (mem_range_self x)
  have atAdded : 1 ≤ bound * |F y| := closure_minimal inside closed (dense y)
  have root : F y = 0 := (Set.ext_iff.mp zeros _).mp rfl
  norm_num [root] at atAdded
abbrev PseudocompactHausdorffRemainderNotFirstCountable := @problem_10_2_117

theorem problem_10_2_118 [LocallyCompactSpace X] [SigmaCompactSpace X] [T2Space X]
    (bounded : Pseudocompact X) : CompactSpace X := by
  haveI := problem_8_5_103_corrected.mp bounded
  exact theorem_5_4_1
abbrev LocallyCompactSigmaCompactPseudocompactIsCompact := @problem_10_2_118

theorem problem_10_2_201 {U : ℕ → Set X} (finite : LocallyFinite U) (_opened : ∀ n, IsOpen (U n))
    (_apart : Pairwise (Disjoint on U)) (f : ℕ → C(X,unitInterval))
    (supported : ∀ n x, x ∉ U n → f n x = 0) (_peak : ∀ n, ∃ x, f n x = 1) :
    Equicontinuous (fun n : ℕ => fun x => ∑ i ∈ Finset.range (n+1), (f i x : ℝ)) := by
  classical
  intro x
  obtain ⟨N,near,few⟩ := finite x
  let subsum := fun (s : ↥(few.toFinset.powerset)) y => ∑ i ∈ s.val, (f i y : ℝ)
  have uniform : EquicontinuousAt subsum x := equicontinuousAt_finite.mpr fun s =>
    (continuous_finsetSum _ fun i _ => continuous_subtype_val.comp (f i).continuous).continuousAt
  have truncate (y : X) (inside : y ∈ N) (n : ℕ) :
      (∑ i ∈ Finset.range (n+1), (f i y : ℝ)) =
        subsum ⟨Finset.range (n+1) ∩ few.toFinset,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩ y := by
    symm
    dsimp only [subsum]
    apply Finset.sum_subset Finset.inter_subset_left
    intro i member missing
    have outside : y ∉ U i := fun hit => missing
      (Finset.mem_inter.mpr ⟨member,few.mem_toFinset.mpr ⟨y,hit,inside⟩⟩)
    simp [supported i y outside]
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε positive
  filter_upwards [near,Metric.equicontinuousAt_iff_right.mp uniform ε positive] with y inside close n
  rw [truncate x (mem_of_mem_nhds near),truncate y inside]
  exact close _
abbrev LocallyFinitePartialSumsEquicontinuous := @problem_10_2_201

end Wilansky.TopologyForAnalysis.Chapter10

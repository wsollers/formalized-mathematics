import Wilansky.TopologyForAnalysis.Appendix.CountableCovers
import Wilansky.TopologyForAnalysis.Appendix.CountableWitnesses
import Wilansky.TopologyForAnalysis.Appendix.SimpleExtensions
import Wilansky.TopologyForAnalysis.Chapter05.CompactMaps
import Wilansky.TopologyForAnalysis.Chapter05.TangentDisks
import Wilansky.TopologyForAnalysis.Chapter08.Remainders
import Wilansky.TopologyForAnalysis.Chapter09.Pseudocomplete
import Wilansky.TopologyForAnalysis.Chapter12.VectorSpaces
import Wilansky.TopologyForAnalysis.Chapter13.CompactMetrization
import Wilansky.TopologyForAnalysis.Chapter14.Remainder
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Cardinal Chapter06 Chapter08 Chapter12 Chapter14
open scoped Cardinal

-- A branch is the set of codes of its successive initial segments, including their lengths.
open Filter in
theorem separatedBranches :
    ∃ branches : Set ℕ → Set ℕ, (∀ a, (branches a).Infinite) ∧
      Pairwise (fun a b => (branches a ∩ branches b).Finite) ∧
      ∃ read : ℕ → Finset ℕ, ∀ a k, ∀ᶠ n in Filter.atTop, n ∈ branches a → (k ∈ read n ↔ k ∈ a) := by
  classical
  obtain ⟨code,unique⟩ := Countable.exists_injective_nat (ℕ × Finset ℕ)
  let part := fun (a : Set ℕ) (n : ℕ) => (Finset.range n).filter (· ∈ a)
  let label := fun a n => code (n,part a n)
  refine ⟨fun a => range (label a),fun a => infinite_range_of_injective
    (fun _ _ same => congrArg Prod.fst (unique same)),?_,fun n => (Function.invFun code n).2,?_⟩
  swap
  · intro a k
    have avoids := ((finite_Iic k).image (label a)).eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at avoids
    filter_upwards [avoids] with n outside
    rintro ⟨m,rfl⟩
    have later : k < m := lt_of_not_ge fun early => outside ⟨m,early,rfl⟩
    rw [show Function.invFun code (label a m) = (m,part a m) from
      Function.leftInverse_invFun unique _]
    simp [part,later]
  intro a b different
  obtain ⟨k,disagree⟩ : ∃ k, ¬ (k ∈ a ↔ k ∈ b) := by
    by_contra! same
    exact different (Set.ext same)
  apply ((finite_Iic k).image (label a)).subset
  rintro _ ⟨⟨n,rfl⟩,⟨m,equal⟩⟩
  refine ⟨n,mem_Iic.mpr (le_of_not_gt fun later => ?_),rfl⟩
  have lengths : m = n := congrArg Prod.fst (unique equal)
  subst m
  have same : part b n = part a n := congrArg Prod.snd (unique equal)
  apply disagree
  have membership : k ∈ part a n ↔ k ∈ part b n := by rw [same]
  simpa [part,later] using membership

theorem p379_l115 : ¬ SeparableSpace naturalBoundary := by
  intro separable
  obtain ⟨branches,many,finite,_⟩ := separatedBranches
  have few : Countable (Set ℕ) := Pairwise.countable_of_isOpen_disjoint
    (s := fun a => tracePatch (branches a)) (fun _ _ ne => thinTrace (finite ne))
    (fun _ => openTracePatch _) (fun a => nonemptyTracePatch (many a))
  have bound := mk_le_aleph0_iff.mpr few
  rw [mk_set_nat] at bound
  exact aleph0_lt_continuum.not_ge bound
abbrev NaturalStoneCechRemainderNotSeparable := p379_l115

-- In a subspace a common adherent point of disjoint opens belongs to
-- neither. Near that point both opens therefore consist of isolated points.
private theorem hereditaryOpenClosures {X : Type*} [TopologicalSpace X]
    [ExtremallyDisconnected X] {D : Set X} (discrete : IsDiscrete D)
    (isolated : ∀ x, x ∉ D → IsOpen ({x} : Set X)) (S : Set X) :
    ExtremallyDisconnected S := by
  apply theorem_14_1_1.mpr
  intro U V left right apart
  apply disjoint_left.mpr
  intro x first second
  have notU : x ∉ U := fun hit => disjoint_left.mp (apart.closure_right left) hit second
  have notV : x ∉ V := fun hit => disjoint_left.mp (apart.closure_left right) first hit
  have member : x.val ∈ D := by
    by_contra outside
    obtain ⟨y,same,hit⟩ := mem_closure_iff.mp first _
      ((isolated _ outside).preimage continuous_subtype_val) rfl
    exact notU ((Subtype.ext same : y = x) ▸ hit)
  obtain ⟨N,opened,only⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp discrete x.val member
  have near : x.val ∈ N := (show x.val ∈ N ∩ D by rw [only]; exact rfl).1
  let trace := fun A : Set S => N ∩ (Subtype.val '' A)
  have openTrace {A : Set S} (miss : x ∉ A) : IsOpen (trace A) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨inside,y,hit,rfl⟩
    have outside : y.val ∉ D := fun h => miss ((Subtype.ext
      (show y.val ∈ ({x.val} : Set X) by rw [← only]; exact ⟨inside,h⟩) : y = x) ▸ hit)
    exact Filter.mem_of_superset ((isolated _ outside).mem_nhds rfl)
      (singleton_subset_iff.mpr ⟨inside,mem_image_of_mem _ hit⟩)
  have adheres {A : Set S} (h : x ∈ closure A) : x.val ∈ closure (trace A) := by
    apply mem_closure_iff.mpr
    intro G openG inG
    obtain ⟨y,⟨g,n⟩,hit⟩ := mem_closure_iff.mp h _
      ((openG.inter opened).preimage continuous_subtype_val) ⟨inG,near⟩
    exact ⟨y.val,g,n,mem_image_of_mem _ hit⟩
  have separate : Disjoint (trace U) (trace V) :=
    (disjoint_image_of_injective Subtype.val_injective apart).mono inter_subset_right inter_subset_right
  exact disjoint_left.mp (theorem_14_1_1.mp (inferInstanceAs (ExtremallyDisconnected X))
    _ _ (openTrace notU) (openTrace notV) separate) (adheres first) (adheres second)

theorem p383_l64 : ∃ S : Set (Beta ℕ), T35Space S ∧
    (∀ A : Set S, ExtremallyDisconnected A) ∧ ¬ T4Space S := by
  obtain ⟨branches,many,finite,_⟩ := separatedBranches
  have patches (a : Set ℕ) : ∃ z : naturalBoundary, z ∈ tracePatch (branches a) :=
    nonemptyTracePatch (many a)
  choose z hit using patches
  have unique : Function.Injective z := by
    intro a b same
    by_contra different
    exact disjoint_left.mp (thinTrace (finite different)) (hit a) (same.symm ▸ hit b)
  let S := range (eta (X := ℕ)) ∪ range (fun a => (z a).val)
  let D := (Subtype.val : S → Beta ℕ) ⁻¹' naturalBoundary
  have closed : IsClosed D := problem_14_1_203_b.2.1.preimage continuous_subtype_val
  let mark (a : Set ℕ) : S := ⟨(z a).val,Or.inr (mem_range_self a)⟩
  have listed (x : S) (hx : x ∈ D) : ∃ a, mark a = x := by
    obtain ⟨a,same⟩ := x.property.resolve_left hx
    exact ⟨a,Subtype.ext same⟩
  have discrete : IsDiscrete D := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    obtain ⟨a,rfl⟩ := listed x hx
    obtain ⟨U,opened,eq⟩ := IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp
      (openTracePatch (branches a))
    have inside : (z a).val ∈ U := (show z a ∈ Subtype.val ⁻¹' U by rw [eq]; exact hit a)
    refine ⟨_,opened.preimage (continuous_subtype_val (p := fun x => x ∈ S)),
      Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨inside,hx⟩)⟩
    rintro y ⟨member,hy⟩
    obtain ⟨b,rfl⟩ := listed y hy
    have other : z b ∈ tracePatch (branches a) := by rw [← eq]; exact member
    have same : b = a := Classical.byContradiction fun different =>
      disjoint_left.mp (thinTrace (finite different)) (hit b) other
    exact congrArg mark same
  have isolated (x : S) (outside : x ∉ D) : IsOpen ({x} : Set S) := by
    obtain ⟨n,same⟩ := not_not.mp (show ¬ x.val ∉ range eta from outside)
    have eq : (Subtype.val : S → Beta ℕ) ⁻¹' {eta n} = {x} := by
      rw [same]
      ext y
      exact Subtype.ext_iff.symm
    rw [← eq]
    exact (problem_8_3_107 n).preimage continuous_subtype_val
  have originals : range eta ⊆ S := subset_union_left
  haveI := problem_14_1_4 originals
  refine ⟨S,inferInstance,hereditaryOpenClosures discrete isolated,fun normal => ?_⟩
  haveI : SeparableSpace S := SeparableSpace.of_denseRange _ (liftDense originals etaDense)
  let embed (a : Set ℕ) : D := ⟨mark a,(z a).property⟩
  have inj : Function.Injective embed := fun _ _ same =>
    unique (Subtype.ext (congrArg (fun w : D => w.val.val) same))
  exact (Chapter05.example_5_3_3_bound closed discrete).not_ge
    (mk_set_nat.symm.trans_le (mk_le_of_injective inj))
abbrev HereditaryOpenClosuresNeedNotGiveNormality := p383_l64

-- Table 22 cites Example 5.3.3. Its encoding needs a gap between the
-- two power sets, not an identification of the continuum with ℵ₁.
universe u
-- `𝔠 < 2 ^ ℵ₁` added because of Errata Wilansky-024.
theorem p370_l82_corrected {X : Type u} [TopologicalSpace X] [SeparableSpace X]
    (gap : (𝔠 : Cardinal.{u}) < 2 ^ ℵ₁) {F : Set X}
    (closed : IsClosed F) (discrete : IsDiscrete F) (large : ¬ F.Countable) :
    ¬ NormalSpace X := by
  intro normal
  obtain ⟨encode,injective⟩ := Chapter05.p098_l49 closed discrete
  have bound : 2 ^ #F ≤ 𝔠 := by
    rw [← mk_set]
    exact (mk_le_of_injective injective).trans Chapter05.problem_5_3_203
  rw [countable_iff_lt_aleph_one] at large
  exact gap.not_ge ((Cardinal.power_le_power_left two_ne_zero (le_of_not_gt large)).trans bound)
abbrev UncountableClosedDiscretePreventsNormalityUnderPowerGap := @p370_l82_corrected

theorem p379_l64 : CompactSpace (Beta ℕ) ∧ T2Space (Beta ℕ) ∧ SeparableSpace (Beta ℕ) ∧
    IsClosed naturalBoundary ∧ ¬ SeparableSpace naturalBoundary :=
  ⟨inferInstance,inferInstance,SeparableSpace.of_denseRange _ (etaDense (X := ℕ)),
    problem_14_1_203_b.2.1,p379_l115⟩
abbrev ClosedNonseparableRemainderInSeparableCompactum := p379_l64

-- Table 32 cannot mean any condition implied by ordinary separability.
theorem p380_l21_counterexample :
    CountablyCompactSpace (Beta ℕ) ∧ T35Space (Beta ℕ) ∧ SeparableSpace (Beta ℕ) ∧
      ¬ SeqCompactSpace (Beta ℕ) :=
  ⟨Chapter07.p144_l09 (.inl p379_l64.1),inferInstance,p379_l64.2.2.1,problem_8_3_3⟩
abbrev SeparableCountablyCompactTychonoffNotSequentiallyCompact := p380_l21_counterexample

-- This sufficient hypothesis is separate from the ambiguous abbreviation.
theorem p380_l21_corrected {X : Type*} [TopologicalSpace X] [CountablyCompactSpace X]
    (tests : ℕ → C(X,ℝ)) (separate : ∀ x y : X, x ≠ y → ∃ n, tests n x ≠ tests n y) :
    SeqCompactSpace X := by
  let evaluate (x : X) (n : ℕ) := tests n x
  have regular : Continuous evaluate := continuous_pi fun n => (tests n).continuous
  have injective : Function.Injective evaluate := by
    intro x y equal
    by_contra distinct
    obtain ⟨n,different⟩ := separate x y distinct
    exact different (congrFun equal n)
  haveI := (Chapter05.problem_5_4_110_b regular injective).firstCountableTopology
  exact Chapter07.theorem_7_1_3.mpr inferInstance
abbrev SequentialCompactnessFromCountablyManySeparatingTests := @p380_l21_corrected

theorem p364_l24 : ∃ S : Set (Beta ℕ), ¬ SeparableSpace S :=
  ⟨naturalBoundary,p379_l115⟩
abbrev BetaNaturalsNotHereditarilySeparable := p364_l24

private theorem extensionObstruction {X : Type*} [original : TopologicalSpace X]
    {S : Set X} (failure : ¬ SeparableSpace S) :
    ¬ @SeparableSpace X (SimpleExtension original S) := by
  intro small
  have trace := @p379_l31 X (SimpleExtension original S) S small (extraOpen original S)
  change @SeparableSpace S (induced (Subtype.val : S → X) (SimpleExtension original S)) at trace
  rw [extensionTrace] at trace
  exact failure trace

theorem p379_l77 : SeparableSpace (ℝ → unitInterval) ∧
    ¬ @SeparableSpace (ℝ → unitInterval) (SimpleExtension inferInstance spikes) :=
  ⟨problem_6_7_201_a,extensionObstruction problem_6_7_201_d⟩
abbrev OpeningTheSpikesDestroysSeparability := p379_l77

theorem p379_l83 : VectorTopology (E := ℝ → ℝ) inferInstance ∧
    SeparableSpace (ℝ → ℝ) ∧ BarrelledSpace ℝ (ℝ → ℝ) ∧
    VectorTopology (E := ↥countableSupport) inferInstance ∧ ¬ SeparableSpace countableSupport := by
  haveI : BaireSpace (ℝ → ℝ) := Chapter09.problem_9_3_206
  exact ⟨⟨inferInstance,inferInstance⟩,p379_l81.1,inferInstance,
    ⟨inferInstance,inferInstance⟩,p379_l81.2.2⟩
abbrev NonseparableSubspaceOfSeparableBarrelledRealPower := p379_l83

theorem p379_l96 :
    let E := (ℝ → ℝ) × ↥countableSupport
    let good := fun t : TopologicalSpace E => VectorTopology t ∧
      @LocallyConvexSpace ℝ E _ _ _ _ t ∧ @SeparableSpace E t
    ∃ s t : TopologicalSpace E, good s ∧ good t ∧ ¬ @SeparableSpace E (s ⊓ t) := by
  let E := (ℝ → ℝ) × ↥countableSupport
  let left : E →ₗ[ℝ] (ℝ → ℝ) := LinearMap.fst _ _ _
  let right : E →ₗ[ℝ] (ℝ → ℝ) := left + countableSupport.subtype.comp (LinearMap.snd _ _ _)
  have good (f : E →ₗ[ℝ] (ℝ → ℝ)) (onto : Function.Surjective f) :
      VectorTopology (WeakBy f) ∧ @LocallyConvexSpace ℝ E _ _ _ _ (WeakBy f) ∧
        @SeparableSpace E (WeakBy f) := by
    haveI := p379_l81.1
    letI : TopologicalSpace E := WeakBy f
    exact ⟨⟨topologicalAddGroup_induced f,continuousSMul_induced f⟩,
      LocallyConvexSpace.induced f,
      (problem_6_3_102_a f onto).separableSpace_of_isInducing (IsInducing.induced f)⟩
  refine ⟨WeakBy left,WeakBy right,good left (fun x => ⟨(x,0),rfl⟩),
    good right (fun x => ⟨(x,0),show x + (0 : ℝ → ℝ) = x from add_zero x⟩),?_⟩
  letI : TopologicalSpace E := WeakBy left ⊓ WeakBy right
  intro separable
  -- Only the join sees both coordinates, and hence their difference.
  have first : Continuous left := continuous_iff_le_induced.mpr inf_le_left
  have second : Continuous right := continuous_iff_le_induced.mpr inf_le_right
  have difference : Continuous (fun p : E => p.2.val) := by
    have continuous := second.sub first
    change Continuous (fun p : E => p.1 + p.2.val - p.1) at continuous
    simpa only [add_sub_cancel_left] using continuous
  have onto : Function.Surjective (fun p : E => p.2) := fun v => ⟨(0,v),rfl⟩
  exact p379_l83.2.2.2.2 (onto.denseRange.separableSpace
    (difference.subtype_mk fun p => p.2.property))
abbrev JoinOfSeparableLocallyConvexTopologiesCanBeNonseparable := p379_l96

variable {I : Type} {A : I → Type*} [∀ i, TopologicalSpace (A i)]

private theorem separableNaturalPower (bound : #I ≤ 𝔠) : SeparableSpace (I → ℕ) := by
  haveI := problem_12_1_122.2.2.1
  let e : I ↪ ℝ := Classical.choice (show #I ≤ #ℝ by rwa [mk_real])
  obtain ⟨D,few,dense⟩ := exists_countable_dense (ℝ → ℝ)
  let read := fun (g : ℝ → ℝ) (i : I) => ⌊g (e i)⌋₊
  refine ⟨⟨read '' D,few.image _,fun x => mem_closure_iff_nhds.mpr fun U near => ?_⟩⟩
  obtain ⟨S,finite,inside⟩ := p119_l36 near
  -- Rounding is not continuous. Prescribe open intervals strictly inside its fibres.
  let window := fun i => (Function.eval (e i) : (ℝ → ℝ) → ℝ) ⁻¹'
    Ioo (x i : ℝ) ((x i : ℝ) + 1)
  have opened : IsOpen (⋂ i ∈ S, window i) :=
    finite.isOpen_biInter fun i _ => isOpen_Ioo.preimage (continuous_apply _)
  have possible : (⋂ i ∈ S, window i).Nonempty := by
    refine ⟨Function.extend e (fun i => (x i : ℝ) + 1/2) (fun _ => 0),
      mem_iInter₂.mpr fun i _ => ?_⟩
    simp only [window,mem_preimage,Function.eval,e.injective.extend_apply,mem_Ioo]
    constructor <;> linarith
  obtain ⟨g,chosen,hit⟩ := dense.exists_mem_open opened possible
  refine ⟨read g,inside _ (fun i member => ?_),mem_image_of_mem _ chosen⟩
  have within : (x i : ℝ) < g (e i) ∧ g (e i) < (x i : ℝ) + 1 :=
    mem_iInter₂.mp hit i member
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans within.1.le)).mpr
    ⟨within.1.le,within.2⟩

theorem p379_l43 [∀ i, SeparableSpace (A i)] (bound : #I ≤ 𝔠) :
    SeparableSpace (∀ i, A i) := by
  cases isEmpty_or_nonempty (∀ i, A i) with
  | inl empty => exact ⟨⟨∅,countable_empty,fun x => (empty.false x).elim⟩⟩
  | inr points =>
    obtain ⟨x⟩ := points
    haveI inhabited (i : I) : Nonempty (A i) := ⟨x i⟩
    haveI := separableNaturalPower bound
    have dense : DenseRange (Pi.map (fun i => denseSeq (A i))) :=
      DenseRange.piMap fun i => denseRange_denseSeq (A i)
    exact dense.separableSpace (Continuous.piMap fun _ => continuous_of_discreteTopology)
abbrev SeparableProductsUpToContinuumManyFactors := @p379_l43

theorem p379_l102_counterexample :
    letI := Chapter13.initialSegments
    𝔠 < #(Set ℝ) ∧ ¬ IndiscreteTopology ℕ ∧ SeparableSpace (Set ℝ → ℕ) := by
  letI := Chapter13.initialSegments
  refine ⟨by rw [mk_set,mk_real]; exact cantor _,fun indiscrete => ?_,?_⟩
  · have opened : IsOpen ({0} : Set ℕ) := by
      intro n hit m le
      exact Nat.eq_zero_of_le_zero (le.trans_eq (show n = 0 from hit))
    rcases (IndiscreteTopology.isOpen_iff _).mp opened with empty | full
    · exact (singleton_nonempty 0).ne_empty empty
    exact Nat.one_ne_zero (show 1 ∈ ({0} : Set ℕ) by rw [full]; trivial)
  have dense : DenseRange (fun _ : Unit => (0 : ℕ)) := by
    intro n
    apply mem_closure_iff.mpr
    intro U opened hit
    exact ⟨0,opened n hit 0 (Nat.zero_le n),(),rfl⟩
  have tuples : DenseRange (Pi.map (fun _ : Set ℝ => fun _ : Unit => (0 : ℕ))) :=
    DenseRange.piMap fun _ => dense
  refine ⟨⟨{fun _ => 0},countable_singleton _,Dense.mono ?_ tuples⟩⟩
  rintro _ ⟨_,rfl⟩
  rfl
abbrev NonindiscreteFactorsCanHaveADenseConstantTuple := p379_l102_counterexample

-- Many factors have two disjoint nonempty open sets because of Errata Wilansky-108.
theorem p379_l102_corrected [Nonempty (∀ i, A i)] {J : Set I} (many : 𝔠 < #J)
    (separation : ∀ i : J, ∃ U V : Set (A i.val), IsOpen U ∧ IsOpen V ∧
      U.Nonempty ∧ V.Nonempty ∧ Disjoint U V) : ¬ SeparableSpace (∀ i, A i) := by
  classical
  intro small
  choose U V left right inhabited occupied apart using separation
  let sample := denseSeq (∀ i, A i)
  let trace := fun i : J => {n | sample n i.val ∈ U i}
  have distinct : Function.Injective trace := by
    intro i j equal
    by_contra different
    have ne : i.val ≠ j.val := fun same => different (Subtype.ext same)
    obtain ⟨x,hx⟩ := inhabited i
    obtain ⟨y,hy⟩ := occupied j
    let z := Function.update (Function.update (sample 0) i.val x) j.val y
    have opened := ((left i).preimage (continuous_apply (A := A) i.val)).inter
      ((right j).preimage (continuous_apply (A := A) j.val))
    have hit : z i.val ∈ U i ∧ z j.val ∈ V j := by simp [z,ne,hx,hy]
    obtain ⟨n,first,second⟩ :=
      (denseRange_denseSeq (∀ i, A i)).exists_mem_open opened ⟨z,hit⟩
    have member : n ∈ trace j := equal ▸ (show n ∈ trace i from first)
    exact disjoint_left.mp (apart j) member second
  exact many.not_ge ((mk_le_of_injective distinct).trans_eq mk_set_nat)
abbrev TooManyFactorsWithDisjointOpenPairsPreventSeparability := @p379_l102_corrected

end Wilansky.TopologyForAnalysis.Appendix

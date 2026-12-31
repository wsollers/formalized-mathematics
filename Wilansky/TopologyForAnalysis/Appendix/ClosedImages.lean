import Wilansky.TopologyForAnalysis.Appendix.Images
import Wilansky.TopologyForAnalysis.Chapter04.Hereditary
import Wilansky.TopologyForAnalysis.Chapter14.EvenCovers
import Mathlib.Topology.ShrinkingLemma

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter04 Chapter10 Chapter14
variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

namespace ClosedImage

-- The images need not be locally finite. What survives is closedness of
-- every subunion, including the union of all earlier members of the cover.
private structure Level (U : ι → Set Y) where
  piece : ι → Set Y
  covers : ∀ y, ∃ i, y ∈ piece i
  inside : ∀ i, piece i ⊆ U i
  sealed : ∀ J : Set ι, IsClosed (⋃ i : J, piece i.val)

private theorem levelExists [ParacompactSpace X] [NormalSpace X]
    (cont : Continuous f) (closed : IsClosedMap f) (onto : Function.Surjective f)
    (U : ι → Set Y) (opened : ∀ i, IsOpen (U i)) (full : ⋃ i, U i = univ) :
    Nonempty (Level U) := by
  obtain ⟨V,openV,cover,sparse,small⟩ := precise_refinement (fun i => f ⁻¹' U i)
    (fun i => (opened i).preimage cont) (by rw [← preimage_iUnion,full,preimage_univ])
  obtain ⟨F,allF,sealed,within⟩ := exists_iUnion_eq_closed_subset openV sparse.point_finite cover
  refine ⟨⟨fun i => f '' F i,?_,fun i => image_subset_iff.mpr ((within i).trans (small i)),?_⟩⟩
  · intro y
    obtain ⟨x,rfl⟩ := onto y
    obtain ⟨i,hit⟩ := iUnion_eq_univ_iff.mp allF x
    exact ⟨i,mem_image_of_mem _ hit⟩
  · intro J
    rw [← image_iUnion]
    exact closed _ (corollary_10_2_1
      ((sparse.subset within).comp_injective (Subtype.val_injective (p := (· ∈ J))))
      (fun i => sealed i.val))

private theorem layers [ParacompactSpace X] [NormalSpace X]
    (cont : Continuous f) (closed : IsClosedMap f) (onto : Function.Surjective f)
    (U : ι → Set Y) (opened : ∀ i, IsOpen (U i)) (full : ⋃ i, U i = univ) :
    ∃ V : ℕ → ι → Set Y, (∀ n i, IsOpen (V n i)) ∧ (∀ n i, V n i ⊆ U i) ∧
      (∀ n y i j, y ∈ V n i → y ∈ V n j → i = j) ∧ ∀ y, ∃ n i, y ∈ V n i := by
  obtain ⟨order,founded⟩ := exists_wellFoundedLT ι
  have step (P : Level U) : ∃ Q : Level U,
      ∀ y i j, y ∈ Q.piece i → y ∈ P.piece j → i ≤ j := by
    let W (i : ι) := U i \ ⋃ j : Iio i, P.piece j.val
    have cover : ⋃ i, W i = univ := by
      apply iUnion_eq_univ_iff.mpr
      intro y
      let indices := {i | y ∈ P.piece i}
      have present : indices.Nonempty := P.covers y
      let i := wellFounded_lt.min indices present
      refine ⟨i,P.inside i (wellFounded_lt.min_mem indices present),?_⟩
      intro earlier
      obtain ⟨j,hit⟩ := mem_iUnion.mp earlier
      exact (wellFounded_lt.min_le (show j.val ∈ indices from hit)).not_gt j.property
    obtain ⟨Q⟩ := levelExists cont closed onto W
      (fun i => (opened i).sdiff (P.sealed (Iio i))) cover
    refine ⟨⟨Q.piece,Q.covers,fun i => (Q.inside i).trans sdiff_subset,Q.sealed⟩,?_⟩
    intro y i j hi hj
    exact le_of_not_gt fun lt => (Q.inside i hi).2 (mem_iUnion.mpr ⟨⟨j,lt⟩,hj⟩)
  choose next earlier using step
  obtain ⟨first⟩ := levelExists cont closed onto U opened full
  let F : ℕ → Level U := Nat.rec (motive := fun _ => Level U) first (fun _ => next)
  let V (n : ℕ) (i : ι) := (⋃ j : {j // j ≠ i}, (F n).piece j.val)ᶜ
  have only {n i y} (hit : y ∈ V n i) {j} (other : y ∈ (F n).piece j) : j = i :=
    Classical.byContradiction fun ne => hit (mem_iUnion.mpr ⟨⟨j,ne⟩,other⟩)
  have belongs {n i y} (hit : y ∈ V n i) : y ∈ (F n).piece i := by
    obtain ⟨j,hj⟩ := (F n).covers y
    exact only hit hj ▸ hj
  refine ⟨V,fun n i => ((F n).sealed {j | j ≠ i}).isOpen_compl,
    fun n i _ hit => (F n).inside i (belongs hit),
    fun _ _ _ _ left right => only right (belongs left),?_⟩
  -- The least index ever attained at y is the only choice at the next level.
  intro y
  let seen := {i | ∃ n, y ∈ (F n).piece i}
  obtain ⟨i,hi⟩ := (F 0).covers y
  have present : seen.Nonempty := ⟨i,0,hi⟩
  obtain ⟨n,hn⟩ := (show ∃ n, y ∈ (F n).piece (wellFounded_lt.min seen present) from
    wellFounded_lt.min_mem seen present)
  refine ⟨n+1,wellFounded_lt.min seen present,?_⟩
  intro excluded
  obtain ⟨j,hj⟩ := mem_iUnion.mp excluded
  exact j.property (le_antisymm (earlier (F n) y _ _ hj hn)
    (wellFounded_lt.min_le (show j.val ∈ seen from ⟨n+1,hj⟩)))

private theorem refineLayers [ParacompactSpace X] [NormalSpace X] [NormalSpace Y]
    (cont : Continuous f) (closed : IsClosedMap f) (onto : Function.Surjective f)
    (V : ℕ → ι → Set Y) (opened : ∀ n i, IsOpen (V n i))
    (unique : ∀ n y i j, y ∈ V n i → y ∈ V n j → i = j)
    (full : ∀ y, ∃ n i, y ∈ V n i) :
    ∃ T : ℕ × ι → Set Y, (∀ p, IsOpen (T p)) ∧ (⋃ p, T p) = univ ∧
      LocallyFinite T ∧ ∀ p, T p ⊆ V p.1 p.2 := by
  classical
  let U (n : ℕ) := ⋃ i, V n i
  obtain ⟨P⟩ := levelExists cont closed onto U (fun n => isOpen_iUnion (opened n))
    (iUnion_eq_univ_iff.mpr fun y => by
      obtain ⟨n,i,hit⟩ := full y
      exact ⟨n,mem_iUnion.mpr ⟨i,hit⟩⟩)
  have sealed (n : ℕ) : IsClosed (P.piece n) := by
    simpa [iUnion_subtype] using P.sealed {n}
  choose W openW contains inside using fun n =>
    normal_exists_closure_subset (sealed n) (isOpen_iUnion (opened n)) (P.inside n)
  choose O openO around smaller using fun n =>
    normal_exists_closure_subset (sealed n) (openW n) (contains n)
  -- W cuts off accumulation at the boundary of a layer. The first closed
  -- neighborhood reaching a point prevents any later layers near that point.
  let R (n : ℕ) (i : ι) := V n i ∩ W n
  have sparse (n : ℕ) : LocallyFinite (R n) := by
    intro y
    by_cases hit : y ∈ closure (W n)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (inside n hit)
      refine ⟨_,(opened n i).mem_nhds hi,Set.Subsingleton.finite ?_⟩
      rintro j ⟨a,⟨ha,_⟩,a'⟩ k ⟨b,⟨hb,_⟩,b'⟩
      exact (unique n a j i ha a').trans (unique n b k i hb b').symm
    · refine ⟨_,isClosed_closure.isOpen_compl.mem_nhds hit,Set.Subsingleton.finite ?_⟩
      rintro i ⟨z,⟨_,hz⟩,away⟩
      exact (away (subset_closure hz)).elim
  let T (p : ℕ × ι) := R p.1 p.2 \ ⋃ m < p.1, closure (O m)
  refine ⟨T,fun p => ((opened _ _).inter (openW _)).sdiff
    ((finite_Iio p.1).isClosed_biUnion fun _ _ => isClosed_closure),
    iUnion_eq_univ_iff.mpr ?_,?_,fun _ => sdiff_subset.trans inter_subset_left⟩
  · intro y
    obtain ⟨n,hit⟩ := P.covers y
    have reaches : ∃ m, y ∈ closure (O m) := ⟨n,subset_closure (around n hit)⟩
    have inW := smaller _ (Nat.find_spec reaches)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (inside _ (subset_closure inW))
    refine ⟨(Nat.find reaches,i),⟨hi,inW⟩,?_⟩
    intro blocked
    obtain ⟨m,lt,member⟩ := mem_iUnion₂.mp blocked
    exact Nat.find_min reaches lt member
  · intro y
    obtain ⟨n,hit⟩ := P.covers y
    choose N near few using fun m => sparse m y
    have hood : O n ∩ (⋂ m ∈ Iic n, N m) ∈ 𝓝 y :=
      inter_mem ((openO n).mem_nhds (around n hit))
        ((biInter_mem (finite_Iic n)).mpr fun m _ => near m)
    refine ⟨_,hood,((finite_Iic n).biUnion fun m _ => (few m).image (Prod.mk m)).subset ?_⟩
    rintro ⟨m,i⟩ ⟨z,⟨member,away⟩,inO,inN⟩
    have early : m ≤ n := le_of_not_gt fun later =>
      away (mem_iUnion₂.mpr ⟨n,later,subset_closure inO⟩)
    exact mem_iUnion₂.mpr ⟨m,early,i,⟨z,member,mem_iInter₂.mp inN m early⟩,rfl⟩

end ClosedImage

theorem p371_l10 (para : RegularParacompact X) (cont : Continuous f)
    (closed : IsClosedMap f) (onto : Function.Surjective f) : RegularParacompact Y := by
  haveI := (corollary_14_4_1 para).1
  haveI := para.1
  haveI := para.2
  haveI := p370_l12 cont closed onto
  haveI : R0Space Y := by
    apply problem_4_1_13.mpr
    intro U opened y hit
    obtain ⟨x,rfl⟩ := onto y
    exact (closure_minimal (singleton_subset_iff.mpr (mem_image_of_mem f (subset_closure
      (mem_singleton x)))) (closed _ isClosed_closure)).trans
      (image_subset_iff.mpr (problem_4_1_13.mp inferInstance _ (opened.preimage cont) x hit))
  refine ⟨problem_4_1_12,⟨?_⟩⟩
  intro α U opened cover
  obtain ⟨V,openV,small,unique,full⟩ := ClosedImage.layers cont closed onto U opened cover
  obtain ⟨T,openT,allT,sparse,inside⟩ := ClosedImage.refineLayers cont closed onto V openV unique full
  exact ⟨ℕ × α,T,openT,allT,sparse,fun p => ⟨p.2,(inside p).trans (small _ _)⟩⟩
abbrev ClosedContinuousImagesOfParacompactSpaces := @p371_l10

end Wilansky.TopologyForAnalysis.Appendix

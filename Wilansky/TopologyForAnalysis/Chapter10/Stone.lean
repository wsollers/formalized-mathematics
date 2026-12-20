import Wilansky.TopologyForAnalysis.Chapter10.Families
import Wilansky.TopologyForAnalysis.Chapter10.Orders
import Wilansky.TopologyForAnalysis.Chapter10.Separable

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Filter Topology TopologicalSpace Metric Chapter02 Chapter03 Chapter05

section Layers
variable {X : Type*} [TopologicalSpace X]

def p213_l17 (basis : Set (Set X)) :=
  ∃ layers : ℕ → Set (Set X), basis = ⋃ n, layers n ∧
    ∀ n, LocallyFinite (Subtype.val : layers n → Set X)
abbrev SigmaLocallyFinite := @p213_l17

def problem_10_2_111_def (basis : Set (Set X)) :=
  ∃ layers : ℕ → Set (Set X), basis = ⋃ n, layers n ∧
    ∀ n, IndexedDiscreteFamily (Subtype.val : layers n → Set X)
abbrev SigmaDiscrete := @problem_10_2_111_def

theorem discreteRange {ι : Type*} {family : ι → Set X} (discrete : IndexedDiscreteFamily family) :
    IndexedDiscreteFamily (Subtype.val : range family → Set X) := by
  intro x
  obtain ⟨N,near,unique⟩ := discrete x
  refine ⟨N,near,?_⟩
  rintro ⟨_,i,rfl⟩ left ⟨_,j,rfl⟩ right
  exact Subtype.ext (congrArg family (unique (x := i) (y := j) left right))

theorem problem_10_3_101 {basis : Set (Set X)} (generates : IsTopologicalBasis basis)
    (layered : SigmaLocallyFinite basis) : FirstCountableTopology X := by
  obtain ⟨layers,rfl,finite⟩ := layered
  constructor
  intro x
  apply (p047_l27 x).mpr
  let incident (n : ℕ) := Subtype.val '' {U : layers n | x ∈ U.val}
  refine ⟨⋃ n, incident n,countable_iUnion fun n =>
    (((finite n).point_finite x).image _).countable,?_,?_⟩
  · intro U member
    obtain ⟨n,V,hit,rfl⟩ := mem_iUnion.mp member
    exact (generates.isOpen (mem_iUnion.mpr ⟨n,V.property⟩)).mem_nhds hit
  · intro N near
    obtain ⟨V,basic,hit,inside⟩ := generates.mem_nhds_iff.mp near
    obtain ⟨n,member⟩ := mem_iUnion.mp basic
    exact ⟨V,mem_iUnion.mpr ⟨n,⟨V,member⟩,hit,rfl⟩,inside⟩
abbrev LayeredBasisIsFirstCountable := @problem_10_3_101

def core (layer : Set (Set X)) (V : Set X) :=
  ⋃ W : {W : layer | closure W.val ⊆ V}, W.val.val

theorem p219_l03 {layer : Set (Set X)} (finite : LocallyFinite (Subtype.val : layer → Set X))
    (V : Set X) : closure (core layer V) ⊆ V := by
  have restricted := finite.comp_injective
    (Subtype.val_injective (p := fun W : layer => closure W.val ⊆ V))
  rw [core, restricted.closure_iUnion]
  exact iUnion_subset fun W => W.property
abbrev LayerCoreClosureInside := @p219_l03

theorem coreCover [RegularSpace X] {layers : ℕ → Set (Set X)}
    (generates : IsTopologicalBasis (⋃ n, layers n)) {x : X} {V : Set X} (near : V ∈ 𝓝 x) :
    ∃ n, x ∈ core (layers n) V := by
  obtain ⟨F,around,closed,inside⟩ := exists_mem_nhds_isClosed_subset near
  obtain ⟨W,basic,hit,smaller⟩ := generates.mem_nhds_iff.mp around
  obtain ⟨n,inLayer⟩ := mem_iUnion.mp basic
  exact ⟨n,mem_iUnion.mpr ⟨⟨⟨W,inLayer⟩,(closure_minimal smaller closed).trans inside⟩,hit⟩⟩

theorem lemma_10_2_2 [RegularSpace X] {basis : Set (Set X)}
    (generates : IsTopologicalBasis basis) (layered : SigmaLocallyFinite basis) :
    NormalSpace X := by
  obtain ⟨layers,rfl,finite⟩ := layered
  have separates {A B : Set X} (closed : IsClosed B) (apart : Disjoint A B) :
      HasSeparatingCover A B := by
    refine ⟨fun n => core (layers n) Bᶜ, fun x hit => mem_iUnion.mpr
      (coreCover generates (closed.isOpen_compl.mem_nhds (disjoint_left.mp apart hit))), ?_⟩
    intro n
    exact ⟨isOpen_iUnion fun W => generates.isOpen (mem_iUnion.mpr ⟨n,W.val.property⟩),
      disjoint_left.mpr fun _ inside => p219_l03 (finite n) _ inside⟩
  exact ⟨fun A B left right apart => lemma_5_3_1 (separates right apart) (separates left apart.symm)⟩
abbrev RegularWithLayeredBasisNormal := @lemma_10_2_2
end Layers

section Construction
variable {X : Type*} [PseudoMetricSpace X] [LinearOrder X]

def p213_l39 (k n : ℕ) (x : X) : Set X :=
  ball x (reciprocal k - reciprocal n) \
    closure (⋃ y ∈ Iio x, closedBall y (reciprocal k - reciprocal (n+1)))
abbrev StoneCell := @p213_l39

theorem p213_l54 (k n : ℕ) (x : X) : IsOpen (StoneCell k n x) :=
  isOpen_ball.sdiff isClosed_closure
abbrev StoneCellOpen := @p213_l54

theorem p213_l61 [WellFoundedLT X] (k : ℕ) (z : X) : ∃ n x, z ∈ StoneCell k n x := by
  let candidates := ball z (reciprocal k)
  have available : candidates.Nonempty := ⟨z,mem_ball_self (reciprocalPositive k)⟩
  let x := wellFounded_lt.min candidates available
  have close : dist x z < reciprocal k := wellFounded_lt.min_mem candidates available
  obtain ⟨n,small⟩ := smallReciprocal (sub_pos.mpr close)
  refine ⟨n,x,mem_ball.mpr (by rw [dist_comm]; linarith),?_⟩
  have outside : (⋃ y ∈ Iio x, closedBall y (reciprocal k - reciprocal (n+1))) ⊆
      (ball z (reciprocal (n+1)))ᶜ := by
    intro w member nearby
    obtain ⟨y,earlier,hit⟩ := mem_iUnion₂.mp member
    have reaches : y ∈ candidates := mem_ball.mpr (by
      linarith [dist_comm y w,dist_triangle y w z,mem_closedBall.mp hit,mem_ball.mp nearby])
    exact (wellFounded_lt.min_le reaches).not_gt earlier
  exact fun boundary => closure_minimal outside isOpen_ball.isClosed_compl boundary
    (mem_ball_self (reciprocalPositive _))
abbrev StoneCellsCoverEachScale := @p213_l61

theorem p214_l10 {x y z w : X} {k n : ℕ} (earlier : x < y)
    (left : z ∈ StoneCell k n x) (right : w ∈ StoneCell k n y) :
    reciprocal n - reciprocal (n+1) ≤ dist z w := by
  have avoided : w ∉ ball x (reciprocal k - reciprocal (n+1)) :=
    fun hit => right.2 (subset_closure (mem_iUnion₂.mpr ⟨x,earlier,ball_subset_closedBall hit⟩))
  linarith [not_lt.mp (mt mem_ball.mpr avoided),mem_ball.mp left.1,
    dist_triangle w z x,dist_comm w z]
abbrev StoneCellSeparation := @p214_l10

theorem p214_l13 (k n : ℕ) : IndexedDiscreteFamily (StoneCell (X := X) k n) := by
  intro z
  let radius := (reciprocal n - reciprocal (n+1)) / 2
  have positive : 0 < radius := half_pos (sub_pos.mpr (reciprocalDecreases (Nat.lt_succ_self n)))
  refine ⟨_,ball_mem_nhds z positive,?_⟩
  rintro x ⟨p,left,nearLeft⟩ y ⟨q,right,nearRight⟩
  have close : dist p q < reciprocal n - reciprocal (n+1) := by
    rw [mem_ball] at nearLeft nearRight
    unfold radius at nearLeft nearRight
    linarith [dist_triangle p z q,dist_comm z q]
  rcases lt_trichotomy x y with earlier | same | earlier
  · exact False.elim (close.not_ge (p214_l10 earlier left right))
  · exact same
  · rw [dist_comm] at close
    exact False.elim (close.not_ge (p214_l10 earlier right left))
abbrev StoneLayerDiscrete := @p214_l13
end Construction

theorem problem_10_2_111 (X : Type*) [PseudoMetricSpace X] :
    ∃ basis : Set (Set X), IsTopologicalBasis basis ∧ SigmaDiscrete basis := by
  obtain ⟨order,founded⟩ := exists_wellFoundedLT X
  let pair := Nat.pairEquiv
  let layers (m : ℕ) := range (StoneCell (X := X) (pair.symm m).1 (pair.symm m).2)
  refine ⟨⋃ m, layers m, isTopologicalBasis_of_isOpen_of_nhds ?_ ?_,
    layers,rfl,fun m => discreteRange (p214_l13 _ _)⟩
  · intro V basic
    obtain ⟨m,x,rfl⟩ := mem_iUnion.mp basic
    exact p213_l54 _ _ _
  · intro z U hit opened
    obtain ⟨radius,positive,inside⟩ := Metric.isOpen_iff.mp opened z hit
    obtain ⟨k,small⟩ := smallReciprocal (half_pos positive)
    obtain ⟨n,x,contains⟩ := p213_l61 k z
    refine ⟨StoneCell k n x,mem_iUnion.mpr ⟨pair (k,n),by
      simp only [layers, Equiv.symm_apply_apply]; exact mem_range_self x⟩,contains,?_⟩
    intro y member
    apply inside
    exact mem_ball.mpr (by linarith [mem_ball.mp member.1,mem_ball.mp contains.1,
      dist_triangle y x z,dist_comm x z,reciprocalPositive n])
abbrev StoneSigmaDiscreteBasis := problem_10_2_111

theorem theorem_10_2_6 (X : Type*) [PseudoMetricSpace X] :
    ∃ basis : Set (Set X), IsTopologicalBasis basis ∧ SigmaLocallyFinite basis := by
  obtain ⟨basis,generates,layers,equality,discrete⟩ := problem_10_2_111 X
  exact ⟨basis,generates,layers,equality,fun n => discreteFinite (discrete n)⟩
abbrev StoneSigmaLocallyFiniteBasis := theorem_10_2_6

end Wilansky.TopologyForAnalysis.Chapter10

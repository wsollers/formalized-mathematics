import Wilansky.TopologyForAnalysis.Chapter14.ClopenOrder
import Wilansky.TopologyForAnalysis.Chapter04.Retractions
import Wilansky.TopologyForAnalysis.Chapter08.BetaSubsets
import Wilansky.TopologyForAnalysis.Chapter11.CompactOrders
import Wilansky.TopologyForAnalysis.Chapter11.Extension
import Wilansky.TopologyForAnalysis.Chapter12.RemainderQuotient
import Mathlib.Data.Nat.Pairing

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Topology TopologicalSpace OnePoint Chapter02 Chapter08 Chapter11

def naturalBoundary : Set (Beta ℕ) := (range eta)ᶜ
private theorem closedBoundary : IsClosed naturalBoundary :=
  (etaOpen (X := ℕ)).isOpen_range.isClosed_compl
local instance : CompactSpace naturalBoundary := isCompact_iff_compactSpace.mp closedBoundary.isCompact
local instance : ExtremallyDisconnected (Beta ℕ) := (example_14_1_1 (X := ℕ)).1
local instance : TotallyDisconnectedSpace (Beta ℕ) := problem_8_3_109_total

private def patch (S : Set ℕ) : Set (Beta ℕ) := closure (eta '' S)
private theorem openPatch (S : Set ℕ) : IsOpen (patch S) :=
  ExtremallyDisconnected.open_closure _ (etaOpen S (isOpen_discrete _))
private theorem apartPatches {S T : Set ℕ} (apart : Disjoint S T) :
    Disjoint (patch S) (patch T) :=
  theorem_14_1_1.mp inferInstance _ _
    (etaOpen S (isOpen_discrete _)) (etaOpen T (isOpen_discrete _))
    (disjoint_image_of_injective etaEmbedding.injective apart)
private theorem patchHitsBoundary {S : Set ℕ} (many : S.Infinite) :
    ∃ z ∈ naturalBoundary, z ∈ patch S := by
  by_contra! misses
  have inside : patch S ⊆ range eta := fun z hit => by
    by_contra outside
    exact misses z outside hit
  have same : eta '' S = patch S := by
    refine Subset.antisymm subset_closure ?_
    intro z member
    obtain ⟨n,rfl⟩ := inside member
    by_cases hit : n ∈ S
    · exact mem_image_of_mem _ hit
    exact False.elim (disjoint_left.mp (apartPatches (S := S) disjoint_compl_right) member
      (subset_closure (mem_image_of_mem eta (show n ∈ Sᶜ from hit))))
  exact many (isCompact_iff_finite.mp (etaEmbedding.isCompact_iff.mpr
    (by rw [same]; exact isClosed_closure.isCompact)))

private def row (i : ℕ) := range (Nat.pair i)
private theorem rowLarge (i : ℕ) : (row i).Infinite :=
  infinite_range_of_injective fun _ _ eq => (Nat.pair_eq_pair.mp eq).2
private theorem twoBoundaryPoints : ∃ x ∈ naturalBoundary, ∃ y ∈ naturalBoundary, x ≠ y := by
  obtain ⟨x,hx,first⟩ := patchHitsBoundary (rowLarge 0)
  obtain ⟨y,hy,second⟩ := patchHitsBoundary (rowLarge 1)
  have apart : Disjoint (row 0) (row 1) := by
    rw [disjoint_left]; rintro _ ⟨m,rfl⟩ ⟨n,eq⟩
    exact Nat.one_ne_zero (Nat.pair_eq_pair.mp eq).1
  exact ⟨x,hx,y,hy,fun eq => disjoint_left.mp (apartPatches apart) first (eq.symm ▸ second)⟩

theorem problem_14_1_111 :
    ∃ S : Set (Beta ℕ), IsCountablyCompact S ∧
      ∃ u v : UniformSpace S, u.toTopologicalSpace = (inferInstance : TopologicalSpace S) ∧
        v.toTopologicalSpace = (inferInstance : TopologicalSpace S) ∧ u ≠ v := by
  obtain ⟨x,hx,y,hy,different⟩ := twoBoundaryPoints
  let S : Set (Beta ℕ) := {x,y}ᶜ
  have missing : ({x,y} : Set (Beta ℕ)) ⊆ naturalBoundary := by
    rintro _ (rfl | rfl) <;> assumption
  have dense : Dense S := Dense.mono (show range eta ⊆ S from fun _ hit forbidden =>
    missing forbidden hit) etaDense
  have finite : ({x,y} : Set (Beta ℕ)).Finite := (finite_singleton y).insert x
  have opened : IsOpen S := finite.isClosed.isOpen_compl
  haveI : LocallyCompactSpace S := opened.locallyCompactSpace
  haveI : NoncompactSpace S := not_compactSpace_iff.mp fun compact => by
    have full := (isCompact_iff_compactSpace.mpr compact).isClosed.closure_eq.symm.trans dense.closure_eq
    exact (show x ∈ S by rw [full]; trivial) (mem_insert _ _)
  letI : UniformSpace (Beta ℕ) := uniformSpaceOfCompactR1
  letI : UniformSpace (OnePoint S) := uniformSpaceOfCompactR1
  let inherited := UniformSpace.comap (Subtype.val : S → Beta ℕ) (inferInstance : UniformSpace (Beta ℕ))
  refine ⟨S,problem_14_1_102 finite missing,AlphaUniformity S,inherited,
    example_11_4_2_alphaTopology,rfl,fun same => ?_⟩
  letI : UniformSpace S := AlphaUniformity S
  let pkg : AbstractCompletion S :=
    ⟨OnePoint S,(↑),inferInstance,inferInstance,inferInstance,⟨rfl⟩,OnePoint.denseRange_coe⟩
  have uniform : UniformContinuous (Subtype.val : S → Beta ℕ) :=
    uniformContinuous_iff_le_comap.mpr same.le
  let H : C(OnePoint S,Beta ℕ) := ⟨pkg.extend Subtype.val,pkg.uniformContinuous_extend.continuous⟩
  have agrees : H ∘ ((↑) : S → OnePoint S) = Subtype.val := funext (pkg.extend_coe uniform)
  have onto := ontoOfDense H dense.denseRange_val agrees
  have only (z : Beta ℕ) (miss : z ∉ S) : H ∞ = z := by
    obtain ⟨w,rfl⟩ := onto z
    induction w using OnePoint.rec with
    | infty => rfl
    | coe w =>
      exfalso
      apply miss
      rw [show H ↑w = w.val from congrFun agrees w]
      exact w.property
  exact different ((only x (by simp [S])).symm.trans (only y (by simp [S])))
abbrev TwoUniformitiesOnCountablyCompactPuncture := problem_14_1_111 -- 323:49-52 | Extending the inclusion from the one-point completion cannot restore two different endpoints. | AbstractCompletion.extend_coe

def tracePatch (S : Set ℕ) := (Subtype.val : naturalBoundary → Beta ℕ) ⁻¹' patch S

theorem openTracePatch (S : Set ℕ) : IsOpen (tracePatch S) :=
  (openPatch _).preimage continuous_subtype_val

theorem nonemptyTracePatch {S : Set ℕ} (many : S.Infinite) : (tracePatch S).Nonempty := by
  obtain ⟨z,boundary,member⟩ := patchHitsBoundary many
  exact ⟨⟨z,boundary⟩,member⟩

theorem thinTrace {S T : Set ℕ} (small : (S ∩ T).Finite) :
    Disjoint (tracePatch S) (tracePatch T) := by
  have cover : patch S ⊆ patch Tᶜ ∪ eta '' (S ∩ T) := by
    apply closure_minimal _ (isClosed_closure.union (small.image eta).isClosed)
    rintro _ ⟨n,hit,rfl⟩
    by_cases also : n ∈ T
    · exact Or.inr (mem_image_of_mem _ ⟨hit,also⟩)
    exact Or.inl (subset_closure (mem_image_of_mem _ also))
  refine disjoint_left.mpr fun z first second => ?_
  rcases cover first with outside | old
  · exact disjoint_left.mp (apartPatches disjoint_compl_left) outside second
  exact z.property (image_subset_range _ _ old)

theorem problem_14_1_203_a : ¬ ExtremallyDisconnected naturalBoundary := by
  intro property
  let U := ⋃ i, tracePatch (row i)
  have opened : IsOpen U := isOpen_iUnion fun i => openTracePatch (row i)
  have clopen : IsClopen (closure U) := ⟨isClosed_closure,ExtremallyDisconnected.open_closure _ opened⟩
  let embed := (Subtype.val : naturalBoundary → Beta ℕ)
  have left := (clopen.1.isCompact.image (show Continuous embed from continuous_subtype_val)).isClosed
  have right := (clopen.2.isClosed_compl.isCompact.image
    (show Continuous embed from continuous_subtype_val)).isClosed
  obtain ⟨C,both,contains,avoids⟩ := exists_clopen_of_closed_subset_open left right.isOpen_compl
    (disjoint_left.mp (disjoint_image_of_injective Subtype.val_injective disjoint_compl_right))
  have pick (i : ℕ) : ∃ m, eta (Nat.pair i m) ∈ C := by
    obtain ⟨z,boundary,member⟩ := patchHitsBoundary (rowLarge i)
    have hit : z ∈ C := contains ⟨⟨z,boundary⟩,subset_closure (mem_iUnion.mpr ⟨i,member⟩),rfl⟩
    obtain ⟨_,inC,_,⟨m,rfl⟩,rfl⟩ := mem_closure_iff.mp member C both.2 hit
    exact ⟨m,inC⟩
  choose m chosen using pick
  let d := fun i => Nat.pair i (m i)
  obtain ⟨z,boundary,member⟩ := patchHitsBoundary
    (infinite_range_of_injective (f := d) fun _ _ eq => (Nat.pair_eq_pair.mp eq).1)
  have inC : z ∈ C := closure_minimal (by
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩; exact chosen i) both.1 member
  have apart : Disjoint U (tracePatch (range d)) := by
    apply disjoint_iUnion_left.mpr
    intro i
    apply thinTrace
    apply (finite_singleton (d i)).subset
    rintro _ ⟨⟨n,rfl⟩,⟨j,equal⟩⟩
    have same : j = i := (Nat.pair_eq_pair.mp equal).1
    exact (equal.symm.trans (congrArg d same))
  have closedApart := theorem_14_1_1.mp property _ _ opened (openTracePatch _) apart
  exact avoids inC ⟨⟨z,boundary⟩,fun inside =>
    disjoint_left.mp closedApart inside (subset_closure member),rfl⟩
abbrev NaturalRemainderNotExtremallyDisconnected := problem_14_1_203_a -- 324:16-17 | A clopen envelope of all row traces would still contain a transversal trace disjoint from them. | exists_clopen_of_closed_subset_open
theorem problem_14_1_203_b : ExtremallyDisconnected (Beta ℕ) ∧ IsClosed naturalBoundary ∧
    ¬ ExtremallyDisconnected naturalBoundary := ⟨inferInstance,closedBoundary,problem_14_1_203_a⟩
abbrev OpenClosurePropertyNotClosedHereditary := problem_14_1_203_b -- 324:16-17 | A closed subspace of an extremally disconnected compactum need not share the property.
theorem problem_14_1_203_c : ¬ Chapter04.Retract naturalBoundary := by
  rintro ⟨r,cont,fixes⟩
  exact problem_14_1_203_a (theorem_14_1_3_iii continuous_subtype_val cont fixes)
abbrev NaturalBoundaryNotRetract := problem_14_1_203_c -- 324:17-18 | A retraction would transfer the open-closure property.
theorem problem_14_1_203_d : ¬ ConditionalJoins (Clopens naturalBoundary) := by
  exact fun complete => problem_14_1_203_a ((example_14_1_3 p322_l49).mp complete)
abbrev NaturalBoundaryClopensNotComplete := problem_14_1_203_d -- 324:18-19 | The clopen Boolean algebra of the remainder lacks arbitrary suprema.

private theorem completeTestsForceOpenClosures {X : Type*} [TopologicalSpace X] [T4Space X]
    (complete : ConditionalJoins C(X,ℝ)) : ExtremallyDisconnected X := by
  constructor
  intro G opened
  let tests := {f : C(X,ℝ) | (∀ x, f x ∈ Icc (0:ℝ) 1) ∧ EqOn f 0 Gᶜ}
  obtain ⟨join,upper,least⟩ := complete tests
    ⟨0,fun _ => ⟨le_rfl,zero_le_one⟩,fun _ _ => rfl⟩ ⟨1,fun _ member x => (member.1 x).2⟩
  have high : closure G ⊆ {x | 1 ≤ join x} := by
    apply closure_minimal _ (isClosed_le continuous_const join.continuous)
    intro x hit
    obtain ⟨probe,zero,one,bounds⟩ := Chapter04.theorem_4_2_11 opened.isClosed_compl
      (isClosed_singleton (x := x)) (disjoint_singleton_right.mpr (not_not.mpr hit))
    exact (show probe x = 1 from one rfl).ge.trans
      (upper (a := probe) ⟨bounds,zero⟩ x)
  have support : {x | 0 < join x} ⊆ closure G := by
    intro x positive
    by_contra outside
    obtain ⟨cap,zero,one,bounds⟩ := Chapter04.theorem_4_2_11 (isClosed_singleton (x := x))
      isClosed_closure (disjoint_singleton_left.mpr outside)
    have dominates : cap ∈ upperBounds tests := by
      intro f member y
      by_cases hit : y ∈ G
      · exact (member.1 y).2.trans (one (subset_closure hit)).ge
      exact (member.2 hit).le.trans (bounds y).1
    exact (show 0 < join x from positive).not_ge ((least dominates x).trans (zero rfl).le)
  rw [Subset.antisymm (show closure G ⊆ {x | 0 < join x} from
    fun x hit => (zero_lt_one : (0:ℝ) < 1).trans_le (show 1 ≤ join x from high hit)) support]
  exact isOpen_lt continuous_const join.continuous

theorem problem_14_1_203_e :
    (∃ H : AddSubgroup C(Beta ℕ,ℝ), Nonempty ((C(Beta ℕ,ℝ) ⧸ H) ≃+ C(naturalBoundary,ℝ))) ∧
      ¬ ConditionalJoins C(naturalBoundary,ℝ) :=
  ⟨⟨_,Chapter12.problem_12_3_205 (X := ℕ)⟩,
    fun complete => problem_14_1_203_a (completeTestsForceOpenClosures complete)⟩
abbrev RemainderQuotientLacksBoundedJoins := problem_14_1_203_e -- 324:18-19 | The additive quotient realized as real functions on the remainder lacks bounded joins in its pointwise order.

end Wilansky.TopologyForAnalysis.Chapter14

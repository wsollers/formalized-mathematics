import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.TiltedProjections
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.RegularSeparation

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01
open scoped Topology

variable {n : ℕ} {p : Space n} {X Y Z U : Set (Space n)}
    {s : Finset (Set (Space n))}

namespace SingularBranches

/-- If an irreducible germ Y is not contained in Z, then near
the center no point on Y has a neighborhood of containment.
Choose the connected regular representative of Y inside the domain
of equations for Z, so containment on a patch would propagate. -/
lemma noContainment (a : EquationsAt p Y) (m : p ∈ Y) (irr : ¬ ReducibleGerm Y p)
    (b : EquationsAt p Z) (proper : ¬ Below p Y Z) :
    ∀ᶠ q in 𝓝 p, q ∈ Y → ¬ Below q Y Z := by
  obtain ⟨_,W,A,_,j,inside,h,_,conn,same⟩ :=
    irreducibleRepresentative a m irr (LocalElimination.around b)
  have target : Subvariety W (Z ∩ W) := by
    refine ⟨h.1,inter_subset_right,fun q t => ?_⟩
    apply LocalElimination.changeSet (show EquationsAt q Z from inside t)
    exact (h.1.eventually_mem t).mono fun _ w => (and_iff_left w).symm
  filter_upwards [same.eventually_nhds] with q eq hit
  intro sub
  obtain ⟨T,inc,op,mem⟩ := _root_.mem_nhds_iff.mp (eq.and sub)
  have patch : A ∩ T ⊆ Z ∩ W := by
    rintro z ⟨member,small⟩
    exact ⟨(inc small).2 (Eq.mp (inc small).1 member),h.2.1 member⟩
  have full := propagate_patch h target conn op ⟨q,Eq.mpr eq.self_of_nhds hit,mem⟩ patch
  exact proper (same.mono fun _ r i => (full (Eq.mpr r i)).1)

/-- A regular point of the union belongs to exactly one branch.
The regular germ is irreducible, hence captured by one branch.
Any other branch meeting it would be locally contained in that one. -/
lemma regularBranch (a : EquationsAt p X) (data : Pieces p X s) (ir : Irredundant p s) :
    ∀ᶠ q in 𝓝 p, q ∈ Reg X → ∀ Y ∈ s, q ∈ Y →
      q ∈ Reg Y ∧ ∀ Z ∈ s, q ∈ Z → Z = Y := by
  classical
  have separated : ∀ᶠ q in 𝓝 p, ∀ Y ∈ s, ∀ Z ∈ s, q ∈ Y → Below q Y Z → Y = Z := by
    refine (eventually_all_finset s).mpr fun Y i => (eventually_all_finset s).mpr fun Z j => ?_
    by_cases eq : Y = Z
    · exact .of_forall fun _ _ _ => eq
    obtain ⟨analytic,m,irr⟩ := data.1 Y i
    have off := noContainment analytic m irr (data.1 Z j).1 (fun sub => eq (ir Y i Z j sub))
    exact off.mono fun _ h u v => False.elim (h u v)
  have around := (eventually_all_finset s).mpr fun Y i =>
    LocalElimination.around (data.1 Y i).1
  filter_upwards [separated,around,LocalElimination.around a,data.2.eventually_nhds]
    with q separate analytic localX cover
  intro reg Y i member
  have sub (Z) (j : Z ∈ s) : Below q Z X := cover.mono fun _ e m => e.mpr ⟨Z,j,m⟩
  obtain ⟨W,j,incl⟩ := PureEnvelope.capture localX ((sub Y i).self_of_nhds member)
    (regular_irreducible localX reg) s id analytic (cover.mono fun _ e => e.mp)
  have equality := separate Y i W j member ((sub Y i).trans incl)
  subst W
  refine ⟨?_,fun Z l h => separate Z l Y j h ((sub Z l).trans incl)⟩
  obtain ⟨k,g⟩ := reg
  exact ⟨k,graph_germ ((incl.and (sub Y i)).mono fun _ e => propext ⟨e.1,e.2⟩) g⟩

/-- Exceptions on Y are its intrinsic singular points together
with the intersections of Y with all the other branches. -/
def exceptions (s : Finset (Set (Space n))) (Y : Set (Space n)) :=
  Sing Y ∪ Y ∩ {z | ∃ Z ∈ s, Z ≠ Y ∧ z ∈ Z}

lemma equations (data : Pieces p X s) :
    EquationsAt p {z | ∃ Y ∈ s, z ∈ exceptions s Y} := by
  classical
  have eq : {z | ∃ Y ∈ s, z ∈ exceptions s Y} =
      {z | ∃ T ∈ s.image (exceptions s), z ∈ T} := by
    ext z
    simp
  rw [eq]
  apply RegularSeparation.finiteUnionEquations
  intro T h
  obtain ⟨Y,i,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨a,m,irr⟩ := data.1 Y i
  refine LocalElimination.union (theorem_6_5_11_irreducible a m irr) (meet_equations a ?_)
  have off : {z | ∃ Z ∈ s, Z ≠ Y ∧ z ∈ Z} = {z | ∃ Z ∈ s.erase Y, z ∈ Z} := by
    ext z
    simp only [mem_setOf_eq,Finset.mem_erase]
    exact exists_congr fun Z => by tauto
  rw [off]
  exact RegularSeparation.finiteUnionEquations _ fun _ j => (data.1 _ (Finset.mem_of_mem_erase j)).1

/-- Off all the other branches a chart of Y is a chart of X.
This uses relative closedness and the finiteness of the decomposition. -/
lemma chartOutside (data : Pieces p X s) :
    ∀ᶠ q in 𝓝 p, ∀ Y ∈ s, q ∈ Y → q ∉ exceptions s Y → q ∈ Reg X := by
  have closed := (eventually_all_finset s).mpr fun Z i => RegularSeparation.closedNear (data.1 Z i).1
  filter_upwards [closed,data.2.eventually_nhds] with q shut cover
  intro Y i hit off
  have reg : q ∈ Reg Y := by
    by_contra bad
    exact off (Or.inl ⟨hit,bad⟩)
  have avoid : ∀ᶠ z in 𝓝 q, ∀ Z ∈ s, Z ≠ Y → z ∉ Z := by
    refine (eventually_all_finset s).mpr fun Z j => ?_
    by_cases eq : Z = Y
    · exact .of_forall fun _ ne => False.elim (ne eq)
    have outside : q ∉ closure Z := fun h => off (Or.inr ⟨hit,Z,j,eq,shut Z j h⟩)
    exact (isClosed_closure.isOpen_compl.eventually_mem outside).mono
      fun _ h _ m => h (subset_closure m)
  have same : Y =ᶠ[𝓝 q] X := by
    filter_upwards [avoid,cover] with z avoids covered
    apply propext
    refine ⟨fun j => covered.mpr ⟨Y,i,j⟩,fun j => ?_⟩
    obtain ⟨Z,l,m⟩ := covered.mp j
    have eq : Z = Y := by
      by_contra ne
      exact avoids Z l ne m
    exact eq ▸ m
  obtain ⟨k,g⟩ := reg
  exact ⟨k,graph_germ same g⟩

/-- Combine the singular loci of the irreducible germs and their
pairwise intersections. The equality holds on one common neighborhood. -/
lemma atPoint (a : EquationsAt p X) : EquationsAt p (Sing X) := by
  obtain ⟨s,data,ir⟩ := proposition_6_7_3 a
  apply LocalElimination.changeSet (equations data)
  filter_upwards [data.2,regularBranch a data ir,chartOutside data] with q cover one chart
  constructor
  · rintro ⟨Y,i,bad⟩
    have member : q ∈ Y := bad.elim (fun h => h.1) (fun h => h.1)
    refine ⟨cover.mpr ⟨Y,i,member⟩,fun reg => ?_⟩
    obtain ⟨smooth,unique⟩ := one reg Y i member
    rcases bad with sing|⟨_,Z,j,ne,m⟩
    · exact sing.2 smooth
    exact ne (unique Z j m)
  rintro ⟨hit,bad⟩
  obtain ⟨Y,i,m⟩ := cover.mp hit
  refine ⟨Y,i,?_⟩
  by_contra off
  exact bad (chart Y i m off)

/-- The maximum on p. 186 exists for each nonempty subvariety.
The dimension of a regular chart never exceeds the ambient dimension. -/
lemma maximum (a : Subvariety U X) (m : X.Nonempty) : ∃ k, GlobalDimension X k := by
  let dimensions := {k | ∃ q, GraphAt X q k}
  obtain ⟨q,k,g⟩ := (lemma_6_5_10_nonempty a m).1
  have hit : dimensions.Nonempty := ⟨k,q,g⟩
  have bound : BddAbove dimensions := by
    refine ⟨n,?_⟩
    rintro _ ⟨_,chart⟩
    exact dimension_bound chart
  exact ⟨sSup dimensions,Nat.sSup_mem hit bound,fun _ j => le_csSup bound j⟩

end SingularBranches

/-- Theorem 6.5.11 (p. 187). The singular locus is a subvariety,
nowhere dense in X, of strictly smaller dimension. The comparison
for every singular chart applies even when there is no such chart.
For nonempty loci the maxima in the printed definition are attained. -/
theorem theorem_6_5_11 (a : Subvariety U X) :
    Sing X ⊆ X ∧ Subvariety U (Sing X) ∧ IsNowhereDense {z : X | z.val ∈ Sing X} ∧
    (∀ p l, GraphAt (Sing X) p l → ∃ᶠ z in 𝓝 p, ∃ k, l < k ∧ GraphAt X z k) ∧
    (X.Nonempty → ∃ k, GlobalDimension X k ∧ ∀ p l, GraphAt (Sing X) p l → l < k) ∧
    ((Sing X).Nonempty → ∃ k l, GlobalDimension X k ∧ GlobalDimension (Sing X) l ∧ l < k) ∧
    ∀ k l, GlobalDimension X k → GlobalDimension (Sing X) l → l < k := by
  have sub : Sing X ⊆ X := sdiff_subset
  have analytic : Subvariety U (Sing X) :=
    ⟨a.1,sub.trans a.2.1,fun p i => SingularBranches.atPoint (a.2.2 p i)⟩
  obtain ⟨nearby,strict,drop⟩ := theorem_6_5_11_dimension a
  refine ⟨sub,analytic,(theorem_6_5_11_topology a).2,nearby,?_,?_,drop⟩
  · intro nonempty
    obtain ⟨k,dim⟩ := SingularBranches.maximum a nonempty
    exact ⟨k,dim,strict k dim⟩
  intro singular
  obtain ⟨k,dim⟩ := SingularBranches.maximum a (singular.mono sub)
  obtain ⟨l,lower⟩ := SingularBranches.maximum analytic singular
  exact ⟨k,l,dim,lower,drop k l dim lower⟩

abbrev SingularLocusTheorem := @theorem_6_5_11

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

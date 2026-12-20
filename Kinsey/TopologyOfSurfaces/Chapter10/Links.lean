import Kinsey.TopologyOfSurfaces.Chapter10.Ceiling
import Kinsey.TopologyOfSurfaces.Chapter05.Cells
import Mathlib.Data.Fintype.BigOperators

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter04 Set
open scoped Classical
noncomputable section

inductive CyclicFlip : Room → Room → Prop
  | x (y z : I) : CyclicFlip (1,y,z) (0,unitInterval.symm y,z)
  | y (x z : I) : CyclicFlip (x,1,z) (x,0,unitInterval.symm z)
  | z (x y : I) : CyclicFlip (x,y,1) (unitInterval.symm x,y,0)

abbrev example_10_19 := Assembly CyclicFlip
abbrev CyclicallyFlippedCube := example_10_19

theorem p223_l02 :
    Relation.EqvGen CyclicFlip (1,0,1) (0,1,1) ∧
    Relation.EqvGen CyclicFlip (0,1,1) (0,0,0) ∧
    Relation.EqvGen CyclicFlip (0,0,0) (1,1,0) ∧
    ¬ Relation.EqvGen CyclicFlip (1,0,1) (1,1,1) := by
  let sign (p : Room) := coord p.1 * coord p.2.1 * coord p.2.2
  have rev (t) : coord (unitInterval.symm t) = -coord t := figure_10_16.2.2.2.2.2 t
  have h : Relation.EqvGen.setoid CyclicFlip ≤ Setoid.ker sign := by
    apply Setoid.eqvGen_le
    intro p q e
    change sign p = sign q
    cases e <;> simp [sign,rev,show coord 0 = -1 by norm_num [coord],
      show coord 1 = 1 by norm_num [coord]] <;> ring
  refine ⟨.rel _ _ (by simpa using CyclicFlip.x 0 1),
    .rel _ _ (by simpa using CyclicFlip.y 0 1),
    .symm _ _ (.rel _ _ (by simpa using CyclicFlip.x 1 0)),fun e => ?_⟩
  have eq : sign (1,0,1) = sign (1,1,1) := h e
  norm_num [sign,coord] at eq
abbrev FourCornersAndSeparateParityClass := p223_l02

variable {J X : Type} [TopologicalSpace X]

def adjacent (C : Cells J X) (K : Set J) (i j : J) :=
  i ∈ ExactSkeleton C K 3 ∧ j ∈ ExactSkeleton C K 3 ∧
    ∃ k ∈ ExactSkeleton C K 2, k ∈ C.faces i ∧ k ∈ C.faces j

/-- The incidence predicate is for a supplied polyhedral gluing. `≤` on
cells includes the solid itself; the relation `C.faces` is strict. -/
def definition_10_20 (C : Cells J X) (K : Set J) :=
  CellComplex C K ∧ HasDimension C K 3 ∧ IsConnected (Realization C K) ∧
  (∀ i ∈ K, ∃ j ∈ ExactSkeleton C K 3, i = j ∨ i ∈ C.faces j) ∧
  (∀ i ∈ ExactSkeleton C K 2,
    ∃ a b, a ≠ b ∧ ∀ j, (j ∈ ExactSkeleton C K 3 ∧ i ∈ C.faces j) ↔ j = a ∨ j = b) ∧
  ∀ i ∈ ExactSkeleton C K 3, ∀ j ∈ ExactSkeleton C K 3,
    Relation.ReflTransGen (adjacent C K) i j
abbrev ThreePseudomanifoldIncidence := @definition_10_20

def definition_10_23 (X : Type) [TopologicalSpace X] :=
  Manifold 3 X ∧ ∃ S : Set X, Nonempty (KleinBottle ≃ₜ S)
abbrev NonorientableByBottle := definition_10_23

theorem p223_l27 (d : J → ℕ) (s : Finset J) (h : ∀ i ∈ s, d i ≤ 3) :
    Chapter05.alternating d s = (Chapter05.level d s 0 : ℤ) -
      Chapter05.level d s 1 + Chapter05.level d s 2 - Chapter05.level d s 3 := by
  have count (n) : (Chapter05.level d s n : ℤ) = ∑ i ∈ s, if d i = n then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter]; simp [Chapter05.level]
  unfold Chapter05.alternating
  rw [count,count,count,count,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hd : d i = 0 ∨ d i = 1 ∨ d i = 2 ∨ d i = 3 := by have := h i hi; omega
  rcases hd with e|e|e|e <;> norm_num [e]
abbrev FourTermCellEuler := @p223_l27

structure Pairing (A : Type) where
  mate : A → A
  twice : Function.Involutive mate
  free : ∀ a, mate a ≠ a

namespace Pairing
variable {A : Type} [Fintype A] (P : Pairing A)

def first (x : A) := Fintype.equivFin A x < Fintype.equivFin A (P.mate x)
def classes := Fintype.card {x // P.first x}

lemma pairCount : Fintype.card A = 2 * P.classes := by
  have flip (x : A) : P.first (P.mate x) ↔ ¬ P.first x := by
    unfold first
    rw [P.twice,not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left
      (fun e => P.free x ((Fintype.equivFin A).injective e)))
  let e : {x // P.first x} ≃ {x // ¬ P.first x} :=
    { toFun := fun x => ⟨P.mate x.val,fun h => (flip _).mp h x.property⟩
      invFun := fun x => ⟨P.mate x.val,(flip _).mpr x.property⟩
      left_inv := fun x => Subtype.ext (P.twice _)
      right_inv := fun x => Subtype.ext (P.twice _) }
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype_compl] at h
  have := Fintype.card_subtype_le P.first
  unfold classes
  omega

end Pairing

/-- Original endpoints, original corners and final endpoints all have a
well-defined final vertex. An original endpoint indexes the outgoing side
of its corner polygon. A loop contributes two distinct endpoint flags. -/
structure Census where
  V : ℕ
  E : ℕ
  S : ℕ
  V₀ : ℕ
  E₀ : ℕ
  F₀ : ℕ
  endpoint : Fin E × Bool → Fin V
  rawEnd : Fin E₀ × Bool → Fin V
  corner : Fin V₀ → Fin V
  pairs : ∀ i, Pairing {a // rawEnd a = i}
  faces : Pairing (Fin F₀)

namespace Census
variable (D : Census)

def v (i : Fin D.V) := Fintype.card {a // D.endpoint a = i}
def raw (i : Fin D.V) := Fintype.card {a // D.rawEnd a = i}
def f (i : Fin D.V) := Fintype.card {a // D.corner a = i}
def edge (i : Fin D.V) := (D.pairs i).classes
def F := D.faces.classes
def chi : ℤ := (D.V : ℤ) - D.E + D.F - D.S

private lemma count {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (g : A → B) :
    Fintype.card A = ∑ i, Fintype.card {a // g a = i} := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv g).symm

theorem figure_10_22 : 2 * D.E = ∑ i, D.v i := by
  simpa [v,mul_comm] using count D.endpoint
abbrev EdgeEndpointsCountLinkVertices := figure_10_22

theorem figure_10_23 : D.V₀ = ∑ i, D.f i := by
  simpa [f] using count D.corner
abbrev OriginalCornersCountLinkFaces := figure_10_23

theorem p224_l08 (i : Fin D.V) : D.raw i = 2 * D.edge i :=
  (D.pairs i).pairCount
abbrev PolygonFlagsPairAcrossLinkEdges := p224_l08

theorem exercise_10_8_1 : 2 * D.E₀ = ∑ i, D.raw i := by
  simpa [raw,mul_comm] using count D.rawEnd
abbrev OriginalEndpointsCountAllPolygonCorners := exercise_10_8_1

theorem exercise_10_8_2 : 2 * D.E₀ = ∑ i, 2 * D.edge i := by
  rw [D.exercise_10_8_1]
  exact Finset.sum_congr rfl (fun i _ => D.p224_l08 i)
abbrev OriginalEndpointsCountPairedPolygonSides := exercise_10_8_2

theorem exercise_10_8_3 : D.E₀ = ∑ i, D.edge i := by
  have h := D.exercise_10_8_2
  rw [← Finset.mul_sum] at h
  omega
abbrev OriginalEdgesCountLinkEdges := exercise_10_8_3

theorem p224_l14 :
    2 * (D.E : ℤ) - D.E₀ + D.V₀ =
      ∑ i, ((D.v i : ℤ) - D.edge i + D.f i) := by
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,
    ← Nat.cast_sum,← D.figure_10_22,← D.figure_10_23,← D.exercise_10_8_3]
  norm_cast
abbrev TotalOfLinkCharacteristics := p224_l14

theorem p225_l02 : D.F₀ = 2 * D.F := by
  simpa [F] using D.faces.pairCount
abbrev FacePairCount := p225_l02

theorem theorem_10_21_census
    (shells : (D.V₀ : ℤ) - D.E₀ + D.F₀ = 2 * D.S)
    (links : ∀ i, (D.v i : ℤ) - D.edge i + D.f i = 2) : D.chi = 0 := by
  have h := D.p224_l14
  simp only [links,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [D.p225_l02] at shells
  push_cast at shells
  unfold chi
  linarith
abbrev SphericalLinksAndShellsForceZero := theorem_10_21_census

theorem theorem_10_22_census
    (shells : (D.V₀ : ℤ) - D.E₀ + D.F₀ = 2 * D.S)
    (upper : ∀ i, (D.v i : ℤ) - D.edge i + D.f i ≤ 2) :
    D.chi = 0 ↔ ∀ i, (D.v i : ℤ) - D.edge i + D.f i = 2 := by
  refine ⟨fun h => ?_,D.theorem_10_21_census shells⟩
  have eq : (∑ i, ((D.v i : ℤ) - D.edge i + D.f i)) = ∑ _ : Fin D.V, (2:ℤ) := by
    rw [← D.p224_l14,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [D.p225_l02] at shells
    push_cast at shells
    unfold chi at h
    linarith
  exact fun i => (Finset.sum_eq_sum_iff_of_le (fun j _ => upper j)).mp eq i (Finset.mem_univ _)
abbrev ZeroForcesEveryLinkToAttainTwo := theorem_10_22_census

end Census
end
end Kinsey.TopologyOfSurfaces.Chapter10

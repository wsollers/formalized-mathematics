import Kinsey.TopologyOfSurfaces.Chapter06.Boundary
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section

variable {U C L A : Type} [AddCommGroup U] [AddCommGroup C] [AddCommGroup L]
  [AddCommGroup A] (d : C →ₗ[ℤ] L) (b : U →ₗ[ℤ] C)

def definition_6_8 (x : C) := d x = 0
abbrev IsCycle := @definition_6_8

theorem exercise_6_4 : {x | IsCycle d x} = (LinearMap.ker d : Set C) := rfl
abbrev CyclesFormKernel := @exercise_6_4

def definition_6_9 (x : C) := IsCycle d x ∧ ∃ y, b y = x
abbrev IsBoundary := @definition_6_9

theorem exercise_6_5 (sq : ∀ y, d (b y) = 0) :
    {x | IsBoundary d b x} = (LinearMap.range b : Set C) := by
  ext x
  refine ⟨fun h => h.2,?_⟩
  rintro ⟨y,rfl⟩
  exact ⟨sq y,y,rfl⟩
abbrev BoundariesFormImage := @exercise_6_5

theorem exercise_6_8 (sq : ∀ y, d (b y) = 0) : LinearMap.range b ≤ LinearMap.ker d := by
  rintro _ ⟨y,rfl⟩
  exact sq y
abbrev EveryBoundaryIsACycle := @exercise_6_8

def definition_6_12 (x y : C) := x - y ∈ LinearMap.range b
abbrev Homologous := @definition_6_12

theorem theorem_6_13 (x y z w : C) :
    Homologous b x x ∧
    (Homologous b x y → Homologous b y x) ∧
    (Homologous b x y → Homologous b y z → Homologous b x z) ∧
    (Homologous b x y → Homologous b z w → Homologous b (x+z) (y+w)) := by
  refine ⟨⟨0,by simp⟩,?_,?_,?_⟩
  · rintro ⟨u,hu⟩
    exact ⟨-u,by rw [map_neg,hu]; abel⟩
  · rintro ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [map_add,hu,hv]; abel⟩
  · rintro ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [map_add,hu,hv]; abel⟩
abbrev HomologyLaws := @theorem_6_13

theorem exercise_6_9 : Equivalence (Homologous b) ∧
    ∀ x y z w, Homologous b x y → Homologous b z w → Homologous b (x+z) (y+w) :=
  ⟨⟨fun x => (theorem_6_13 b x x x x).1,fun {x y} => (theorem_6_13 b x y y y).2.1,
    fun {x y z} => (theorem_6_13 b x y z z).2.2.1⟩,
    fun x y z w => (theorem_6_13 b x y z w).2.2.2⟩
abbrev HomologyIsAdditiveEquivalence := @exercise_6_9

-- A chain, not one cell: changed because of Errata Kinsey-036.
theorem p136_l09 (x : C) : Homologous b x 0 ↔ ∃ y, b y = x := by
  unfold Homologous definition_6_12
  rw [sub_zero] <;> rfl
abbrev NullClassExactlyWhenFilled := @p136_l09

def relations : Submodule ℤ (LinearMap.ker d) :=
  (LinearMap.range b).comap (LinearMap.ker d).subtype

abbrev definition_6_14 := (LinearMap.ker d) ⧸ relations d b
abbrev Homology := @definition_6_14

theorem p137_l05 (x y : LinearMap.ker d) :
    (relations d b).mkQ x = (relations d b).mkQ y ↔ Homologous b x.val y.val :=
  Submodule.Quotient.eq (relations d b)
abbrev EqualityOfClasses := @p137_l05

/-- The square-zero check is part of each computation, including the
ones given by coordinates rather than by an attaching word. -/
def Computes (G : Type) [AddCommGroup G] :=
  (∀ y, d (b y) = 0) ∧ Nonempty (Homology d b ≃ₗ[ℤ] G)

lemma computeOnCycles (sq : ∀ y, d (b y) = 0)
    (f : LinearMap.ker d →ₗ[ℤ] A) (onto : Function.Surjective f)
    (hf : ∀ x : LinearMap.ker d, f x = 0 ↔ ∃ y, b y = x.val) :
    Computes d b A := by
  have eq : relations d b = LinearMap.ker f := by
    ext x
    exact (hf x).symm
  exact ⟨sq,⟨(Submodule.quotEquivOfEq _ _ eq).trans (f.quotKerEquivOfSurjective onto)⟩⟩

theorem computation_6_15 (sq : ∀ y, d (b y) = 0) (f : C →ₗ[ℤ] A)
    (onto : ∀ a, ∃ x, d x = 0 ∧ f x = a)
    (hf : ∀ x, d x = 0 → (f x = 0 ↔ ∃ y, b y = x)) : Computes d b A := by
  apply computeOnCycles d b sq (f.comp (LinearMap.ker d).subtype) _ (fun x => hf x.val x.property)
  intro a
  obtain ⟨x,hx,h⟩ := onto a
  exact ⟨⟨x,hx⟩,h⟩
abbrev ComputeByCompleteCycleCoordinates := @computation_6_15

abbrev Null := Fin 0 → ℤ

lemma exactResult (sq : ∀ y, d (b y) = 0) (h : ∀ x, d x = 0 → ∃ y, b y = x) :
    Computes d b Null := by
  apply computation_6_15 d b sq (0 : C →ₗ[ℤ] Null)
  · exact fun _ => ⟨0,map_zero _,Subsingleton.elim _ _⟩
  · exact fun x hx => ⟨fun _ => h x hx,fun _ => rfl⟩

theorem computation_6_15_3a (sq : ∀ y, d (b y) = 0) (h : ∀ x, d x = 0 → x = 0) :
    Computes d b Null :=
  exactResult d b sq fun x hx => ⟨0,(map_zero b).trans (h x hx).symm⟩
abbrev NoCyclesNoHomology := @computation_6_15_3a

theorem computation_6_15_4a [Subsingleton U] : LinearMap.range b = ⊥ := by
  have : b = 0 := LinearMap.ext fun y => (congrArg b (Subsingleton.elim y 0)).trans (map_zero b)
  simp [this]
abbrev TopBoundariesVanish := @computation_6_15_4a

theorem computation_6_15_4c (hb : LinearMap.range b = ⊥) :
    Computes d b (LinearMap.ker d) := by
  have z (y) : b y = 0 := by
    have hy : b y ∈ LinearMap.range b := ⟨y,rfl⟩
    simpa [hb] using hy
  apply computeOnCycles d b (by simp [z]) LinearMap.id Function.surjective_id
  intro x
  change x = 0 ↔ _
  constructor
  · rintro rfl
    exact ⟨0,z _⟩
  · rintro ⟨y,hy⟩
    exact Subtype.ext (hy.symm.trans (z y))
abbrev NoRelationsLeavesCycles := @computation_6_15_4c

lemma freeResult (L C U : Type) [AddCommGroup L] [AddCommGroup C] [AddCommGroup U] :
    Computes (0 : C →ₗ[ℤ] L) (0 : U →ₗ[ℤ] C) C := by
  apply computation_6_15 _ _ (fun _ => rfl) LinearMap.id
  · exact fun x => ⟨x,rfl,rfl⟩
  · exact fun x _ => ⟨fun h => ⟨0,Eq.symm h⟩,fun ⟨_,h⟩ => Eq.symm h⟩

def Answer (T M B : Type) [AddCommGroup T] [AddCommGroup M] [AddCommGroup B] :=
  Computes b (0 : Null →ₗ[ℤ] U) T ∧ Computes d b M ∧ Computes (0 : L →ₗ[ℤ] Null) d B

def integral (f : C → A) (h : ∀ x y, f (x+y) = f x + f y) : C →ₗ[ℤ] A :=
  (AddMonoidHom.mk' f h).toIntLinearMap

@[simp] lemma integral_apply (f : C → A) (h : ∀ x y, f (x+y) = f x + f y) (x) :
    integral f h x = f x := rfl

end
end Kinsey.TopologyOfSurfaces.Chapter06

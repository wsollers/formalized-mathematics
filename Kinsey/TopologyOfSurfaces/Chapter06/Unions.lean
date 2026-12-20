import Kinsey.TopologyOfSurfaces.Chapter06.Components
import Kinsey.TopologyOfSurfaces.Chapter06.Examples
import Mathlib.LinearAlgebra.Finsupp.SumProd

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section

variable {U C L U' C' L' N : Type}
  [AddCommGroup U] [AddCommGroup C] [AddCommGroup L]
  [AddCommGroup U'] [AddCommGroup C'] [AddCommGroup L'] [AddCommGroup N]
  (d : C →ₗ[ℤ] L) (b : U →ₗ[ℤ] C) (e : C' →ₗ[ℤ] L') (a : U' →ₗ[ℤ] C')

abbrev p145_l33 := LinearMap.prodMap d e
abbrev DisjointBoundary := @p145_l33

def theorem_6_21_cells (I J : Type) : Chain (I ⊕ J) ≃ₗ[ℤ] Chain I × Chain J :=
  Finsupp.sumFinsuppLEquivProdFinsupp ℤ
abbrev DisjointCellCoordinates := theorem_6_21_cells

lemma productCalculation (out : C × C' →ₗ[ℤ] N)
    (split : ∀ x, out x = 0 ↔ d x.1 = 0 ∧ e x.2 = 0)
    (h : ∀ y, d (b y) = 0) (k : ∀ y, e (a y) = 0) :
    Computes out (b.prodMap a) (Homology d b × Homology e a) := by
  let left : LinearMap.ker out →ₗ[ℤ] LinearMap.ker d :=
    integral (fun x => ⟨x.val.1,((split _).mp x.property).1⟩) (by intros; rfl)
  let right : LinearMap.ker out →ₗ[ℤ] LinearMap.ker e :=
    integral (fun x => ⟨x.val.2,((split _).mp x.property).2⟩) (by intros; rfl)
  let q := ((relations d b).mkQ.comp left).prod ((relations e a).mkQ.comp right)
  apply computeOnCycles _ _ (fun y => (split _).mpr ⟨h _,k _⟩) q
  · rintro ⟨x,y⟩
    obtain ⟨i,rfl⟩ := (relations d b).mkQ_surjective x
    obtain ⟨j,rfl⟩ := (relations e a).mkQ_surjective y
    exact ⟨⟨(i.val,j.val),(split _).mpr ⟨i.property,j.property⟩⟩,rfl⟩
  · intro x
    change ((relations d b).mkQ (left x),(relations e a).mkQ (right x)) = (0,0) ↔ _
    rw [Prod.mk.injEq,Submodule.mkQ_apply,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      exact ⟨(u,v),Prod.ext hu hv⟩
    · rintro ⟨y,hy⟩
      exact ⟨⟨y.1,congrArg Prod.fst hy⟩,⟨y.2,congrArg Prod.snd hy⟩⟩

theorem theorem_6_21 (h : ∀ y, d (b y) = 0) (k : ∀ y, e (a y) = 0) :
    Computes (d.prodMap e) (b.prodMap a) (Homology d b × Homology e a) :=
  productCalculation d b e a _ (fun _ => ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,
    fun h => Prod.ext h.1 h.2⟩) h k
abbrev DisjointUnionHomology := @theorem_6_21

theorem exercise_6_11 (h : ∀ y, d (b y) = 0) (k : ∀ y, e (a y) = 0) :
    Nonempty (Homology (d.prodMap e) (b.prodMap a) ≃ₗ[ℤ] Homology d b × Homology e a) :=
  (theorem_6_21 d b e a h k).2
abbrev SplitDisjointClasses := @exercise_6_11

/-- With a marked vertex, record total coefficient first, then every
coefficient except that of the marked vertex. Edges preserve the total. -/
def augmented : C →ₗ[ℤ] ℤ × L := (0 : C →ₗ[ℤ] ℤ).prod d

def p146_l07 := augmented (d.prodMap e)
abbrev WedgeBoundary := @p146_l07

theorem theorem_6_22_cells {I X : Type} [TopologicalSpace X] (D : Chapter04.Cells I X)
    (K L : Set I) (hK : Chapter04.CellComplex D K) (hL : Chapter04.CellComplex D L)
    (p : I) (hp : D.dim p = 0) (pk : p ∈ K) (pl : p ∈ L)
    (meet : Chapter04.Realization D K ∩ Chapter04.Realization D L = D.core p) :
    Chapter04.CellComplex D (K ∪ L) := by
  have cross (i j) (hi : i ∈ K) (hj : j ∈ L) (ne : i ≠ j) :
      Disjoint (D.core i) (D.core j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h : x ∈ D.core p := by
      rw [← meet]
      exact ⟨Set.mem_iUnion₂.mpr ⟨i,hi,subset_closure hx⟩,
        Set.mem_iUnion₂.mpr ⟨j,hj,subset_closure hy⟩⟩
    by_cases e : i = p
    · subst i
      exact Set.disjoint_left.mp (hL.2.2.2 pl hj ne) h hy
    · exact Set.disjoint_left.mp (hK.2.2.2 hi pk e) hx h
  refine ⟨hK.1.union hL.1,?_,?_,?_⟩
  · rintro i (hi|hi)
    · exact hK.2.1 i hi
    · exact hL.2.1 i hi
  · rintro i (hi|hi) j hj
    · exact Or.inl (hK.2.2.1 i hi hj)
    · exact Or.inr (hL.2.2.1 i hi hj)
  · rintro i (hi|hi) j (hj|hj) ne
    · exact hK.2.2.2 hi hj ne
    · exact cross i j hi hj ne
    · exact (cross j i hj hi ne.symm).symm
    · exact hL.2.2.2 hi hj ne
abbrev GluingAtOneVertexIsAComplex := @theorem_6_22_cells

theorem theorem_6_22_1 (h : ∀ y, d (b y) = 0) (k : ∀ y, e (a y) = 0) :
    Computes (p146_l07 d e) (b.prodMap a)
      (Homology (augmented d) b × Homology (augmented e) a) := by
  apply productCalculation (augmented d) b (augmented e) a
  · intro x
    simp [p146_l07,augmented,Prod.ext_iff]
  · exact fun y => Prod.ext rfl (h y)
  · exact fun y => Prod.ext rfl (k y)
abbrev WedgeOneCyclesSplit := @theorem_6_22_1

theorem theorem_6_22_0 (h : Function.Surjective d) (k : Function.Surjective e) :
    Computes (0 : ℤ × L × L' →ₗ[ℤ] Null) (p146_l07 d e) ℤ := by
  apply computation_6_15 _ _ (fun _ => rfl) (LinearMap.fst ℤ ℤ (L × L'))
  · exact fun z => ⟨(z,0,0),rfl,rfl⟩
  · rintro ⟨z,x,y⟩ _
    obtain ⟨u,rfl⟩ := h x
    obtain ⟨v,rfl⟩ := k y
    exact ⟨fun hz => ⟨(u,v),Prod.ext (Eq.symm hz) rfl⟩,
      fun ⟨_,hz⟩ => (congrArg Prod.fst hz).symm⟩
abbrev WedgeHasOneComponent := @theorem_6_22_0

theorem theorem_6_22_higher (h : ∀ y, d (b y) = 0) (k : ∀ y, e (a y) = 0) :
    Computes (d.prodMap e) (b.prodMap a) (Homology d b × Homology e a) :=
  theorem_6_21 d b e a h k
abbrev WedgeAboveDegreeOne := @theorem_6_22_higher

open Chapter05

def forgetRoot {V : Type} : Chain (Option V) →ₗ[ℤ] Chain V :=
  definition_6_7 (fun v => v.elim 0 atom)

def rootCoordinates (V : Type) : Chain (Option V) →ₗ[ℤ] ℤ × Chain V :=
  (definition_6_7 (fun _ : Option V => (1 : ℤ))).prod forgetRoot

theorem theorem_6_22_coordinates {V E : Type} (L : Links (Option V) E) :
    Function.Bijective (rootCoordinates V) ∧
    (rootCoordinates V).comp (incidence L) = augmented (forgetRoot.comp (incidence L)) := by
  let f := rootCoordinates V
  let r := atom (none : Option V)
  let lift := definition_6_7 (fun v : V => atom (some v) - r)
  let g : ℤ × Chain V →ₗ[ℤ] Chain (Option V) :=
    integral (fun x => x.1 • r + lift x.2) (by intros; simp [add_smul]; abel)
  have left : g.comp f = LinearMap.id := by
    apply cells_ext
    rintro (_|v) <;> simp [f,g,rootCoordinates,forgetRoot,lift,r] <;> abel
  have reduce : f.comp lift = (LinearMap.inr ℤ ℤ (Chain V)) := by
    apply cells_ext
    intro v
    simp [f,rootCoordinates,lift,r,forgetRoot]
  have right (x : ℤ × Chain V) : f (g x) = x := by
    have hr : f r = (1,0) := by simp [f,r,rootCoordinates,forgetRoot]
    change f (x.1 • r + lift x.2) = x
    rw [map_add,map_smul,hr,← LinearMap.comp_apply f lift,reduce]
    ext <;> simp
  refine ⟨⟨(show Function.LeftInverse g f from fun x => LinearMap.congr_fun left x).injective,
    fun x => ⟨g x,right x⟩⟩,?_⟩
  apply cells_ext
  intro e
  simp [rootCoordinates,incidence,ends,augmented]
abbrev SplitOffRootTotal := @theorem_6_22_coordinates

theorem exercise_6_12_reduction {V E : Type} [Fintype E] (L : Links (Option V) E)
    (h : Spans L Finset.univ) :
    Function.Surjective (forgetRoot.comp (incidence L)) := by
  classical
  let f := forgetRoot.comp (incidence L)
  have lifts (v : V) : ∃ x, f x = atom v := by
    obtain ⟨x,hx⟩ := (p135_l22 L (some v) none).mpr (h.2 _ _)
    exact ⟨x,by simp [f,hx,forgetRoot]⟩
  choose g hg using lifts
  have right : f.comp (definition_6_7 g) = LinearMap.id := by
    apply cells_ext
    intro i
    rw [LinearMap.comp_apply,onAtom,hg] <;> rfl
  exact fun x => ⟨definition_6_7 g x,LinearMap.congr_fun right x⟩
abbrev PathsGenerateNonrootCoordinates := @exercise_6_12_reduction

theorem exercise_6_12 (hd : Function.Surjective d) (he : Function.Surjective e)
    (h : ∀ y, d (b y) = 0) (k : ∀ y, e (a y) = 0) :
    Computes (0 : ℤ × L × L' →ₗ[ℤ] Null) (p146_l07 d e) ℤ ∧
    Computes (p146_l07 d e) (b.prodMap a)
      (Homology (augmented d) b × Homology (augmented e) a) ∧
    Computes (b.prodMap a) ((0 : Null →ₗ[ℤ] U).prodMap (0 : Null →ₗ[ℤ] U'))
      (Homology b (0 : Null →ₗ[ℤ] U) × Homology a (0 : Null →ₗ[ℤ] U')) :=
  ⟨theorem_6_22_0 d e hd he,theorem_6_22_1 d b e a h k,
    theorem_6_22_higher b 0 a 0 (by simp) (by simp)⟩
abbrev SharedRootComputation := @exercise_6_12

theorem figure_6_29_core : Answer (0 : ℤ →ₗ[ℤ] Pair) (0 : Pair →ₗ[ℤ] ℤ) Pair ℤ Pair :=
  ⟨freeResult _ _ _,freeResult _ _ _,freeResult _ _ _⟩
abbrev TwoComponentsTwoShellsOneLoop := figure_6_29_core

/-- Two component totals and the remaining vertex coordinates. There is
one path to each nonroot vertex in the attached forest. -/
theorem figure_6_29_forest (T : Type) [AddCommGroup T] :
    let d := integral (fun x : ℤ × T => ((0 : Pair), x.2)) (by intros; simp)
    Answer d (0 : Pair →ₗ[ℤ] ℤ × T) Pair ℤ Pair := by
  intro d
  refine ⟨freeResult _ _ _,?_,?_⟩
  · apply computation_6_15 _ _ (by simp) (LinearMap.fst ℤ ℤ T)
    · exact fun z => ⟨(z,0),rfl,rfl⟩
    · rintro ⟨z,t⟩ h
      have ht : t = 0 := congrArg Prod.snd h
      subst t
      simp [Prod.ext_iff,eq_comm]
  · apply computation_6_15 _ _ (fun _ => rfl) (LinearMap.fst ℤ Pair T)
    · exact fun z => ⟨(z,0),rfl,rfl⟩
    · rintro ⟨z,t⟩ _
      exact ⟨fun h => ⟨(0,t),Prod.ext (Eq.symm h) rfl⟩,
        fun ⟨_,h⟩ => (congrArg Prod.fst h).symm⟩
abbrev TwoComponentsWithTreeAttachments := figure_6_29_forest

theorem p146_l16 : Answer (0 : Pair →ₗ[ℤ] ℤ) (klein 0) Null (ℤ × ZMod 2) ℤ :=
  example_6_19
abbrev CircleWedgedToProjectivePlane := p146_l16

end
end Kinsey.TopologyOfSurfaces.Chapter06

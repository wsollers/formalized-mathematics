import Laures.ABasicCourseInTopology.Chapter08.FieldActions
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Etale.Field
import Mathlib.Algebra.Category.CommAlgCat.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open CategoryTheory
universe u

namespace EtaleAlgebras
variable (k E : Type u) [Field k] [Field E] [Algebra k E]

abbrev Automorphisms := E ≃ₐ[k] E

variable {k E}

def move {A : Type*} [CommRing A] [Algebra k A] (g : Automorphisms k E) (φ : A →ₐ[k] E) : A →ₐ[k] E :=
  g.toAlgHom.comp φ

lemma moveApply {A : Type*} [CommRing A] [Algebra k A] (g : Automorphisms k E) (φ : A →ₐ[k] E) (a : A) :
    move g φ a = g (φ a) := rfl

section Fields
variable {K : Type*} [Field K] [Algebra k K]

-- All embeddings of a field into a normal extension are conjugate.
lemma conjugate [Normal k E] (φ ψ : K →ₐ[k] E) : ∃ g : Automorphisms k E, move g φ = ψ := by
  let χ : φ.fieldRange ≃ₐ[k] ψ.fieldRange :=
    (AlgEquiv.ofInjectiveField φ).symm.trans (AlgEquiv.ofInjectiveField ψ)
  refine ⟨χ.liftNormal E,AlgHom.ext fun x => ?_⟩
  refine (χ.liftNormal_commutes E (AlgEquiv.ofInjectiveField φ x)).trans ?_
  exact congrArg (fun z => (AlgEquiv.ofInjectiveField ψ z).val)
    ((AlgEquiv.ofInjectiveField φ).symm_apply_apply x)

lemma fixedValue [IsGalois k E] (φ : K →ₐ[k] E) (y : E)
    (fixed : ∀ g : Automorphisms k E, move g φ = φ → g y = y) : ∃ x, φ x = y := by
  have member : y ∈ φ.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup φ.fieldRange]
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro g stable
    apply fixed
    ext x
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp stable (φ x) ⟨x,rfl⟩
  exact member
end Fields

section Products
variable {I : Type*} [Finite I] {F : I → Type*} [∀ i, Field (F i)] [∀ i, Algebra k (F i)]

-- A homomorphism from a finite product of fields sees just one factor.
lemma oneFactor (φ : (∀ i, F i) →ₐ[k] E) : ∃ i, ∃ ψ : F i →ₐ[k] E, φ = ψ.comp (Pi.evalAlgHom k F i) := by
  classical
  letI := Fintype.ofFinite I
  have total : ∑ i, φ (Pi.single i 1) = 1 := by
    rw [← map_sum,Finset.univ_sum_single (fun i => (1 : F i))]
    exact map_one φ
  obtain ⟨i,_,nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero (total.trans_ne one_ne_zero)
  have idempotent : φ (Pi.single i 1) * φ (Pi.single i 1) = φ (Pi.single i 1) := by
    rw [← map_mul,← Pi.single_mul,one_mul]
  have unit : φ (Pi.single i 1) = 1 := mul_right_cancel₀ nonzero (idempotent.trans (one_mul _).symm)
  have value (f : ∀ i, F i) : φ (Pi.single i (f i)) = φ f := by
    calc
      _ = φ (f * Pi.single i 1) := by
        congr 1
        ext j
        by_cases same : j = i
        · subst j
          simp
        · simp [same]
      _ = _ := by rw [map_mul,unit,mul_one]
  refine ⟨i,{
    toFun x := φ (Pi.single i x)
    map_one' := unit
    map_zero' := by rw [Pi.single_zero,map_zero]
    map_add' x y := by rw [Pi.single_add,map_add]
    map_mul' x y := by rw [Pi.single_mul,map_mul]
    commutes' c := (value (algebraMap k (∀ i, F i) c)).trans (φ.commutes c) },AlgHom.ext fun f => ?_⟩
  exact (value f).symm
end Products

section Algebras
variable (A : Type u) [CommRing A] [Algebra k A]

lemma splitting [Algebra.Etale k A] : ∃ (I : Type u) (_ : Finite I) (F : I → Type u) (_ : ∀ i, Field (F i))
    (_ : ∀ i, Algebra k (F i)) (_ : A ≃ₐ[k] ∀ i, F i), ∀ i, Module.Finite k (F i) ∧ Algebra.IsSeparable k (F i) :=
  (Algebra.Etale.iff_exists_algEquiv_prod k A).mp inferInstance

variable {A}

lemma oneFactorOf {I : Type*} [Finite I] {F : I → Type*} [∀ i, Field (F i)] [∀ i, Algebra k (F i)]
    (e : A ≃ₐ[k] ∀ i, F i) (φ : A →ₐ[k] E) :
    ∃ i, ∃ ψ : F i →ₐ[k] E, ∀ a, φ a = ψ (e a i) := by
  obtain ⟨i,ψ,equal⟩ := oneFactor (φ.comp e.symm.toAlgHom)
  refine ⟨i,ψ,fun a => ?_⟩
  have value := DFunLike.congr_fun equal (e a)
  change φ (e.symm (e a)) = ψ (e a i) at value
  rwa [e.symm_apply_apply] at value

instance finiteHoms [Algebra.Etale k A] : Finite (A →ₐ[k] E) := by
  obtain ⟨I,_,F,_,_,e,finite⟩ := splitting (k := k) A
  have modules : ∀ i, Module.Finite k (F i) := fun i => (finite i).1
  let assemble (p : Σ i, F i →ₐ[k] E) : A →ₐ[k] E := (p.2.comp (Pi.evalAlgHom k F p.1)).comp e.toAlgHom
  refine Finite.of_surjective assemble fun φ => ?_
  obtain ⟨i,ψ,equal⟩ := oneFactorOf e φ
  exact ⟨⟨i,ψ⟩,AlgHom.ext fun a => (equal a).symm⟩

lemma openStabilizer [Algebra.Etale k A] (φ : A →ₐ[k] E) :
    ∃ U : Subgroup (Automorphisms k E), IsOpen (U : Set (Automorphisms k E)) ∧ ∀ g ∈ U, move g φ = φ := by
  obtain ⟨I,_,F,_,_,e,finite⟩ := splitting (k := k) A
  obtain ⟨i,ψ,equal⟩ := oneFactorOf e φ
  letI : Module.Finite k (F i) := (finite i).1
  letI : FiniteDimensional k ψ.fieldRange := LinearMap.finiteDimensional_range ψ.toLinearMap
  refine ⟨ψ.fieldRange.fixingSubgroup,IntermediateField.fixingSubgroup_isOpen _,fun g stable => ?_⟩
  ext a
  rw [moveApply,equal]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp stable _ ⟨e a i,rfl⟩

-- An equivariant scalar function on all embeddings is evaluation at one element.
lemma evaluationUnique [IsSepClosed E] [Algebra.Etale k A] (a b : A)
    (same : ∀ φ : A →ₐ[k] E, φ a = φ b) : a = b := by
  obtain ⟨I,_,F,_,_,e,finite⟩ := splitting (k := k) A
  apply e.injective
  funext i
  letI := (finite i).2
  let ψ : F i →ₐ[k] E := IsSepClosed.lift
  exact ψ.injective (same ((ψ.comp (Pi.evalAlgHom k F i)).comp e.toAlgHom))

lemma evaluationExists [IsSepClosed E] [IsGalois k E] [Algebra.Etale k A] (h : (A →ₐ[k] E) → E)
    (equivariant : ∀ g φ, h (move g φ) = g (h φ)) : ∃ a, ∀ φ, h φ = φ a := by
  obtain ⟨I,_,F,_,_,e,finite⟩ := splitting (k := k) A
  have separable : ∀ i, Algebra.IsSeparable k (F i) := fun i => (finite i).2
  let ψ (i) : F i →ₐ[k] E := IsSepClosed.lift
  let base (i) : A →ₐ[k] E := ((ψ i).comp (Pi.evalAlgHom k F i)).comp e.toAlgHom
  have values (i) : ∃ x, ψ i x = h (base i) := by
    refine fixedValue (ψ i) _ fun g stable => ?_
    rw [← equivariant]
    congr 1
    ext a
    exact DFunLike.congr_fun stable (e a i)
  choose x value using values
  refine ⟨e.symm x,fun φ => ?_⟩
  obtain ⟨i,χ,equal⟩ := oneFactorOf e φ
  obtain ⟨g,conjugated⟩ := conjugate (ψ i) χ
  have moved : φ = move g (base i) := by
    ext a
    rw [equal,← conjugated]
    rfl
  rw [moved,equivariant,← value i,moveApply]
  change g (ψ i (x i)) = g (ψ i (e (e.symm x) i))
  rw [e.apply_symm_apply]

lemma fieldTest [IsSepClosed E] [IsGalois k E] [Algebra.Etale k A] :
    IsField A ↔ Nonempty (A →ₐ[k] E) ∧ ∀ φ ψ : A →ₐ[k] E, ∃ g : Automorphisms k E, move g φ = ψ := by
  classical
  obtain ⟨I,_,F,_,_,e,finite⟩ := splitting (k := k) A
  have separable : ∀ i, Algebra.IsSeparable k (F i) := fun i => (finite i).2
  let ψ (i) : F i →ₐ[k] E := IsSepClosed.lift
  let base (i) : A →ₐ[k] E := ((ψ i).comp (Pi.evalAlgHom k F i)).comp e.toAlgHom
  constructor
  · intro field
    refine ⟨?_,fun φ χ => ?_⟩
    · by_contra none
      have empty : IsEmpty I := ⟨fun i => none ⟨base i⟩⟩
      obtain ⟨a,b,different⟩ := field.exists_pair_ne
      exact different (e.injective (funext fun i => empty.elim i))
    · letI := field.toField
      exact conjugate φ χ
  · rintro ⟨⟨φ⟩,transitive⟩
    obtain ⟨i,_,_⟩ := oneFactorOf e φ
    have single (j) : j = i := by
      by_contra different
      obtain ⟨g,moved⟩ := transitive (base i) (base j)
      have value := DFunLike.congr_fun moved (e.symm (Pi.single i 1))
      change g (ψ i (e (e.symm (Pi.single i 1)) i)) = ψ j (e (e.symm (Pi.single i 1)) j) at value
      rw [e.apply_symm_apply,Pi.single_eq_same,Pi.single_eq_of_ne different,map_one,map_one,map_zero] at value
      exact one_ne_zero value
    let project : A →ₐ[k] F i := (Pi.evalAlgHom k F i).comp e.toAlgHom
    have bijective : Function.Bijective project := by
      constructor
      · intro a b same
        apply e.injective
        funext j
        obtain rfl := single j
        exact same
      · intro x
        refine ⟨e.symm (Pi.single i x),?_⟩
        change e (e.symm (Pi.single i x)) i = x
        rw [e.apply_symm_apply,Pi.single_eq_same]
    exact (AlgEquiv.ofBijective project bijective).toMulEquiv.isField (Field.toIsField (F i))
end Algebras

variable (k E)

abbrev Algebras := ObjectProperty.FullSubcategory fun A : CommAlgCat.{u} k => Algebra.Etale k A

-- Finite sets with a continuous action: each point has an open group fixing it.
structure Actions where
  points : Type u
  action : MulAction (Automorphisms k E) points
  finite : Finite points
  continuous : ∀ x : points, IsOpen {g : Automorphisms k E | g • x = x}

attribute [instance] Actions.action Actions.finite

@[ext] structure Equivariant (M N : Actions k E) where
  map : M.points → N.points
  commutes : ∀ (g : Automorphisms k E) x, map (g • x) = g • map x

instance : Category (Actions k E) where
  Hom := Equivariant k E
  id M := ⟨id,fun _ _ => rfl⟩
  comp f g := ⟨g.map ∘ f.map,fun a x => (congrArg g.map (f.commutes a x)).trans (g.commutes a _)⟩

variable {k E}

lemma openFixing {M : Type*} [MulAction (Automorphisms k E) M] (x : M) (U : Subgroup (Automorphisms k E))
    (opens : IsOpen (U : Set (Automorphisms k E))) (fixes : ∀ g ∈ U, g • x = x) :
    IsOpen {g : Automorphisms k E | g • x = x} := by
  change IsOpen (MulAction.stabilizer (Automorphisms k E) x : Set (Automorphisms k E))
  exact Subgroup.isOpen_mono (show U ≤ MulAction.stabilizer _ x from fixes) opens

def embeddings (A : Type u) [CommRing A] [Algebra k A] [Algebra.Etale k A] : Actions k E where
  points := A →ₐ[k] E
  action := {
    smul := move
    one_smul _ := AlgHom.ext fun _ => rfl
    mul_smul _ _ _ := AlgHom.ext fun _ => rfl }
  finite := finiteHoms
  continuous φ := by
    obtain ⟨U,opens,fixes⟩ := openStabilizer φ
    letI : MulAction (Automorphisms k E) (A →ₐ[k] E) := {
      smul := move
      one_smul _ := AlgHom.ext fun _ => rfl
      mul_smul _ _ _ := AlgHom.ext fun _ => rfl }
    exact openFixing φ U opens fixes

variable (k E)
def embeddingFunctor : (Algebras k)ᵒᵖ ⥤ Actions k E where
  obj A := letI := A.unop.property; embeddings A.unop.obj
  map f := ⟨fun φ => φ.comp f.unop.hom.hom,fun _ _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl
variable {k E}

-- Each finite continuous action is the set of embeddings of a product of fixed fields.
lemma realizeAction [IsSepClosed E] [IsGalois k E] (M : Actions k E) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.Etale k A)
      (u : M.points → (A →ₐ[k] E)), Function.Bijective u ∧ ∀ g x, u (g • x) = move g (u x) := by
  classical
  let I := MulAction.orbitRel.Quotient (Automorphisms k E) M.points
  let r (i : I) : M.points := i.out
  let H (i : I) := MulAction.stabilizer (Automorphisms k E) (r i)
  let L (i : I) := IntermediateField.fixedField (H i)
  have opens (i) : IsOpen (H i : Set (Automorphisms k E)) := M.continuous (r i)
  have recover (i) : (L i).fixingSubgroup = H i :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H i,(H i).isClosed_of_isOpen (opens i)⟩
  have finite (i) : FiniteDimensional k (L i) :=
    (InfiniteGalois.isOpen_iff_finite (L i)).mp (by rw [recover]; exact opens i)
  letI : Finite I := inferInstanceAs (Finite (Quotient _))
  have etale : Algebra.Etale k (∀ i, L i) := (Algebra.Etale.iff_exists_algEquiv_prod k _).mpr
    ⟨I,inferInstance,fun i => L i,fun _ => inferInstance,fun _ => inferInstance,AlgEquiv.refl,
      fun i => ⟨finite i,inferInstance⟩⟩
  have reach (x : M.points) : ∃ (i : I) (g : Automorphisms k E), g • r i = x := by
    refine ⟨Quotient.mk (MulAction.orbitRel (Automorphisms k E) M.points) x,?_⟩
    exact MulAction.orbitRel_apply.mp ((MulAction.orbitRel (Automorphisms k E) M.points).symm
      (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel (Automorphisms k E) M.points) x))))
  let hom (i : I) (g : Automorphisms k E) : (∀ i, L i) →ₐ[k] E := move g ((L i).val.comp (Pi.evalAlgHom k (fun i => L i) i))
  have homSame (i) (g h : Automorphisms k E) : hom i g = hom i h ↔ g • r i = h • r i := by
    have inside : h⁻¹*g ∈ H i ↔ g • r i = h • r i := by
      change (h⁻¹*g) • r i = r i ↔ _
      rw [mul_smul,inv_smul_eq_iff]
    rw [← inside,← recover,IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro same y member
      have value := DFunLike.congr_fun same (Pi.single i ⟨y,member⟩)
      change g ((Pi.single i ⟨y,member⟩ : ∀ i, L i) i).val = h ((Pi.single i ⟨y,member⟩ : ∀ i, L i) i).val at value
      rw [Pi.single_eq_same] at value
      exact h.symm_apply_eq.mpr value
    · intro fixes
      ext f
      exact h.symm_apply_eq.mp (fixes (f i).val (f i).property)
  choose i g represented using reach
  have orbit (j) (h : Automorphisms k E) : i (h • r j) = j := by
    have related : (Quotient.mk (MulAction.orbitRel _ _) (h • r j) : I) = j := by
      refine (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨h,rfl⟩)).trans (Quotient.out_eq j)
    have same : (Quotient.mk (MulAction.orbitRel _ _) (h • r j) : I) = i (h • r j) := by
      rw [← Quotient.out_eq (i (h • r j))]
      exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g (h • r j),represented (h • r j)⟩)
    exact same.symm.trans related
  let u (x : M.points) := hom (i x) (g x)
  have value (j) (h : Automorphisms k E) : u (h • r j) = hom j h := by
    have transport (j') (equal : j' = j) (h') (same : h' • r j' = h • r j) : hom j' h' = hom j h := by
      subst equal
      exact (homSame _ _ _).mpr same
    exact transport _ (orbit j h) _ (represented (h • r j))
  refine ⟨∀ i, L i,inferInstance,inferInstance,etale,u,⟨?_,?_⟩,?_⟩
  · intro x y same
    rw [← represented x,← represented y] at same
    rw [value,value] at same
    have index : i x = i y := by
      by_contra different
      have test := DFunLike.congr_fun same (Pi.single (i x) 1)
      change g x ((Pi.single (i x) 1 : ∀ i, L i) (i x)).val = g y ((Pi.single (i x) 1 : ∀ i, L i) (i y)).val at test
      rw [Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm different)] at test
      change g x 1 = g y 0 at test
      rw [map_one,map_zero] at test
      exact one_ne_zero test
    rw [← represented x,← represented y]
    generalize i x = a at *
    subst index
    exact (homSame _ _ _).mp same
  · intro φ
    obtain ⟨j,ψ,equal⟩ := oneFactor φ
    obtain ⟨h,moved⟩ := conjugate (L j).val ψ
    refine ⟨h • r j,(value j h).trans ?_⟩
    rw [equal,← moved]
    rfl
  · intro h x
    conv_lhs => rw [← represented x,← mul_smul,value]
    rfl

instance embeddingFaithful [IsSepClosed E] : (embeddingFunctor k E).Faithful where
  map_injective {A B f g} same := by
    letI := A.unop.property
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    ext a
    refine evaluationUnique (k := k) (E := E) (A := A.unop.obj) _ _ fun φ => ?_
    exact DFunLike.congr_fun (show φ.comp f.unop.hom.hom = φ.comp g.unop.hom.hom from
      congrFun (congrArg Equivariant.map same) φ) a

instance embeddingFull [IsSepClosed E] [IsGalois k E] : (embeddingFunctor k E).Full where
  map_surjective {A B} T := by
    letI := A.unop.property
    let T' : (A.unop.obj →ₐ[k] E) → (B.unop.obj →ₐ[k] E) := T.map
    have exists_value (b : B.unop.obj) : ∃ a : A.unop.obj, ∀ φ : A.unop.obj →ₐ[k] E,
        T' φ b = φ a :=
      evaluationExists (fun φ => T' φ b) fun g φ =>
        congrArg (fun χ : B.unop.obj →ₐ[k] E => χ b) (T.commutes g φ)
    choose f value using exists_value
    let F : B.unop.obj →ₐ[k] A.unop.obj := {
      toFun := f
      map_one' := evaluationUnique (k := k) (E := E) _ _ fun φ => by rw [← value,map_one,map_one]
      map_zero' := evaluationUnique (k := k) (E := E) _ _ fun φ => by rw [← value,map_zero,map_zero]
      map_add' a b := evaluationUnique (k := k) (E := E) _ _ fun φ => by rw [← value,map_add,map_add,value,value]
      map_mul' a b := evaluationUnique (k := k) (E := E) _ _ fun φ => by rw [← value,map_mul,map_mul,value,value]
      commutes' c := evaluationUnique (k := k) (E := E) _ _ fun φ => by rw [← value,AlgHom.commutes,AlgHom.commutes] }
    refine ⟨Quiver.Hom.op (ObjectProperty.homMk (CommAlgCat.ofHom F)),?_⟩
    apply Equivariant.ext
    funext φ
    exact AlgHom.ext fun b => (value b φ).symm

instance embeddingSurjective [IsSepClosed E] [IsGalois k E] : (embeddingFunctor k E).EssSurj where
  mem_essImage M := by
    obtain ⟨A,_,_,etale,u,bijective,equivariant⟩ := realizeAction M
    let e := Equiv.ofBijective u bijective
    let X : Algebras k := ⟨CommAlgCat.of k A,etale⟩
    let N : Actions k E := (embeddingFunctor k E).obj (Opposite.op X)
    let forward : M ⟶ N := ⟨u,equivariant⟩
    let backward : N ⟶ M := ⟨e.symm,fun g φ => by
      apply e.injective
      rw [e.apply_symm_apply]
      refine Eq.trans ?_ (equivariant g _).symm
      exact congrArg (move g) (e.apply_symm_apply φ).symm⟩
    exact ⟨Opposite.op X,⟨{
      hom := backward
      inv := forward
      hom_inv_id := Equivariant.ext (funext e.apply_symm_apply)
      inv_hom_id := Equivariant.ext (funext e.symm_apply_apply) }⟩⟩

end EtaleAlgebras

open EtaleAlgebras in
-- The book leaves its "suitable conditions" open. We take finite étale algebras
-- over `k`, which are the finite products of finite separable extensions, and
-- finite sets with a continuous action. The field `E` is a separable closure;
-- over a perfect field this is an algebraic closure. Equivariant functions give
-- the inverse construction, and fields correspond to the transitive actions.
theorem p188_l18 (k E : Type u) [Field k] [Field E] [Algebra k E] [IsSepClosed E] [IsGalois k E] :
    (embeddingFunctor k E).IsEquivalence ∧
    (∀ (A : Algebras k) (h : ((embeddingFunctor k E).obj (Opposite.op A)).points → E),
      (∀ (g : E ≃ₐ[k] E) φ, h (g • φ) = g (h φ)) → ∃! a : A.obj, ∀ φ : A.obj →ₐ[k] E, h φ = φ a) ∧
    (∀ A : Algebras k, IsField A.obj ↔ Nonempty ((embeddingFunctor k E).obj (Opposite.op A)).points ∧
      MulAction.IsPretransitive (E ≃ₐ[k] E) ((embeddingFunctor k E).obj (Opposite.op A)).points) := by
  refine ⟨{},fun A h equivariant => ?_,fun A => ?_⟩
  · letI := A.property
    obtain ⟨a,value⟩ := evaluationExists (A := A.obj) h equivariant
    exact ⟨a,value,fun b other => evaluationUnique (k := k) (E := E) _ _ fun φ => (other φ).symm.trans (value φ)⟩
  · letI := A.property
    refine (fieldTest (k := k) (E := E) (A := A.obj)).trans (and_congr Iff.rfl ?_)
    exact ⟨fun transitive => ⟨transitive⟩,fun transitive => transitive.exists_smul_eq⟩
abbrev AlgebraicGaloisCorrespondence := @p188_l18

end Laures.ABasicCourseInTopology.Chapter08

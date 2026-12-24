import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Varieties
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Function
open scoped Topology

namespace StructureSheaf

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Set E}

/-- Sections are functions on the relative open set that locally
agree with restrictions of ambient holomorphic functions. -/
def sections (U : Set X) : Subring (U → ℂ) where
  carrier := {s | ∀ x : U, ∃ f : E → ℂ, (∀ᶠ z in 𝓝 x.val.val, DifferentiableAt ℂ f z) ∧
    ∀ᶠ y in 𝓝 x.val, ∀ h : y ∈ U, f y.val = s ⟨y,h⟩}
  zero_mem' := fun _ => ⟨fun _ => 0,Eventually.of_forall fun _ => differentiableAt_const _,
    Eventually.of_forall fun _ _ => rfl⟩
  one_mem' := fun _ => ⟨fun _ => 1,Eventually.of_forall fun _ => differentiableAt_const _,
    Eventually.of_forall fun _ _ => rfl⟩
  neg_mem' := by
    intro s ds x
    obtain ⟨f,d,e⟩ := ds x
    exact ⟨-f,d.mono fun _ h => h.neg,e.mono fun _ h m => congrArg Neg.neg (h m)⟩
  add_mem' := by
    intro s t ds dt x
    obtain ⟨f,d,e⟩ := ds x
    obtain ⟨g,c,a⟩ := dt x
    exact ⟨f+g,(d.and c).mono fun _ h => h.1.add h.2,
      (e.and a).mono fun _ h m => congrArg₂ (· + ·) (h.1 m) (h.2 m)⟩
  mul_mem' := by
    intro s t ds dt x
    obtain ⟨f,d,e⟩ := ds x
    obtain ⟨g,c,a⟩ := dt x
    exact ⟨f*g,(d.and c).mono fun _ h => h.1.mul h.2,
      (e.and a).mono fun _ h m => congrArg₂ (· * ·) (h.1 m) (h.2 m)⟩

variable {U V W : Set X}

def restrict (sub : V ⊆ U) : sections U →+* sections V where
  toFun s := ⟨fun x => s.val ⟨x.val,sub x.property⟩,by
    intro x
    obtain ⟨f,d,e⟩ := s.property ⟨x.val,sub x.property⟩
    exact ⟨f,d,e.mono fun _ h m => h (sub m)⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma identity (U : Set X) : restrict (Subset.rfl : U ⊆ U) = RingHom.id _ := rfl

lemma composition (a : V ⊆ U) (b : W ⊆ V) :
    (restrict b).comp (restrict a) = restrict (b.trans a) := rfl

/-- Compatible sections glue uniquely on arbitrary open covers. -/
lemma glue {ι : Type*} (V : ι → Set X) (op : ∀ i, IsOpen (V i)) (cov : ⋃ i, V i = U)
    (s : ∀ i, sections (V i)) (agree : ∀ i j x (hi : x ∈ V i) (hj : x ∈ V j),
      (s i).val ⟨x,hi⟩ = (s j).val ⟨x,hj⟩) :
    ∃! t : sections U, ∀ i, restrict ((iUnion_subset_iff.mp cov.le) i) t = s i := by
  have cover (x : U) : ∃ i, x.val ∈ V i := mem_iUnion.mp (cov.ge x.property)
  choose i hi using cover
  let f (x : U) := (s (i x)).val ⟨x.val,hi x⟩
  have mem : f ∈ sections U := by
    intro x
    obtain ⟨g,d,e⟩ := (s (i x)).property ⟨x.val,hi x⟩
    refine ⟨g,d,?_⟩
    filter_upwards [e,(op (i x)).mem_nhds (hi x)] with y eq hy
    intro m
    exact (eq hy).trans (agree _ _ _ hy (hi ⟨y,m⟩))
  refine ⟨⟨f,mem⟩,fun j => Subtype.ext (funext fun y =>
    agree _ j y.val (hi ⟨y.val,(iUnion_subset_iff.mp cov.le) j y.property⟩) y.property),?_⟩
  intro t ht
  exact Subtype.ext (funext fun x => congrFun (congrArg Subtype.val (ht (i x))) ⟨x.val,hi x⟩)


/-- The stalk consists of germs on the subspace represented by
a section on some relative neighborhood. -/
def stalk (p : X) : Subring (Germ (𝓝 p) ℂ) :=
  exercise_6_1_1 p (fun U f => (fun y : U => f y.val) ∈ sections U)
    (fun _ _ h t => (restrict h ⟨_,t⟩).property)
    (fun _ a _ => ⟨fun _ => a,Eventually.of_forall fun _ => differentiableAt_const _,
      Eventually.of_forall fun _ _ => rfl⟩)
    (fun _ f g => (sections _).add_mem f g)
    (fun _ f g => (sections _).mul_mem f g)

def toStalk (p : X) : O p.val →+* stalk p where
  toFun a := ⟨Germ.map' (lc := 𝓝 p) (fun f => f ∘ Subtype.val)
      (fun _ _ e => (continuous_subtype_val.tendsto p).eventually e) a.val,by
    obtain ⟨f,d,rfl⟩ := represent a
    obtain ⟨V,h,o,m⟩ := mem_nhds_iff.mp d
    refine ⟨Subtype.val ⁻¹' V,f ∘ Subtype.val,o.preimage continuous_subtype_val,m,?_,rfl⟩
    intro x
    exact ⟨f,(eventually_mem_set.mpr (o.mem_nhds (show x.val.val ∈ V from x.property))).mono
      fun _ v => h v,Eventually.of_forall fun _ _ => rfl⟩⟩
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' a b := by
    obtain ⟨_,_,rfl⟩ := represent a
    obtain ⟨_,_,rfl⟩ := represent b
    exact Subtype.ext rfl
  map_mul' a b := by
    obtain ⟨_,_,rfl⟩ := represent a
    obtain ⟨_,_,rfl⟩ := represent b
    exact Subtype.ext rfl

lemma onto (p : X) : Surjective (toStalk p) := by
  rintro ⟨_,U,s,o,m,h,rfl⟩
  obtain ⟨f,d,e⟩ := h ⟨p,m⟩
  refine ⟨germ _ f d,Subtype.ext ?_⟩
  exact (show f ∘ Subtype.val =ᶠ[𝓝 p] s from
    (e.and (eventually_mem_set.mpr (o.mem_nhds m))).mono fun _ v => v.1 v.2).germ_eq

lemma kernel (p : X) : VanishingIdeal p.val X = RingHom.ker (toStalk p) := by
  ext a
  obtain ⟨f,d,rfl⟩ := represent a
  rw [mem_van,RingHom.mem_ker,Subtype.ext_iff]
  change _ ↔ (Germ.ofFun (f ∘ Subtype.val) : Germ (𝓝 p) ℂ) = Germ.ofFun (0 : X → ℂ)
  rw [Germ.coe_eq]
  change _ ↔ ∀ᶠ y in Filter.map (Subtype.val : X → E) (𝓝 p), f y = 0
  rw [map_nhds_subtype_val,eventually_nhdsWithin_iff]

end StructureSheaf

/-- The local ring of the subvariety is the stalk of its sheaf
of locally ambient-holomorphic functions. -/
def p184_l62 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Set E} (p : X) :
    (O p.val ⧸ VanishingIdeal p.val X) ≃+* StructureSheaf.stalk p :=
  (Ideal.quotEquivOfEq (StructureSheaf.kernel p)).trans
    (RingHom.quotientKerEquivOfSurjective (StructureSheaf.onto p))
abbrev StructureSheafStalk := @p184_l62

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

import Laures.ABasicCourseInTopology.Chapter10.Restriction

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter10
open CategoryTheory TopologicalSpace Opposite
universe u
variable {X : TopCat.{u}} {Index : Type u} {patch : Index → Opens X}

namespace Descent

abbrev Value (family : SetSheaf X) (region : Opens X) := Sections family.presheaf region
abbrev restrict (family : SetSheaf X) {small large : Opens X} (inside : small ≤ large) :=
  RestrictSection family.presheaf inside

lemma twice (family : SetSheaf X) {small middle large : Opens X}
    (inner : small ≤ middle) (outer : middle ≤ large) (value : Value family large) :
    restrict family inner (restrict family outer value) =
      restrict family (inner.trans outer) value := by
  unfold restrict RestrictSection p214_l10
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma unchanged (family : SetSheaf X) {region : Opens X} (value : Value family region) :
    restrict family le_rfl value = value := by
  change family.presheaf.map (𝟙 _) value = value
  exact ConcreteCategory.congr_hom (family.presheaf.map_id _) value

/-- For a test open inside the patch, its preimage under the inclusion
is the same test open, now regarded as an open of the patch. -/
abbrev onBase (pieces : ∀ index, SetSheaf (TopCat.of (patch index))) (index : Index) :=
  (TopCat.Sheaf.pushforward (Type u) (patch index).inclusion').obj (pieces index)

structure Atlas (patch : Index → Opens X) where
  covers : iSup patch = ⊤
  pieces : ∀ index, SetSheaf (TopCat.of (patch index))
  change : ∀ i j {region : Opens X}, region ≤ patch i → region ≤ patch j →
    Value (onBase pieces i) region → Value (onBase pieces j) region
  natural : ∀ i j {small large : Opens X} (inside : small ≤ large)
    (inFirst : large ≤ patch i) (inSecond : large ≤ patch j) value,
    restrict (onBase pieces j) inside (change i j inFirst inSecond value) =
      change i j (inside.trans inFirst) (inside.trans inSecond)
        (restrict (onBase pieces i) inside value)
  identity : ∀ i {region : Opens X} (inside : region ≤ patch i) value,
    change i i inside inside value = value
  cocycle : ∀ i j k {region : Opens X}
    (inFirst : region ≤ patch i) (inSecond : region ≤ patch j)
    (inThird : region ≤ patch k) value,
    change j k inSecond inThird (change i j inFirst inSecond value) =
      change i k inFirst inThird value

variable (atlas : Atlas patch)

abbrev piece (index : Index) := onBase atlas.pieces index

structure Matching (region : Opens X) where
  read : ∀ i (test : Opens X), test ≤ region → test ≤ patch i → Value (piece atlas i) test
  natural : ∀ i {small large : Opens X} (inside : small ≤ large)
    (withinRegion : large ≤ region) (withinPatch : large ≤ patch i),
    restrict (piece atlas i) inside (read i large withinRegion withinPatch) =
      read i small (inside.trans withinRegion) (inside.trans withinPatch)
  agrees : ∀ i j (test : Opens X) (inside : test ≤ region)
    (inFirst : test ≤ patch i) (inSecond : test ≤ patch j),
    atlas.change i j inFirst inSecond (read i test inside inFirst) =
      read j test inside inSecond

lemma matching_ext {region : Opens X} {left right : Matching atlas region}
    (equal : ∀ i test inside inPatch,
      left.read i test inside inPatch = right.read i test inside inPatch) : left = right := by
  cases left; cases right
  congr
  exact funext fun i => funext fun test => funext fun inside => funext fun inPatch =>
    equal i test inside inPatch

def assignments : SetPresheaf X where
  obj region := Matching atlas region.unop
  map inclusion := ↾fun family =>
    { read := fun i test inside => family.read i test (inside.trans inclusion.unop.le)
      natural := fun i {_ _} inside withinRegion =>
        family.natural i inside (withinRegion.trans inclusion.unop.le)
      agrees := fun i j test inside => family.agrees i j test (inside.trans inclusion.unop.le) }
  map_id _ := rfl
  map_comp _ _ := rfl

section Gluing
variable {J : Type u} (cover : J → Opens X) (locals : ∀ j, Matching atlas (cover j))
  (compatible : (assignments atlas).IsCompatible cover locals)

lemma determined (family : SetSheaf X) {region : Opens X} (covered : region ≤ iSup cover)
    {left right : Value family region}
    (equal : ∀ j (test : Opens X) (inside : test ≤ region), test ≤ cover j →
      restrict family inside left = restrict family inside right) : left = right := by
  apply TopCat.Presheaf.section_ext family region left right
  intro point member
  obtain ⟨j, inPatch⟩ := Opens.mem_iSup.mp (covered member)
  exact family.presheaf.germ_ext (region ⊓ cover j) ⟨member, inPatch⟩
    (Opens.infLELeft _ _) (Opens.infLELeft _ _) (equal j _ inf_le_left inf_le_right)

include compatible in
lemma glueTest (i : Index) (test : Opens X) (covered : test ≤ iSup cover)
    (inPatch : test ≤ patch i) :
    ∃ value : Value (piece atlas i) test,
      ∀ j (small : Opens X) (inside : small ≤ test) (inCover : small ≤ cover j),
        restrict (piece atlas i) inside value =
          (locals j).read i small inCover (inside.trans inPatch) := by
  let zones := fun j => test ⊓ cover j
  let values := fun j => (locals j).read i (zones j) inf_le_right (inf_le_left.trans inPatch)
  have spanning : test ≤ iSup zones := by
    intro point member
    obtain ⟨j, inCover⟩ := Opens.mem_iSup.mp (covered member)
    exact Opens.mem_iSup.mpr ⟨j, member, inCover⟩
  have matching : (piece atlas i).presheaf.IsCompatible zones values := by
    intro j k
    change restrict (piece atlas i) inf_le_left (values j) =
      restrict (piece atlas i) inf_le_right (values k)
    unfold values
    rw [(locals j).natural, (locals k).natural]
    exact congrArg (fun family : Matching atlas (cover j ⊓ cover k) =>
      family.read i (zones j ⊓ zones k)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
        (inf_le_left.trans (inf_le_left.trans inPatch))) (compatible j k)
  obtain ⟨value, restricts, _⟩ := (piece atlas i).existsUnique_gluing' zones test
    (fun _ => homOfLE inf_le_left) spanning values matching
  refine ⟨value, fun j small inside inCover => ?_⟩
  have smaller : small ≤ zones j := le_inf inside inCover
  have localEq : restrict (piece atlas i) (show zones j ≤ test from inf_le_left) value =
      values j := restricts j
  rw [← twice _ smaller (show zones j ≤ test from inf_le_left), localEq]
  exact (locals j).natural i smaller _ _

include compatible in
lemma assemble : ∃! value : Matching atlas (iSup cover),
    (assignments atlas).IsGluing cover locals value := by
  choose read restricts using glueTest atlas cover locals compatible
  have natural : ∀ i {small large : Opens X} (inside : small ≤ large)
      (covered : large ≤ iSup cover) (inPatch : large ≤ patch i),
      restrict (piece atlas i) inside (read i large covered inPatch) =
        read i small (inside.trans covered) (inside.trans inPatch) := by
    intro i small large inside covered inPatch
    apply determined cover _ (inside.trans covered)
    intro j test subregion inCover
    rw [twice, restricts i large _ _ j _ _ inCover, restricts i small _ _ j _ _ inCover]
  have agrees : ∀ i k (test : Opens X) (covered : test ≤ iSup cover)
      (inFirst : test ≤ patch i) (inSecond : test ≤ patch k),
      atlas.change i k inFirst inSecond (read i test covered inFirst) =
        read k test covered inSecond := by
    intro i k test covered inFirst inSecond
    apply determined cover _ covered
    intro j small inside inCover
    rw [atlas.natural, restricts i test _ _ j _ _ inCover, restricts k test _ _ j _ _ inCover]
    exact (locals j).agrees _ _ _ _ _ _
  refine ⟨⟨read, natural, agrees⟩, ?_, ?_⟩
  · intro j
    apply matching_ext
    intro i test inside inPatch
    exact (unchanged _ _).symm.trans (restricts i test _ inPatch j test le_rfl inside)
  · intro other alsoGlues
    apply matching_ext
    intro i test covered inPatch
    apply determined cover _ covered
    intro j small inside inCover
    change restrict _ inside (other.read i test covered inPatch) =
      restrict _ inside (read i test covered inPatch)
    rw [other.natural, restricts i test _ _ j _ _ inCover]
    exact congrArg (fun family : Matching atlas (cover j) =>
      family.read i small inCover (inside.trans inPatch)) (alsoGlues j)

end Gluing

def glued : SetSheaf X :=
  ⟨assignments atlas, (SheafExactlyUniqueGluing (assignments atlas)).mpr fun {_} cover locals =>
    assemble atlas cover locals⟩

def chart (i : Index) {region : Opens X} (inside : region ≤ patch i) :
    Matching atlas region ≃ Value (piece atlas i) region where
  toFun family := family.read i region le_rfl inside
  invFun value :=
    { read := fun j _ smaller inPatch =>
        atlas.change i j (smaller.trans inside) inPatch (restrict _ smaller value)
      natural := by intros; rw [atlas.natural, twice]
      agrees := by intros; rw [atlas.cocycle] }
  left_inv family := by
    apply matching_ext
    intro j test smaller inPatch
    dsimp
    rw [family.natural]
    exact family.agrees _ _ _ _ _ _
  right_inv value := by dsimp; rw [atlas.identity, unchanged]

structure Realization (family : SetSheaf X) where
  identify : ∀ i {region : Opens X}, region ≤ patch i →
    Value family region ≃ Value (piece atlas i) region
  natural : ∀ i {small large : Opens X} (inside : small ≤ large)
    (inPatch : large ≤ patch i) value,
    restrict (piece atlas i) inside (identify i inPatch value) =
      identify i (inside.trans inPatch) (restrict family inside value)
  agrees : ∀ i j {region : Opens X} (inFirst : region ≤ patch i)
    (inSecond : region ≤ patch j) value,
    atlas.change i j inFirst inSecond (identify i inFirst value) = identify j inSecond value

def canonical : Realization atlas (glued atlas) where
  identify i {_} inside := chart atlas i inside
  natural i {_ _} inside inPatch value := value.natural i inside le_rfl inPatch
  agrees i j {_} inFirst inSecond value := value.agrees i j _ le_rfl inFirst inSecond

variable {family : SetSheaf X} (model : Realization atlas family)

def compare : family ⟶ glued atlas :=
  ObjectProperty.homMk
    { app := fun _ => ↾fun value =>
        { read := fun i _ inside inPatch => model.identify i inPatch (restrict family inside value)
          natural := by intros; rw [model.natural, twice]
          agrees := by intros; rw [model.agrees] }
      naturality := by
        intro _ _ inclusion
        refine ConcreteCategory.hom_ext _ _ fun value => ?_
        apply matching_ext
        intro i test inside inPatch
        exact congrArg (model.identify i inPatch)
          (twice family inside inclusion.unop.le value) }

include atlas in
lemma basis : Opens.IsBasis (Set.range (fun pair : Index × Opens X => pair.2 ⊓ patch pair.1)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro region point member
  obtain ⟨index, inside⟩ := Opens.mem_iSup.mp
    (show point ∈ iSup patch by rw [atlas.covers]; trivial)
  exact ⟨_, ⟨(index, region), rfl⟩, ⟨member, inside⟩, inf_le_left⟩

lemma compareIso : IsIso (compare atlas model) := by
  apply TopCat.Sheaf.isIso_iff_isIso_basis (basis atlas)
  rintro ⟨index, region⟩
  apply (isIso_iff_bijective _).mpr
  let localChart := chart atlas index (show region ⊓ patch index ≤ patch index from inf_le_right)
  have factor : (fun value => localChart ((compare atlas model).1.app
      (op (region ⊓ patch index)) value)) = ⇑(model.identify index inf_le_right) := by
    funext value
    exact congrArg (model.identify index _) (unchanged family value)
  exact (Function.Bijective.of_comp_iff' localChart.bijective _).mp
    (by rw [Function.comp_def, factor]; exact (model.identify index _).bijective)

include atlas in
lemma comparison_unique (arrow : family ⟶ glued atlas)
    (compatible : ∀ i (region : Opens X) (inside : region ≤ patch i) value,
      chart atlas i inside (arrow.1.app (op region) value) = model.identify i inside value) :
    arrow = compare atlas model := by
  apply (TopCat.Sheaf.forget _ _).map_injective
  apply TopCat.Presheaf.ext
  intro region
  refine ConcreteCategory.hom_ext _ _ fun value => ?_
  apply matching_ext
  intro i test inside inPatch
  exact (congrArg (chart atlas i inPatch)
    (MorphismCommutesWithRestriction arrow.1 inside value).symm).trans
      (compatible i test inPatch _)

end Descent

open Descent in
def exercise_10_1_165 (atlas : Atlas patch) :
    Σ gluedFamily : SetSheaf X, { charts : Realization atlas gluedFamily //
      ∀ (family : SetSheaf X) (model : Realization atlas family),
        ∃! comparison : family ≅ gluedFamily, ∀ i (region : Opens X)
          (inside : region ≤ patch i) value,
          charts.identify i inside (comparison.hom.1.app (op region) value) =
            model.identify i inside value } := by
  refine ⟨glued atlas, canonical atlas, fun family model => ?_⟩
  letI := compareIso atlas model
  refine ⟨asIso (Descent.compare atlas model), ?_, fun other compatible =>
    Iso.ext (comparison_unique atlas model other.hom compatible)⟩
  intro i region inside value
  exact congrArg (model.identify i inside) (unchanged family value)
abbrev GlueSheavesWithUniqueComparison := @exercise_10_1_165

end Laures.ABasicCourseInTopology.Chapter10

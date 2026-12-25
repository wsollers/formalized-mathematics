import Wilansky.TopologyForAnalysis.Chapter14.Arrows
import Wilansky.TopologyForAnalysis.Chapter08.CompactTests

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open CategoryTheory Set Topology
universe u v w
variable {A : Type u} [Category.{v} A] {ι : Type w} {X : ι → A} {Y Z : A}

abbrev p332_l51 := @Adjunction
abbrev LeftAdjointData := @p332_l51 -- 332:51-333:9 | A left adjoint is specified by natural hom-set equivalences. | CategoryTheory.Adjunction
def p333_l08 {B : Type*} [Category B] (F : A ⥤ B) (G : B → A) (unit : ∀ S, S ⟶ F.obj (G S))
    (universal : ∀ S T (f : S ⟶ F.obj T), ∃! g : G S ⟶ T, unit S ≫ F.map g = f) :
    B ⥤ A where
  obj := G
  map {S T} f := (universal S _ (f ≫ unit T)).choose
  map_id S := (universal S _ (𝟙 S ≫ unit S)).choose_spec.2 _ (by simp) |>.symm
  map_comp {S T U} f g := by
    apply ((universal S _ ((f ≫ g) ≫ unit U)).choose_spec.2 _ ?_).symm
    rw [F.map_comp,← Category.assoc,(universal S _ (f ≫ unit T)).choose_spec.1,
      Category.assoc,(universal T _ (g ≫ unit U)).choose_spec.1,Category.assoc]
abbrev UniversalArrowAction := @p333_l08 -- 333:6-9 | Identity and composition follow from uniqueness of the universal factor.

def problem_14_3_112_def (X : ι → A) (Y : A) (p : ∀ i, Y ⟶ X i) :=
  ∀ (Z : A) (a : ∀ i, Z ⟶ X i), ∃! b : Z ⟶ Y, ∀ i, b ≫ p i = a i
abbrev ProductBy := @problem_14_3_112_def -- 334:54-58 | Universal family of projections with unique mediators.
theorem problem_14_3_114 {p : ∀ i, Y ⟶ X i} (product : ProductBy X Y p)
    {f g : Z ⟶ Y} (equal : ∀ i, f ≫ p i = g ≫ p i) : f = g :=
  (product Z (fun i => g ≫ p i)).unique equal (fun _ => rfl)
abbrev ProductExtensionality := @problem_14_3_114 -- 335:16-20 | Projections jointly detect equality.
def problem_14_3_115 {p : ∀ i, Y ⟶ X i} {q : ∀ i, Z ⟶ X i}
    (left : ProductBy X Y p) (right : ProductBy X Z q) : Y ≅ Z where
  hom := (right Y p).choose
  inv := (left Z q).choose
  hom_inv_id := problem_14_3_114 left fun i => by
    rw [Category.assoc,(left Z q).choose_spec.1,(right Y p).choose_spec.1,Category.id_comp]
  inv_hom_id := problem_14_3_114 right fun i => by
    rw [Category.assoc,(right Y p).choose_spec.1,(left Z q).choose_spec.1,Category.id_comp]
abbrev ProductComparisonIso := @problem_14_3_115 -- 335:21-25 | The two universal mediators are mutual inverses.
theorem problem_14_3_116 {B : Type*} [Category B] {G : B ⥤ A} {F : A ⥤ B}
    (adj : G ⊣ F) {p : ∀ i, Y ⟶ X i} (product : ProductBy X Y p) :
    ProductBy (fun i => F.obj (X i)) (F.obj Y) (fun i => F.map (p i)) := by
  intro Z a
  obtain ⟨b,projects,unique⟩ := product (G.obj Z) (fun i => (adj.homEquiv Z _).symm (a i))
  refine ⟨adj.homEquiv Z Y b,fun i => ?_,fun c hits => ?_⟩
  · rw [← adj.homEquiv_naturality_right,projects,Equiv.apply_symm_apply]
  apply (adj.homEquiv Z Y).symm.injective
  rw [Equiv.symm_apply_apply]
  exact unique _ fun i => by rw [← adj.homEquiv_naturality_right_symm,hits]
abbrev RightAdjointsPreserveProducts := @problem_14_3_116 -- 335:27-32 | Transpose the cone and its unique mediator across the adjunction.
theorem problem_14_3_119 {p : ∀ i, Y ⟶ X i} (product : ProductBy X Y p)
    (arrows : ∀ i j, Nonempty (X i ⟶ X j)) (i : ι) : IsSplitEpi (p i) := by
  classical
  let a := Function.update (fun j => (arrows i j).some) i (𝟙 (X i))
  obtain ⟨s,hits,_⟩ := product (X i) a
  exact ⟨⟨⟨s,by simpa [a] using hits i⟩⟩⟩
abbrev ProductProjectionsSplit := @problem_14_3_119 -- 335:37-38 | Choose the identity in the specified coordinate.

theorem problem_14_3_113 {S T : Set ℝ} (_left : S.Nonempty) (_right : T.Nonempty)
    (apart : Disjoint S T) : ¬ ∃ U : Set ℝ, U.Nonempty ∧ U ⊆ S ∧ U ⊆ T := by
  rintro ⟨U,⟨x,hit⟩,first,second⟩
  exact disjoint_left.mp apart (first hit) (second hit)
abbrev NoProductOfDisjointInclusionObjects := @problem_14_3_113 -- 334:62-335:15 | Disjoint nonempty subsets have no nonempty lower bound, hence no cone.

section Concrete
variable {I : Type u}
theorem problem_14_3_112_sets (D : I → Type u) :
    ProductBy D (∀ i, D i) (fun i => TypeCat.ofHom fun x => x i) := by
  intro T a
  refine ⟨TypeCat.ofHom (fun t i => a i t),fun _ => rfl,fun b projects => ?_⟩
  ext t i
  exact CategoryTheory.congr_fun (projects i) t
abbrev SetProductUniversal := @problem_14_3_112_sets -- 334:58-61 | Coordinate assembly in sets.

abbrev asHaus (S : Type u) [TopologicalSpace S] [T2Space S] : HausdorffCategory :=
  ⟨TopCat.of S,inferInstanceAs (T2Space S)⟩
theorem problem_14_3_112_haus (D : I → Type u) [∀ i, TopologicalSpace (D i)] [∀ i, T2Space (D i)] :
    ProductBy (fun i => asHaus (D i)) (asHaus (∀ i, D i))
      (fun i => ObjectProperty.homMk (TopCat.ofHom ⟨fun x => x i,continuous_apply i⟩)) := by
  intro T a
  let mediator : C(T.obj,∀ i, D i) :=
    ⟨fun t i => (a i).hom t,continuous_pi fun i => (a i).hom.hom.continuous⟩
  refine ⟨ObjectProperty.homMk (TopCat.ofHom mediator),fun _ => rfl,fun b projects => ?_⟩
  apply ObjectProperty.hom_ext
  ext t i
  exact congrArg (fun f : T ⟶ asHaus (D i) => f.hom t) (projects i)
abbrev HausdorffProductUniversal := @problem_14_3_112_haus -- 334:58-61 | Assemble continuous coordinates into the ordinary Hausdorff product.
theorem problem_14_3_112_compact (D : I → Type u) [∀ i, TopologicalSpace (D i)]
    [∀ i, T2Space (D i)] [∀ i, CompactSpace (D i)] :
    ProductBy (fun i => CompHaus.of (D i)) (CompHaus.of (∀ i, D i))
      (fun i => CompHausLike.ofHom _ ⟨fun x => x i,continuous_apply i⟩) := by
  intro T a
  let mediator : C(T,∀ i, D i) :=
    ⟨fun t i => a i t,continuous_pi fun i => (a i).hom.hom.continuous⟩
  refine ⟨CompHausLike.ofHom _ mediator,fun _ => rfl,fun b projects => ?_⟩
  ext t i
  exact CategoryTheory.congr_fun (projects i) t
abbrev CompactHausdorffProductUniversal := @problem_14_3_112_compact -- 334:58-61 | Compactness of the product keeps the same mediator in the compact category.
end Concrete

open CompactCoherentification in
theorem problem_14_3_203 (D : ι → Type u) [∀ i, TopologicalSpace (D i)]
    [∀ i, CompactlyCoherentSpace (D i)] :
    let P := CompactCoherentification (∀ i, D i)
    let unwrap := (CompactCoherentification.mk (∀ i, D i)).symm
    CompactlyCoherentSpace P ∧ (∀ i, Continuous (fun p : P => unwrap p i)) ∧
      ∀ (T : Type*) [TopologicalSpace T] [CompactlyCoherentSpace T] (a : ∀ i, C(T,D i)),
        ∃! b : C(T,P), ∀ t i, unwrap (b t) i = a i t := by
  intro P unwrap
  refine ⟨inferInstance,fun i => (continuous_apply i).comp continuous_mk_symm,?_⟩
  intro T topology coherent a
  let assemble : T → ∀ i, D i := fun t i => a i t
  have cont : Continuous assemble := continuous_pi fun i => (a i).continuous
  refine ⟨⟨CompactCoherentification.mk _ ∘ assemble, (continuous_map_of_continuous cont).comp continuous_mk⟩,
    fun _ _ => rfl,fun b projects => ?_⟩
  ext t
  exact unwrap.injective (funext (projects t))
abbrev CoherentifiedProductUniversal := @problem_14_3_203 -- 335:54-58 | The compactly coherent modification supports precisely the required mediators from k-spaces. | CompactCoherentification.continuous_map_of_continuous

end Wilansky.TopologyForAnalysis.Chapter14

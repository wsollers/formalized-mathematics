import Laures.ABasicCourseInTopology.Chapter07.FreeLoops
import Laures.ABasicCourseInTopology.Chapter06.Degree

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 CategoryTheory Topology
open scoped unitInterval

abbrev exercise_7_1_112 : PathGroupoid Circle ⥤ Type := figure_6_6.monodromyFunctor
abbrev FiberTransport := exercise_7_1_112

theorem exercise_7_1_112_endpoint {x y : Circle} (p : Path x y) (a : Wrap ⁻¹' {x}) :
    (figure_6_6.monodromy ⟦p⟧ a).val =
      figure_6_6.liftPath p a (p.source.trans a.property.symm) 1 := rfl
abbrev LiftedEndpoint := @exercise_7_1_112_endpoint

def turns (z : Circle) (a : FundamentalGroup Circle z) : ℤ := ClassDegree (forgetPoint z a)

lemma displacement (z : Circle) (a : FundamentalGroup Circle z) (u : Wrap ⁻¹' {z}) :
    (turns z a : ℝ) = (figure_6_6.monodromy a u).val - u.val := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  let h := p.source.trans (show Wrap u.val = z from u.property).symm
  let q := figure_6_6.liftPath p u h
  have e : Lifts ((closeLoop p).comp around) q := by
    apply ContinuousMap.ext
    intro t
    exact (congrFun (figure_6_6.liftPath_lifts p u h) t).trans (close_turn p t).symm
  exact (p127_l24 _ q e).trans (congrArg (q 1 - ·) (figure_6_6.liftPath_zero p u h))

def turnsHom (z : Circle) : FundamentalGroup Circle z →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (turns z a)
  map_one' := by
    obtain ⟨t,ht⟩ := wrap_surj z
    apply congrArg Multiplicative.ofAdd (show turns z 1 = 0 from ?_)
    have e := displacement z 1 ⟨t,ht⟩
    rw [FundamentalGroup.one_def,figure_6_6.monodromy_refl] at e
    simpa using! e
  map_mul' a b := by
    obtain ⟨t,ht⟩ := wrap_surj z
    let u : Wrap ⁻¹' {z} := ⟨t,ht⟩
    apply congrArg Multiplicative.ofAdd (show turns z (a*b) = turns z a + turns z b from ?_)
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add,displacement z (a*b) u,displacement z b u,
      displacement z a (figure_6_6.monodromy b u),FundamentalGroup.mul_def,
      figure_6_6.monodromy_trans_apply]
    ring

def exercise_7_1_111 (z : Circle) : Multiplicative ℤ ≃* FundamentalGroup Circle z := by
  apply MulEquiv.symm
  apply MulEquiv.ofBijective (turnsHom z)
  constructor
  · intro a b h
    have he : forgetPoint z a = forgetPoint z b :=
      theorem_6_4_9.injective (Multiplicative.ofAdd.injective h)
    obtain ⟨c,hc⟩ := isConj_iff.mp ((exercise_7_1_115_conjugate z a b).mp he)
    let E := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z 1
    have comm : c * a = a * c := E.injective (by
      rw [map_mul,map_mul,exercise_7_1_113])
    rw [comm,mul_inv_cancel_right] at hc
    exact hc
  · intro n
    obtain ⟨q,hq⟩ := p128_l22 n.toAdd
    obtain ⟨p,hp⟩ := exercise_7_1_115_surjective PathConnectedSpace.joined z q
    exact ⟨p,congrArg Multiplicative.ofAdd ((congrArg ClassDegree hp).trans hq)⟩
abbrev CircleGeneratorIso := exercise_7_1_111

def turnAt (z : Circle) : Path z z :=
  ⟨⟨fun t => turn t * z,turn_identification.continuous.mul continuous_const⟩,
    by simp [p041_l30.1],by simp [p041_l30.2]⟩

theorem exercise_7_1_111_generator (z : Circle) :
    exercise_7_1_111 z (Multiplicative.ofAdd 1) = ⟦turnAt z⟧ := by
  apply (exercise_7_1_111 z).symm.injective
  rw [MulEquiv.symm_apply_apply]
  change Multiplicative.ofAdd 1 = Multiplicative.ofAdd (Degree (closeLoop (turnAt z)))
  rw [close_unique (turnAt z) (ContinuousMap.id Circle * ContinuousMap.const Circle z)
    (fun _ => rfl),theorem_6_4_8,degree_id,degree_const,add_zero]
abbrev PositiveTurnGenerator := exercise_7_1_111_generator

theorem exercise_7_1_111_natural (f : CircleMaps) (z : Circle) (n : ℤ) :
    FundamentalGroup.map f z (exercise_7_1_111 z (Multiplicative.ofAdd n)) =
      exercise_7_1_111 (f z) (Multiplicative.ofAdd (Degree f * n)) := by
  have act (a : FundamentalGroup Circle z) :
      turns (f z) (FundamentalGroup.map f z a) = Degree f * turns z a := by
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    change Degree (closeLoop (p.map f.continuous)) = Degree f * Degree (closeLoop p)
    rw [close_unique (p.map f.continuous) (f.comp (closeLoop p)) (fun t => congrArg f (close_turn p t)),
      exercise_6_4_108]
  apply (exercise_7_1_111 (f z)).symm.injective
  rw [MulEquiv.symm_apply_apply]
  have e : turns z (exercise_7_1_111 z (Multiplicative.ofAdd n)) = n :=
    congrArg Multiplicative.toAdd ((exercise_7_1_111 z).symm_apply_apply _)
  exact congrArg Multiplicative.ofAdd ((act _).trans (congrArg (Degree f * ·) e))
abbrev CircleMapActsByDegree := exercise_7_1_111_natural

theorem example_7_1_19_circle : PathConnectedSpace Circle ∧ ¬ SimplyConnectedSpace Circle := by
  refine ⟨inferInstance,fun h => ?_⟩
  have e := (exercise_7_1_111 1).injective
    (Subsingleton.elim (exercise_7_1_111 1 (Multiplicative.ofAdd 0))
      (exercise_7_1_111 1 (Multiplicative.ofAdd 1)))
  exact zero_ne_one (Multiplicative.ofAdd.injective e)
abbrev CircleNotSimplyConnected := example_7_1_19_circle

theorem exercise_7_1_114_embedding :
    ∃ f : C(Circle,ℂ), IsEmbedding f ∧ ¬ Function.Injective (FundamentalGroup.map f 1) := by
  refine ⟨⟨Subtype.val,continuous_subtype_val⟩,IsEmbedding.subtypeVal,fun h => ?_⟩
  haveI : Subsingleton (FundamentalGroup Circle 1) := h.subsingleton
  exact example_7_1_19_circle.2 (p142_l20.mpr ⟨PathConnectedSpace.joined,1,inferInstance⟩)
abbrev EmbeddingKillsGenerator := exercise_7_1_114_embedding

theorem exercise_7_1_114_quotient :
    IsQuotientMap around ∧ ¬ Function.Surjective (FundamentalGroup.map around 0) := by
  refine ⟨turn_identification,fun h => ?_⟩
  haveI : ContractibleSpace I := (convex_Icc _ _).contractibleSpace ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩
  haveI : Subsingleton (FundamentalGroup Circle (around 0)) := h.subsingleton
  exact example_7_1_19_circle.2 (p142_l20.mpr ⟨PathConnectedSpace.joined,around 0,inferInstance⟩)
abbrev IdentificationMissesGenerator := exercise_7_1_114_quotient

end Laures.ABasicCourseInTopology.Chapter07

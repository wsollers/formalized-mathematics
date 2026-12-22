import Laures.ABasicCourseInTopology.Chapter04.Mapping
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Complex.Circle

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Topology Set

abbrev definition_5_1_1 (G : Type*) [Group G] [TopologicalSpace G] := IsTopologicalGroup G
abbrev TopologicalGroupCondition := definition_5_1_1

variable (G : Type*) [Group G] [TopologicalSpace G]

theorem example_5_1_2_discrete [DiscreteTopology G] : IsTopologicalGroup G := by
  infer_instance
abbrev DiscreteGroup := example_5_1_2_discrete

theorem example_5_1_2_indiscrete [IndiscreteTopology G] : IsTopologicalGroup G := by
  infer_instance
abbrev IndiscreteGroup := example_5_1_2_indiscrete

theorem exercise_5_1_82 [T1Space G] :
    IsTopologicalGroup G ↔ Continuous (fun p : G × G => p.1 * p.2⁻¹) := by
  constructor
  · intro h
    exact continuous_fst.mul continuous_snd.inv
  · intro h
    have hi : Continuous (fun x : G => x⁻¹) := by
      simpa [Function.comp_def] using h.comp ((continuous_const (y := (1 : G))).prodMk
        (continuous_id : Continuous (id : G → G)))
    exact { continuous_inv := hi
            continuous_mul := by
              simpa [Function.comp_def] using h.comp
                (continuous_fst.prodMk (hi.comp continuous_snd) :
                  Continuous (fun p : G × G => (p.1, p.2⁻¹))) }
abbrev DivisionCriterion := exercise_5_1_82

variable {G} [IsTopologicalGroup G]

theorem exercise_5_1_83_subgroup (H : Subgroup G) : IsTopologicalGroup H := by infer_instance
abbrev SubgroupTopology := @exercise_5_1_83_subgroup

theorem exercise_5_1_83_closure (H : Subgroup G) :
    (H.topologicalClosure : Set G) = closure (H : Set G) ∧
      IsTopologicalGroup H.topologicalClosure := ⟨rfl, inferInstance⟩
abbrev ClosedUpSubgroup := @exercise_5_1_83_closure

variable {X : Type*} [TopologicalSpace X]

def definition_5_1_4_left (a : G → X → X) : Prop :=
  Continuous (Function.uncurry a) ∧ (∀ x, a 1 x = x) ∧
    ∀ g h x, a g (a h x) = a (g*h) x
abbrev LeftActionLaws := @definition_5_1_4_left

def definition_5_1_4_right (b : X → G → X) : Prop :=
  Continuous (Function.uncurry b) ∧ (∀ x, b x 1 = x) ∧
    ∀ x g h, b (b x g) h = b x (g*h)
abbrev RightActionLaws := @definition_5_1_4_right

def remark_5_1_5 (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] :
    {a : G → X → X // definition_5_1_4_left a} ≃
      {b : X → G → X // definition_5_1_4_right b} where
  toFun a := ⟨fun x g => a.val g⁻¹ x, a.property.1.comp
    (continuous_snd.inv.prodMk continuous_fst), by simp [a.property.2.1],
    fun x g h => by simp only [mul_inv_rev, a.property.2.2]⟩
  invFun b := ⟨fun g x => b.val x g⁻¹, b.property.1.comp
    (continuous_snd.prodMk continuous_fst.inv), by simp [b.property.2.1],
    fun g h x => by simp only [mul_inv_rev, b.property.2.2]⟩
  left_inv a := Subtype.ext (by funext g x; exact congrArg (fun t => a.val t x) (inv_inv g))
  right_inv b := Subtype.ext (by funext x g; exact congrArg (b.val x) (inv_inv g))
abbrev ReverseSide := remark_5_1_5

theorem example_5_1_6_regular : definition_5_1_4_left (· * · : G → G → G) :=
  ⟨continuous_mul, one_mul, fun g h x => (mul_assoc g h x).symm⟩
abbrev RegularAction := @example_5_1_6_regular

theorem example_5_1_6_conjugation :
    definition_5_1_4_left (fun g x : G => g*x*g⁻¹) :=
  ⟨(continuous_fst.mul continuous_snd).mul continuous_fst.inv, by simp,
    fun g h x => by simp [mul_assoc]⟩
abbrev ConjugationAction := @example_5_1_6_conjugation

def definition_5_1_7 (a : G → X → X) : Prop := ∀ g x, a g x = x
abbrev TrivialAction := @definition_5_1_7

theorem example_5_1_6_abelian {A : Type*} [CommGroup A] :
    definition_5_1_7 (fun g x : A => g*x*g⁻¹) :=
  fun g x => by
    change g * x * g⁻¹ = x
    rw [mul_comm g, mul_inv_cancel_right]
abbrev AbelianConjugation := @example_5_1_6_abelian

def forgetHomeo (e : X ≃ₜ X) : C(X,X) := ⟨e, e.continuous⟩

local instance autTopology : TopologicalSpace (X ≃ₜ X) :=
  TopologicalSpace.induced forgetHomeo inferInstance

theorem autContinuous {Y : Type*} [TopologicalSpace Y] {f : Y → X ≃ₜ X} :
    Continuous f ↔ Continuous (forgetHomeo ∘ f) := continuous_induced_rng

def p095_l12 [MulAction G X] [ContinuousSMul G X] (g : G) : X ≃ₜ X := Homeomorph.smul g
abbrev TranslationHomeomorphism := @p095_l12

def p095_l14 (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] : G →* X ≃ₜ X where
  toFun := p095_l12
  map_one' := Homeomorph.ext (fun x => one_smul G x)
  map_mul' g h := Homeomorph.ext (fun x => mul_smul g h x)
abbrev ActionHom := p095_l14

theorem p095_l15 [MulAction G X] [ContinuousSMul G X] : Continuous (p095_l14 G X) :=
  autContinuous.mpr (ContinuousMap.continuous_of_continuous_uncurry _ continuous_smul)
abbrev ContinuousActionHom := @p095_l15

theorem p095_l16 [LocallyCompactSpace X] (ρ : G →* X ≃ₜ X) (hρ : Continuous ρ) :
    definition_5_1_4_left (fun g x => ρ g x) :=
  ⟨Chapter04.corollary_4_4_9.comp ((autContinuous.mp hρ).prodMap continuous_id),
    by simp, by simp⟩
abbrev EvaluateActionHom := @p095_l16

theorem p095_l31 (f : X ≃ₜ X) (K U : Set X) :
    MapsTo f.symm K U ↔ MapsTo f Uᶜ Kᶜ := by
  classical
  constructor
  · intro h x hx hk
    exact hx (by simpa using h hk)
  · intro h x hx
    by_contra hu
    exact h hu (by simpa)
abbrev InversionWindow := @p095_l31

theorem theorem_5_1_8 (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    IsTopologicalGroup (X ≃ₜ X) ∧
      definition_5_1_4_left (fun (e : X ≃ₜ X) x => e x) := by
  have hc : Continuous (forgetHomeo (X := X)) := continuous_induced_dom
  have htop : IsTopologicalGroup (X ≃ₜ X) := by
    refine { continuous_mul := ?_, continuous_inv := ?_ }
    · exact autContinuous.mpr (Chapter04.corollary_4_4_10.comp (hc.prodMap hc))
    · apply autContinuous.mpr
      refine ContinuousMap.continuous_compactOpen.mpr fun K hK U hU => ?_
      change IsOpen {e : X ≃ₜ X | MapsTo e.symm K U}
      simp_rw [p095_l31]
      exact (ContinuousMap.isOpen_setOf_mapsTo hU.isClosed_compl.isCompact
        hK.isClosed.isOpen_compl).preimage hc
  exact ⟨htop,p095_l16 (MonoidHom.id _) continuous_id⟩
abbrev CompactOpenAutomorphisms := theorem_5_1_8

theorem exercise_5_1_85 (X G : Type*) [TopologicalSpace X] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] : IsTopologicalGroup C(X,G) := by
  letI : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have pair : Continuous (fun p : C(X,G) × C(X,G) => p.1.prodMk p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨f,g⟩
    rw [ContinuousAt, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn, nhds_prod_eq]
    exact fun K hK =>
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
        Filter.tendsto_id K hK).prodMk
        (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp Filter.tendsto_id K hK)
  exact { continuous_mul := (ContinuousMap.continuous_postcomp
            (⟨_,continuous_mul⟩ : C(G × G,G))).comp pair
          continuous_inv := ContinuousMap.continuous_postcomp (⟨_,continuous_inv⟩ : C(G,G)) }
abbrev PointwiseTopologicalGroup := exercise_5_1_85

abbrev p098_l07 (G : Type*) [TopologicalSpace G] := C(Circle,G)
abbrev FreeLoopGroup := p098_l07

end Laures.ABasicCourseInTopology.Chapter05

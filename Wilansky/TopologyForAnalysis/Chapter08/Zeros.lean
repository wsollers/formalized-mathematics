import Wilansky.TopologyForAnalysis.Chapter08.Remainders

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter Chapter04 Chapter05
universe u v
variable {S : Type u} {X : Type v} [TopologicalSpace S] [TopologicalSpace X] {e : S → X}

theorem problem_8_5_9 (embedding : IsEmbedding e) (dense : DenseRange e) (real : CEmbedded e)
    {F : C(X,ℝ)} {y : X} (zero : F y = 0) : ∃ x, F (e x) = 0 := by
  by_contra! nowhere
  let reciprocal : C(S,ℝ) := ⟨fun x => (F (e x))⁻¹,
    (F.continuous.comp embedding.continuous).inv₀ nowhere⟩
  obtain ⟨G,agrees⟩ := real reciprocal
  have identity : (fun z => F z * G z) = fun _ => (1 : ℝ) := by
    apply dense.equalizer (F.continuous.mul G.continuous) continuous_const
    funext x
    change F (e x) * G (e x) = 1
    rw [show G (e x) = (F (e x))⁻¹ from congrFun agrees x,mul_inv_cancel₀ (nowhere x)]
  have absurd : F y * G y = 1 := congrFun identity y
  simp [zero] at absurd
abbrev ZerosDetectedOnDenseRealExtensionDomain := @problem_8_5_9

theorem problem_8_5_11 [T35Space X] (embedding : IsEmbedding e) (dense : DenseRange e)
    (real : CEmbedded e) {F : C(X,ℝ)} {y : X} (outside : y ∉ range e) (zero : F y = 0) :
    {x | F (e x) = 0}.Infinite := by
  intro finite
  obtain ⟨g,vanishes,one,_⟩ := p081_l10.mp (inferInstanceAs (CompletelyRegularSpace X))
    y _ (finite.image e).isClosed (fun hit => outside (image_subset_range _ _ hit))
  let sum : C(X,ℝ) := ⟨fun x => |F x| + |g x|,F.continuous.abs.add g.continuous.abs⟩
  have value : g y = 0 := vanishes rfl
  obtain ⟨x,hit⟩ := problem_8_5_9 embedding dense real (F := sum) (y := y)
    (by simp [sum,zero,value])
  change |F (e x)| + |g (e x)| = 0 at hit
  have root : F (e x) = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (F (e x)),abs_nonneg (g (e x))])
  have unit : g (e x) = 1 := one (mem_image_of_mem _ root)
  simp [root,unit] at hit
abbrev ExteriorZeroHasInfinitelyManyOriginalZeros := @problem_8_5_11

theorem problem_8_5_10 [T35Space X] (embedding : IsEmbedding e) (dense : DenseRange e)
    (real : CEmbedded e) {F : C(X,ℝ)} {y : X} (outside : y ∉ range e) (zero : F y = 0) :
    {x | F (e x) = 0}.Nontrivial :=
  (problem_8_5_11 embedding dense real outside zero).nontrivial
abbrev ExteriorZeroHasTwoOriginalZeros := @problem_8_5_10

theorem problem_8_5_12 : IsContinuousZeroSet (range (eta (X := ℕ)))ᶜ := by
  let collapse := extendCompact (⟨(↑),OnePoint.continuous_coe⟩ : C(ℕ,OnePoint ℕ))
  have hits := p172_l43 p172_l10.1 p172_l08 collapse
    (ontoOfDense collapse OnePoint.denseRange_coe (e := eta) (funext (extendCompact_eta _)))
    (funext (extendCompact_eta _))
  rw [OnePoint.compl_range_coe] at hits
  have delta : IsGδ ({OnePoint.infty} : Set (OnePoint ℕ)) := by
    rw [← OnePoint.compl_range_coe]
    exact (countable_range _).isGδ_compl
  obtain ⟨f,zeros⟩ := (problem_4_3_5 _).mpr delta
  refine ⟨f.comp collapse,?_⟩
  ext z
  change z ∉ range eta ↔ f (collapse z) = 0
  rw [← mem_setOf (p := fun x => f x = 0),← zeros]
  constructor
  · intro outside
    rw [← hits]; exact mem_image_of_mem _ outside
  · intro root
    rintro ⟨n,rfl⟩
    exact OnePoint.coe_ne_infty n ((extendCompact_eta _ n).symm.trans root)
abbrev NaturalRemainderIsZeroSet := problem_8_5_12

theorem problem_8_5_9_star : CStarEmbedded (eta (X := ℕ)) ∧
    ∃ F : C(Beta ℕ,ℝ), (∃ z, F z = 0) ∧ ∀ n, F (eta n) ≠ 0 := by
  obtain ⟨F,zeros⟩ := problem_8_5_12
  obtain ⟨z,outside⟩ := betaNatOutside
  exact ⟨example_8_5_2_b,F,⟨z,show z ∈ {x | F x = 0} by rw [← zeros]; exact outside⟩,
    fun n root => (show eta n ∈ (range eta)ᶜ by rw [zeros]; exact root) (mem_range_self n)⟩
abbrev BoundedExtensionMissesZeros := problem_8_5_9_star

theorem problem_8_5_13 [PreconnectedSpace X] (compactTargets : KEmbedded.{u,v,0} e) :
    PreconnectedSpace S := by
  apply lemma_5_2_1.mpr
  intro f regular a b
  obtain ⟨F,agrees⟩ := compactTargets Bool ⟨f,regular⟩
  exact (congrFun agrees a).symm.trans
    ((PreconnectedSpace.constant (inferInstanceAs (PreconnectedSpace X))
      F.continuous (x := e a) (y := e b)).trans (congrFun agrees b))
abbrev CompactExtensionReflectsConnectedness := @problem_8_5_13

theorem problem_8_5_13_dense [T35Space X] [PreconnectedSpace X] (embedding : IsEmbedding e)
    (dense : DenseRange e) (bounded : CStarEmbedded e) : PreconnectedSpace S :=
  problem_8_5_13 (theorem_8_5_1 embedding dense bounded)
abbrev DenseBoundedExtensionReflectsConnectedness := @problem_8_5_13_dense

def endpoints : Set unitInterval := {0,1}

theorem endpointsDisconnected : ¬ PreconnectedSpace endpoints := by
  haveI : Finite endpoints := (show endpoints.Finite from (finite_singleton _).insert _).to_subtype
  intro connected
  let left : endpoints := ⟨0,Or.inl rfl⟩
  let right : endpoints := ⟨1,Or.inr rfl⟩
  have equality : left = right := connected.constant continuous_id (x := left) (y := right)
  exact zero_ne_one (congrArg Subtype.val equality)

theorem problem_8_5_6 : CEmbedded (Subtype.val : endpoints → unitInterval) ∧
    ¬ KEmbedded.{0,0,0} (Subtype.val : endpoints → unitInterval) :=
  ⟨example_8_5_1 ((finite_singleton _).insert _),fun compactTargets =>
    endpointsDisconnected (problem_8_5_13 compactTargets)⟩
abbrev EndpointRealExtensionNotCompactExtension := problem_8_5_6

theorem problem_8_5_5 : CStarEmbedded (Subtype.val : endpoints → unitInterval) ∧
    ¬ KEmbedded.{0,0,0} (Subtype.val : endpoints → unitInterval) ∧ ¬ Dense endpoints := by
  refine ⟨example_8_5_2_a problem_8_5_6.1,problem_8_5_6.2,fun dense => ?_⟩
  exact endpointsDisconnected (problem_8_5_13_dense IsEmbedding.subtypeVal
    dense.denseRange_val (example_8_5_2_a problem_8_5_6.1))
abbrev DensityEssentialForCompactExtension := problem_8_5_5

theorem problem_8_5_13_counterexample : PreconnectedSpace unitInterval ∧
    CStarEmbedded (Subtype.val : endpoints → unitInterval) ∧ ¬ PreconnectedSpace endpoints :=
  ⟨inferInstance,problem_8_5_5.1,endpointsDisconnected⟩
abbrev BoundedExtensionAloneDoesNotReflectConnectedness := problem_8_5_13_counterexample

theorem problem_8_5_109 {D : Set X} (dense : Dense D)
    (localExtension : ∀ f : C(D,ℝ), ∃ F : X → ℝ, F ∘ Subtype.val = f ∧
      ∀ x ∉ D, Continuous ((insert x D).restrict F)) : CEmbedded (Subtype.val : D → X) := by
  intro f
  obtain ⟨F,agrees,regular⟩ := localExtension f
  refine ⟨⟨F,?_⟩,agrees⟩
  by_cases full : D = univ
  · subst D
    have equality : F = fun x => f ⟨x,mem_univ _⟩ := funext fun x => congrFun agrees ⟨x,mem_univ _⟩
    rw [equality]; exact f.continuous.comp (continuous_id.subtype_mk _)
  · by_contra failure
    obtain ⟨x,outside,bad⟩ := problem_4_2_203_corrected failure dense full
    exact bad (regular x outside)
abbrev PointwiseEnlargementExtensionCriterion := @problem_8_5_109

end Wilansky.TopologyForAnalysis.Chapter08

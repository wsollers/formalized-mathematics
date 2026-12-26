import Wilansky.TopologyForAnalysis.Chapter08.Recovery
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Chapter04
open scoped BoundedContinuousFunction
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def betaRestriction : C(Beta X,ℝ) →+* (X →ᵇ ℝ) where
  toFun F := (BoundedContinuousFunction.mkOfCompact F).compContinuous ⟨eta,etaContinuous⟩
  map_zero' := by ext; rfl
  map_one' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

def problem_8_3_120 [T35Space X] : (X →ᵇ ℝ) ≃+* C(Beta X,ℝ) := by
  refine (RingEquiv.ofBijective betaRestriction ⟨?_,?_⟩).symm
  · intro F G equal
    exact ContinuousMap.ext (congrFun (etaDense.equalizer F.continuous G.continuous
      (funext fun x => congrArg (fun f : X →ᵇ ℝ => f x) equal)))
  · intro f
    have bound (x : X) : -‖f‖ ≤ f x ∧ f x ≤ ‖f‖ :=
      abs_le.mp (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
    obtain ⟨F,agrees⟩ := problem_8_3_1 f.toContinuousMap
      ⟨⟨‖f‖,by rintro _ ⟨x,rfl⟩; exact (bound x).2⟩,
       ⟨-‖f‖,by rintro _ ⟨x,rfl⟩; exact (bound x).1⟩⟩
    exact ⟨F,BoundedContinuousFunction.ext (congrFun agrees)⟩
abbrev BoundedRingAsBetaRing := @problem_8_3_120

theorem problem_8_3_121 [T35Space X] [T35Space Y] [FirstCountableTopology X]
    [FirstCountableTopology Y]
    (classification : ∀ (K : Type u) (L : Type v) [TopologicalSpace K] [TopologicalSpace L]
      [CompactSpace K] [CompactSpace L] [T2Space K] [T2Space L],
      (C(K,ℝ) ≃+* C(L,ℝ)) → Nonempty (K ≃ₜ L))
    (iso : (X →ᵇ ℝ) ≃+* (Y →ᵇ ℝ)) : Nonempty (X ≃ₜ Y) := by
  obtain ⟨h⟩ := classification (Beta X) (Beta Y)
    ((problem_8_3_120.symm.trans iso).trans problem_8_3_120)
  exact problem_8_3_119 h
abbrev FirstCountableRecoveryFromBoundedRing := @problem_8_3_121

def restrictionHom (e : C(X,Y)) : C(Y,ℝ) →+* C(X,ℝ) where
  toFun f := f.comp e
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def problem_8_6_108_hint [T35Space X] : C(X,ℝ) ≃+* C(↥(Upsilon X),ℝ) := by
  refine (RingEquiv.ofBijective (restrictionHom ⟨upsilonMap,upsilonContinuous⟩) ⟨?_,?_⟩).symm
  · intro F G equal
    exact ContinuousMap.ext (congrFun (upsilonDense.equalizer F.continuous G.continuous
      (funext fun x => congrArg (fun f : C(X,ℝ) => f x) equal)))
  · intro f
    obtain ⟨F,agrees⟩ := upsilonExtends f
    exact ⟨F,ContinuousMap.ext (congrFun agrees)⟩
abbrev AllRealTestsAsRealcompactificationRing := @problem_8_6_108_hint

theorem problem_8_6_108 [T35Space X] [T35Space Y] (left : ∀ x : X, IsGδ ({x} : Set X))
    (right : ∀ y : Y, IsGδ ({y} : Set Y))
    (classification : ∀ (K : Type u) (L : Type v) [TopologicalSpace K] [TopologicalSpace L]
      [T35Space K] [T35Space L], Realcompact K → Realcompact L →
      (C(K,ℝ) ≃+* C(L,ℝ)) → Nonempty (K ≃ₜ L))
    (iso : C(X,ℝ) ≃+* C(Y,ℝ)) : Nonempty (X ≃ₜ Y) := by
  obtain ⟨h⟩ := classification (↥(Upsilon X)) (↥(Upsilon Y)) theorem_8_6_1 theorem_8_6_1
    ((problem_8_6_108_hint.symm.trans iso).trans problem_8_6_108_hint)
  exact problem_8_6_107 left right h
abbrev SingletonGDeltaRecoveryFromRealRing := @problem_8_6_108

def problem_8_5_202_def (D : Set X) : Subalgebra ℝ C(D,ℝ) :=
  let restrict : C(X,ℝ) →ₐ[ℝ] C(D,ℝ) :=
    { restrictionHom (⟨Subtype.val,continuous_subtype_val⟩ : C(D,X)) with
      commutes' := fun _ => rfl }
  restrict.range
abbrev ExtendibleRealSubalgebra := @problem_8_5_202_def

theorem problem_8_5_202_equiv (D : Set X) :
    CEmbedded (Subtype.val : D → X) ↔ ExtendibleRealSubalgebra D = ⊤ := by
  constructor
  · intro extension
    apply top_unique
    intro f _
    obtain ⟨F,agrees⟩ := extension f
    exact ⟨F,ContinuousMap.ext (congrFun agrees)⟩
  · intro full f
    obtain ⟨F,equal⟩ := (show f ∈ ExtendibleRealSubalgebra D by rw [full]; trivial)
    exact ⟨F,funext fun x => congrArg (fun g : C(D,ℝ) => g x) equal⟩
abbrev FullRestrictionRingExactlyRealExtension := @problem_8_5_202_equiv

theorem problem_8_5_202_constants (D : Set X) (a : ℝ) :
    ContinuousMap.const D a ∈ ExtendibleRealSubalgebra D := ⟨ContinuousMap.const X a,rfl⟩
abbrev ConstantsInExtendibleRing := @problem_8_5_202_constants

theorem problem_8_5_202_separates [T35Space X] (D : Set X) {x y : D} (different : x ≠ y) :
    ∃ f ∈ ExtendibleRealSubalgebra D, f x ≠ f y := by
  obtain ⟨F,zero,one,_⟩ := p081_l10.mp (inferInstanceAs (CompletelyRegularSpace X))
    x.val {y.val} isClosed_singleton (fun equal => different (Subtype.ext equal))
  exact ⟨⟨fun z => F z.val,F.continuous.comp continuous_subtype_val⟩,⟨F,rfl⟩,
    fun equal => zero_ne_one ((zero rfl).symm.trans (equal.trans (one rfl)))⟩
abbrev ExtendibleRingSeparatesPoints := @problem_8_5_202_separates

end Wilansky.TopologyForAnalysis.Chapter08

import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.LocalChange
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Simplex
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Curves

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ} {D : Set (R k)} {E : Set (R n)} {Φ : (R k) → R n}

def definition_10_10 (D : Set (R k)) (E : Set (R n)) (Φ : (R k) → R n) : Prop :=
  IsOpen E ∧ IsCompact D ∧ MapsTo Φ D E ∧ definition_10_10_extension 1 D Φ
noncomputable abbrev ParametrizedSurface := @definition_10_10

def definition_10_10_domain (D : Set (R k)) : Prop :=
  (∃ a b, a ≤ b ∧ D = Icc a b) ∨ D = example_10_4_simplex k
noncomputable abbrev ParameterDomain := @definition_10_10_domain

theorem definition_10_10_compact (h : definition_10_10_domain D) : IsCompact D := by
  rcases h with ⟨a,b,_,rfl⟩|rfl
  · exact isCompact_Icc
  exact example_10_4_compact
noncomputable abbrev CompactParameterDomain := @definition_10_10_compact

theorem definition_10_10_representative (h : definition_10_10 D E Φ) :
    ∃ g, EqOn g Φ D ∧ MapsTo g D E ∧ ∀ x ∈ D, ContDiffAt ℝ 1 g x := by
  obtain ⟨_,_,m,W,g,o,s,c,u⟩ := h
  exact ⟨g,u,fun x hx => by rw [u hx]; exact m hx,fun x hx => c.contDiffAt (o.mem_nhds (s hx))⟩
noncomputable abbrev SurfaceExtensionRepresentative := @definition_10_10_representative

def definition_10_11 (k : ℕ) (E : Set (R n)) (A : (Fin k → Fin n) → (R n) → ℝ) : Prop :=
  1 ≤ k ∧ IsOpen E ∧ ∀ I, ContinuousOn (A I) E
noncomputable abbrev FormCoefficients := @definition_10_11

def definition_10_11_jacobian (I : Fin k → Fin n) (Φ : (R k) → R n) (u : R k) :=
  (fderiv ℝ (fun v i => Φ v (I i)) u).det
noncomputable abbrev CoordinateJacobian := @definition_10_11_jacobian

def definition_10_11_integral (A : (Fin k → Fin n) → (R n) → ℝ)
    (D : Set (R k)) (Φ : (R k) → R n) :=
  ∫ u in D, ∑ I, A I (Φ u) * definition_10_11_jacobian I Φ u
noncomputable abbrev FormIntegral := @definition_10_11_integral

def definition_10_11_class (r : WithTop (WithTop ℕ)) (E : Set (R n))
    (A : (Fin k → Fin n) → (R n) → ℝ) : Prop :=
  ∀ I, ContDiffOn ℝ r (A I) E
noncomputable abbrev FormRegularity := @definition_10_11_class

def definition_10_11_zero (E : Set (R n)) (f : (R n) → ℝ) := ContinuousOn f E
noncomputable abbrev ZeroForm := @definition_10_11_zero

theorem definition_10_11_matrix {u : R k} (I : Fin k → Fin n) (h : DifferentiableAt ℝ Φ u) :
    definition_10_11_jacobian I Φ u =
      Matrix.det (Matrix.of fun i j => fderiv ℝ Φ u (Pi.single j 1) (I i)) := by
  let L : (R n) →L[ℝ] (R k) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (I i)
  have a : HasFDerivAt (fun v i => Φ v (I i)) (L.comp (fderiv ℝ Φ u)) u :=
    L.hasFDerivAt.comp _ h.hasFDerivAt
  rw [definition_10_11_jacobian,a.fderiv]
  change LinearMap.det (L.comp (fderiv ℝ Φ u)).toLinearMap = _
  rw [← LinearMap.det_toMatrix']
  congr 1
noncomputable abbrev CoordinateMinor := @definition_10_11_matrix

theorem definition_10_10_curve {γ : ℝ → R n} {a b : ℝ} (ab : a ≤ b) (o : IsOpen E) :
    definition_10_10 ((fun u : R 1 => u 0) ⁻¹' Icc a b) E (fun u => γ (u 0)) ↔
    Chapter06.definition_6_26 γ a b ∧ MapsTo γ (Icc a b) E ∧
    ∃ (W : Set ℝ) (g : ℝ → R n), IsOpen W ∧ Icc a b ⊆ W ∧ ContDiffOn ℝ 1 g W ∧
      EqOn g γ (Icc a b) := by
  let i : ℝ → R 1 := fun t _ => t
  have ci : ContDiff ℝ 1 i := contDiff_pi.mpr fun _ => contDiff_id
  let p : (R 1) → ℝ := fun x => x 0
  have cp : ContDiff ℝ 1 p := contDiff_apply ℝ ℝ _
  constructor
  · rintro ⟨_,_,m,W,g,h,s,c,q⟩
    have f : MapsTo i (Icc a b) W := fun _ hx => s hx
    have e : EqOn γ (g ∘ i) (Icc a b) := fun t ht => (q (show i t ∈ p ⁻¹' Icc a b from ht)).symm
    exact ⟨⟨ab,(c.continuousOn.comp ci.continuous.continuousOn f).congr e⟩,
      fun x hx => m (show i x ∈ p ⁻¹' Icc a b from hx),i ⁻¹' W,g ∘ i,
      h.preimage ci.continuous,fun _ hx => f hx,c.comp ci.contDiffOn (mapsTo_preimage _ _),e.symm⟩
  rintro ⟨_,m,W,g,h,s,c,q⟩
  have K : p ⁻¹' Icc a b = i '' Icc a b := by
    ext u
    exact ⟨fun hx => ⟨u 0,hx,funext fun j => by rw [Subsingleton.elim j 0]⟩,
      by rintro ⟨x,hx,rfl⟩; exact hx⟩
  refine ⟨o,?_,fun _ hx => m hx,p ⁻¹' W,g ∘ p,h.preimage cp.continuous,
    preimage_mono s,c.comp cp.contDiffOn (mapsTo_preimage _ _),fun _ hx => q hx⟩
  change IsCompact (p ⁻¹' Icc a b)
  rw [K]
  exact isCompact_Icc.image ci.continuous
noncomputable abbrev OneSurfaceCurve := @definition_10_10_curve

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10

import Lebl.BasicAnalysis2.Background.Polar
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Conformal

/-! Supporting results for this book, which imports nothing from the source. The proofs were
carried over from Lebl.GuideToCultivatingComplexAnalysis, modules Chapter02.Differentiation,
Chapter02.Wirtinger. -/

noncomputable section
namespace Lebl.BasicAnalysis2.Background.PlaneCalculus

section
open Complex Filter Set
open scoped Topology ComplexConjugate Asymptotics ContDiff
variable {f : ℂ → ℂ} {U : Set ℂ} {z a : ℂ}

abbrev Holomorphic (f : ℂ → ℂ) (U : Set ℂ) := ∀ z ∈ U, DifferentiableAt ℂ f z

theorem openHolomorphy (hU : IsOpen U) : Holomorphic f U ↔ DifferentiableOn ℂ f U :=
  ⟨fun h z hz => (h z hz).differentiableWithinAt,
    fun h z hz => h.differentiableAt (hU.mem_nhds hz)⟩

end

section
open Complex Filter Set
open scoped Topology ComplexConjugate
variable {f g : ℂ → ℂ} {U : Set ℂ} {p : ℂ}

abbrev X (f : ℂ → ℂ) (p : ℂ) := lineDeriv ℝ f p 1

abbrev Y (f : ℂ → ℂ) (p : ℂ) := lineDeriv ℝ f p I

def Dz (f : ℂ → ℂ) (p : ℂ) := (X f p - I * Y f p)/2

def Dbar (f : ℂ → ℂ) (p : ℂ) := (X f p + I * Y f p)/2

theorem differentialCoefficients (h : DifferentiableAt ℝ f p) (a b : ℂ)
    (e : ∀ v, fderiv ℝ f p v = a*v+b*conj v) : Dz f p = a ∧ Dbar f p = b := by
  simp only [Dz,Dbar,X,Y,(h.hasFDerivAt.hasLineDerivAt 1).lineDeriv,
    (h.hasFDerivAt.hasLineDerivAt I).lineDeriv,e,conj_I,map_one]
  constructor
  · linear_combination (-a/2+b/2)*I_mul_I
  · linear_combination (a/2-b/2)*I_mul_I

theorem splitD (h : DifferentiableAt ℝ f p) (v : ℂ) :
    fderiv ℝ f p v = Dz f p*v + Dbar f p*conj v := by
  obtain ⟨a,b,e⟩ := PlaneMaps.splitRealLinearOperator (fderiv ℝ f p).toLinearMap
  obtain ⟨u,w⟩ := differentialCoefficients h a b e
  rw [u,w]; exact e v

theorem conjugateExchange (h : DifferentiableAt ℝ f p) :
    conj (Dz f p) = Dbar (conj ∘ f) p ∧ conj (Dbar f p) = Dz (conj ∘ f) p := by
  have d := conjCLE.toContinuousLinearMap.hasFDerivAt.comp p h.hasFDerivAt
  obtain ⟨a,b⟩ := differentialCoefficients d.differentiableAt (conj (Dbar f p)) (conj (Dz f p))
    (fun v => by
      rw [d.fderiv]
      change conj (fderiv ℝ f p v) = _
      rw [splitD h]; simp [add_comm])
  exact ⟨b.symm,a.symm⟩

end

end Lebl.BasicAnalysis2.Background.PlaneCalculus

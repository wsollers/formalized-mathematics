import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.SmoothDensity
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Square

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

local notation "S" => definition_10_26_simplex
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral
variable {p : Fin (k+1) → R n}

variable {A : (Fin k → Fin n) → (R n) → ℝ}
local notation "V" => helper_vertices

local notation "face" => definition_10_30_face
local notation "d" => definition_10_18
local notation "Jm" => definition_10_14_sign
variable {f : (R (k+1)) → ℝ}

local notation "bd" => definition_10_30_boundary
local notation "Cint" => definition_10_30_integral
local notation "posbd" => definition_10_31_image
variable {T U : (R (k+1)) → R (k+1)}

theorem helper_positive_faces (t : ∀ x ∈ Q (k+1), ContDiffAt ℝ 2 T x) :
    ∀ z ∈ bd T, MapsTo z.2 (Q k) (T '' Q (k+1)) ∧ ∀ x ∈ Q k, ContDiffAt ℝ 1 z.2 x := by
  intro z hz
  have b : definition_10_30 univ T := ⟨isOpen_univ,mapsTo_univ _ _,t⟩
  refine ⟨?_,fun x hx => ((definition_10_30_regular b z hz).2.2 _ hx).of_le (by decide)⟩
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
  exact fun x hx => mem_image_of_mem T (definition_10_30_maps j hx)
noncomputable abbrev PositiveBoundaryFaces := @helper_positive_faces

theorem definition_10_31_invariance
    (t : ∀ x ∈ Q (k+1), ContDiffAt ℝ 2 T x) (u : ∀ x ∈ Q (k+1), ContDiffAt ℝ 2 U x)
    (ht : InjOn T (Q (k+1))) (hu : InjOn U (Q (k+1)))
    (pt : ∀ x ∈ interior (Q (k+1)), 0 < (fderiv ℝ T x).det)
    (pu : ∀ x ∈ interior (Q (k+1)), 0 < (fderiv ℝ U x).det)
    (e : T '' Q (k+1) = U '' Q (k+1))
    (B : (Fin k → Fin (k+1)) → (R (k+1)) → ℝ)
    (h : ∀ I, ContinuousOn (B I) (T '' Q (k+1))) :
    Cint (posbd T) B = Cint (posbd U) B := by
  have b (g : (R (k+1)) → R (k+1)) : posbd g = bd g := by
    unfold definition_10_31_image definition_10_31
    rw [← definition_10_30_compat,definition_10_26_identity,comp_id]
  rw [b,b]
  have a := helper_positive_faces u
  rw [← e] at a
  haveI := isCompact_iff_compactSpace.mp (example_10_4_compact.image_of_continuousOn
    (show ContinuousOn T (Q (k+1)) from fun x hx => (t x hx).continuousAt.continuousWithinAt))
  refine helper_chain_dense (helper_positive_faces t) a ?_ h
  intro A c
  have y : definition_10_30 univ T := ⟨isOpen_univ,mapsTo_univ _ _,t⟩
  have z : definition_10_30 univ U := ⟨isOpen_univ,mapsTo_univ _ _,u⟩
  have r (I) := ((c I).of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)).contDiffOn (s := univ)
  rw [← theorem_10_33_simplex y r,← theorem_10_33_simplex z r,
    helper_top_substitution ht (fun x hx => (t x hx).differentiableAt (by simp)) (fun x hx => (pt x hx).le),
    helper_top_substitution hu (fun x hx => (u x hx).differentiableAt (by simp)) (fun x hx => (pu x hx).le),e]
noncomputable abbrev PositiveBoundaryIndependence := @definition_10_31_invariance

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10

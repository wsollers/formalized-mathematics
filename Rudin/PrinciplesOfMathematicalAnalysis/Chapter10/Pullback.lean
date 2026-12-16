import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Differential
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Wedge

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ} {D : Set (R k)} {E : Set (R n)} {Φ : (R k) → R n}
variable {A B : (Fin k → Fin n) → (R n) → ℝ}
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

variable {m p q : ℕ} {T : (R n) → R m}
variable {a b : (Fin k → Fin m) → (R m) → ℝ}
local notation "df" => definition_10_18_df
local notation "wedge" => definition_10_17

def definition_10_21 (T : (R n) → R m) (a : (Fin k → Fin m) → (R m) → ℝ)
    (L : Fin k → Fin n) (x : R n) :=
  ∑ I : Fin k → Fin m, a I (T x) *
    ∏ i, df (fun y => T y (I i)) (fun _ => L i) x
noncomputable abbrev FormPullback := @definition_10_21

local notation "pb" => definition_10_21

theorem definition_10_21_component (o : IsOpen E) (c : ContDiffOn ℝ 1 T E) (i : Fin m) :
    definition_10_11 1 E (df (fun y => T y i)) := by
  refine ⟨le_rfl,o,fun L => ?_⟩
  have h : ContDiffOn ℝ 1 (fun y => T y i) E := fun x hx =>
    (contDiffAt_pi.mp (c.contDiffAt (o.mem_nhds hx)) i).contDiffWithinAt
  exact (h.continuousOn_fderiv_of_isOpen o le_rfl).clm_apply continuousOn_const
noncomputable abbrev ComponentOneForm := @definition_10_21_component

theorem definition_10_21_continuous {V : Set (R m)} (o : IsOpen E) (c : ContDiffOn ℝ 1 T E)
    (t : MapsTo T E V) (g : ∀ I, ContinuousOn (a I) V) (L : Fin k → Fin n) :
    ContinuousOn (pb T a L) E := by
  unfold definition_10_21
  apply continuousOn_finsetSum
  intro I _
  apply ((g I).comp c.continuousOn t).mul
  apply continuousOn_finsetProd
  exact fun i _ => (definition_10_21_component o c (I i)).2.2 _
noncomputable abbrev PullbackContinuity := @definition_10_21_continuous

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10

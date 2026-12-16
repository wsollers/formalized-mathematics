import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Contraction
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.RadialAverage

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "d" => definition_10_18
variable {k n : ℕ} {E : Set (R n)}
variable {A : (Fin k → Fin n) → (R n) → ℝ}


local notation "M" => helper_minor
local notation "valf" => helper_value
local notation "U" => Icc (0:ℝ) 1
variable {a : R n} {f : (R n) → ℝ}


variable {B : (Fin (k+1) → Fin n) → (R n) → ℝ}

local notation "ι" => helper_interior_product

theorem helper_contraction_formula (a : R n) (h : definition_10_34_closed E B)
    {x : R n} (hx : x ∈ E) (W : Fin (k+1) → R n) :
    valf (d (ι a B)) x W =
      ∑ I, (((k:ℝ)+1)*B I x + fderiv ℝ (B I) x (x-a)) * M I W := by
  rw [helper_value_d]
  simp_rw [helper_contraction_derivative a h.1 h.2.1 hx,mul_add]
  rw [Finset.sum_add_distrib,helper_closed_value h hx]
  have u (j : Fin (k+1)) :
      (-1:ℝ)^j.val * (∑ I, B I x * M I (Fin.cons (W j) (W ∘ j.succAbove))) =
      ∑ I, B I x * M I W := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ => by rw [mul_left_comm,helper_minor_replace]
  simp_rw [u]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun I _ => by ring
noncomputable abbrev RadialContractionFormula := @helper_contraction_formula

theorem theorem_10_39 (v : Convex ℝ E) (h : definition_10_34_closed E B) :
    definition_10_34 E B := by
  rcases E.eq_empty_or_nonempty with rfl|⟨a,m⟩
  · refine ⟨h.1,0,fun _ => contDiffOn_const,?_⟩
    intro D Φ _ t _
    rw [show D = ∅ from Set.eq_empty_of_forall_notMem fun _ hx => t hx]
    simp [definition_10_11_integral]
  let C := fun I => helper_average k a (B I)
  have c : definition_10_34_closed E C := helper_average_closed v m h
  refine ⟨h.1,ι a C,helper_contraction_smooth a h.1 c.2.1,helper_value_eq ?_⟩
  intro x hx W
  rw [helper_contraction_formula a c hx]
  exact Finset.sum_congr rfl fun I _ => by rw [show ((k:ℝ)+1)*C I x +
    fderiv ℝ (C I) x (x-a) = B I x from helper_average_identity k h.1 v m (h.2.1 I) hx]
noncomputable abbrev PoincareLemma := @theorem_10_39

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10

import Zorich.MathematicalAnalysis2.Chapter10.SuccessiveVectorDerivatives

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget

universe u
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set X} {f : X → Y} {x : X}

-- PDF 99:42–48. To evaluate a nested operator, use the first
-- vector and then apply the remaining vectors to the result.
def nestedValue (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    (n : ℕ) → (Fin n → X) → (derivativeRange ℝ X Y n).carrier → Y
  | 0, _, value => value
  | n + 1, h, A => nestedValue Y n (Fin.tail h) (A.val (h 0))

-- For directional differentiation start from the other end.
-- The final step takes the derivative along the first vector,
-- on the open interior where the preceding derivatives exist.
def successiveDirections (U : Set X) (f : X → Y) : (n : ℕ) → (Fin n → X) → X → Y
  | 0, _ => f
  | n + 1, h => directionalRepresentative (interior (definition_10_5_1 ℝ U f n).domain)
      (successiveDirections U f n (Fin.tail h)) (h 0)

-- Apply (10.64) successively with each fixed-vector evaluation.
theorem evaluateNestedLimit (n : ℕ) (h : Fin n → X)
    {g : X → (derivativeRange ℝ X Y n).carrier} {v : (derivativeRange ℝ X Y n).carrier}
    {k : X} (limit : definition_10_5_2 U g x k v) :
    definition_10_5_2 U (fun z => nestedValue Y n h (g z)) x k (nestedValue Y n h v) := by
  induction n with
  | zero => exact limit
  | succ n previous =>
    have first := formula_10_64 (Y := (derivativeRange ℝ X Y (n + 1)).carrier)
      (evaluationOperator ℝ (derivativeRange ℝ X Y n).carrier (h 0)) limit
    exact previous (Fin.tail h) first

-- A supplied induction following the two-vector calculation.
-- At each stage prove the limit itself, so a representative at an
-- undefined point can never substitute for an intermediate limit.
theorem successiveDirectionLimit (n : ℕ) (h : Fin (n + 1) → X)
    (member : x ∈ (definition_10_5_1 ℝ U f (n + 1)).domain) :
    definition_10_5_2 (interior (definition_10_5_1 ℝ U f n).domain)
      (successiveDirections U f n (Fin.tail h)) x (h 0)
      (nestedValue Y (n + 1) h ((definition_10_5_1 ℝ U f (n + 1)).representative x)) := by
  induction n generalizing x with
  | zero =>
    have d : definition_10_3_1 U f x ℝ := member
    rw [firstDifferentialOperator d]
    exact directionalLimitOnInterior d (h 0)
  | succ n previous =>
    let F := definition_10_5_1 ℝ U f (n + 1)
    have d : definition_10_3_1 F.domain F.representative x ℝ := member
    have same := (formula_10_60 ℝ U f (n + 1) member).2 _ (differentialAt_spec d)
    have limit := directionalLimitOnInterior d (h 0)
    rw [same] at limit
    apply vectorDerivativeOnRestriction (evaluateNestedLimit (Y := Y) (n + 1) (Fin.tail h) limit)
    funext z
    have inside : z.val ∈ F.domain := interior_subset z.property
    exact (directionalRepresentativeAt (previous (Fin.tail h) inside)).symm

open ArgumentSplit

section
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]

-- Proposition 4 uses the length 1 + k for its two groups. The
-- tuple is indexed by k + 1, so record the change of index explicitly.
private theorem groupingValue {k r : ℕ} (length : r = 1 + k)
    (B : p074_l22 K (fun _ : Fin 1 => X) (p074_l22 K (fun _ : Fin k => X) Y))
    (h : Fin r → X) :
    let group : p074_l22 K (fun _ : Fin 1 => X) (p074_l22 K (fun _ : Fin k => X) Y) ≃ₗᵢ[K]
        p074_l22 K (fun _ : Fin r => X) Y := by
      rw [length]
      exact proposition_10_2_4 (m := 1) (k := k) (fun _ => X)
    (group B).val h =
      (B.val (fun i => h (Fin.cast length.symm (i.castAdd k)))).val
        (fun j => h (Fin.cast length.symm (j.natAdd 1))) := by
  subst r
  rfl

-- The split of the tuple uses only the transformation spaces.
-- It therefore applies over both scalar fields in the symmetry proof.
theorem differentialArgumentsStep (n : ℕ) (h : Fin (n + 2) → X)
    (A : (derivativeRange K X Y (n + 2)).carrier) :
    (differentialArguments K X Y (n + 1) A).val h =
      (differentialArguments K X Y n (A.val (h 0))).val (Fin.tail h) := by
  let B := firstDifferentialInput K X _
    (transportDifferentialRange X (differentialArguments K X Y n) A)
  have split := groupingValue (Nat.add_comm (n + 1) 1) B h
  have remaining : (fun j : Fin (n + 1) =>
      h (Fin.cast (Nat.add_comm (n + 1) 1).symm (j.natAdd 1))) = Fin.tail h := by
    funext j
    apply congrArg h
    apply Fin.ext
    simp
  rw [remaining] at split
  exact split

end

-- The multilinear form of §10.5.1 takes exactly the nested
-- operator value on these vectors, in this order.
theorem differentialArgumentsValue (n : ℕ) (h : Fin (n + 1) → X)
    (A : (derivativeRange ℝ X Y (n + 1)).carrier) :
    (differentialArguments ℝ X Y n A).val h = nestedValue Y (n + 1) h A := by
  induction n with
  | zero => rfl
  | succ n previous =>
    have split := differentialArgumentsStep (K := ℝ) (Y := Y) n h A
    exact split.trans (previous (Fin.tail h) (A.val (h 0)))

-- Formula (10.67) identifies the multilinear value with both
-- the successive applications and the successive derivatives.
theorem formula_10_67 (n : ℕ) (h : Fin (n + 1) → X)
    (member : x ∈ (definition_10_5_1 ℝ U f (n + 1)).domain) :
    let applied := nestedValue Y (n + 1) h ((definition_10_5_1 ℝ U f (n + 1)).representative x)
    (multilinearDifferential n member).val h = applied ∧
      applied = successiveDirections U f (n + 1) h x := by
  exact ⟨differentialArgumentsValue (Y := Y) n h _,
    (directionalRepresentativeAt (successiveDirectionLimit n h member)).symm⟩

abbrev IteratedDirectionalDerivativeFormula := @formula_10_67

end
end Zorich.MathematicalAnalysis2.Chapter10

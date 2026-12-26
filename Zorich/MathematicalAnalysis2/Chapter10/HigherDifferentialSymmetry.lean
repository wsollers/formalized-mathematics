import Zorich.MathematicalAnalysis2.Chapter10.SecondDifferentialSymmetry
import Zorich.MathematicalAnalysis2.Chapter10.SuccessiveDirectionsAllOrders

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget ArgumentSplit

universe u
variable (K : Type*) [RCLike K] {X Y Z : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z] {U : Set X} {f : X → Y} {x : X}

-- PDF 101:7–10. To differentiate a symmetry identity, hold
-- its vectors fixed. Evaluating the nested operator at them
-- is continuous linear by repeated use of the pairing on p. 82.
def evaluateTuple (Y : Type u) [NormedAddCommGroup Y] [NormedSpace K Y] :
    (n : ℕ) → (Fin n → X) → continuousLinearSubspace K (derivativeRange K X Y n).carrier Y
  | 0, _ => ⟨LinearMap.id, continuous_id⟩
  | n + 1, h => composeContinuousLinear (evaluateTuple Y n (Fin.tail h))
      (evaluationOperator K (derivativeRange K X Y n).carrier (h 0))

-- If evaluations agree on the domain, their values on the
-- differential agree too. Postcompose (10.31) with each evaluation
-- and compare the resulting linear parts of precisely the same map.
private theorem equalEvaluations (A B : continuousLinearSubspace K Y Z)
    {L : continuousLinearSubspace K X Y} (d : definition_10_3_2 U f x L)
    (same : ∀ z ∈ U, A.val (f z) = B.val (f z)) (h : X) :
    A.val (L.val h) = B.val (L.val h) := by
  obtain ⟨inside, α, expansion, small⟩ := d
  have post (T : continuousLinearSubspace K Y Z) :
      definition_10_3_2 U (T.val ∘ f) x (composeContinuousLinear T L) := by
    refine ⟨inside, T.val ∘ α, ?_, (linearImageBigO T α _).trans_isLittleO small⟩
    intro k member
    change T.val (f (x + k)) - T.val (f x) = T.val (L.val k) + T.val (α k)
    rw [← map_sub, expansion k member, map_add]
  have other : definition_10_3_2 U (A.val ∘ f) x (composeContinuousLinear B L) := by
    obtain ⟨_, β, equation, remainder⟩ := post B
    refine ⟨inside, β, ?_, remainder⟩
    intro k member
    rw [Function.comp_apply, Function.comp_apply, same _ member, same _ (interior_subset inside)]
    exact equation k member
  have existsDerivative : definition_10_3_1 U (A.val ∘ f) x K :=
    ⟨inside, composeContinuousLinear A L, (post A).2⟩
  exact congrArg (fun C : continuousLinearSubspace K X Z => C.val h)
    ((proposition_10_3_1 existsDerivative).unique (post A) other)

-- The first two arguments enter the second differential of the
-- mapping of order n. Its values still take n further inputs.
private theorem exchangeInitial (n : ℕ) (member : x ∈ (definition_10_5_1 K U f (n + 2)).domain)
    (h : Fin (n + 2) → X) :
    let B := (definition_10_5_1 K U f (n + 2)).representative x
    (evaluateTuple K Y (n + 2) (h ∘ Equiv.swap 0 (Fin.succ 0))).val B =
      (evaluateTuple K Y (n + 2) h).val B := by
  let F := definition_10_5_1 K U f n
  let B := (definition_10_5_1 K U f (n + 2)).representative x
  have twice : x ∈ (definition_10_5_1 K F.domain F.representative 2).domain := member
  have reversed : (B.val (h (Fin.succ 0))).val (h 0) = (B.val (h 0)).val (h (Fin.succ 0)) :=
    secondOperatorSwap K twice _ _
  have tail : Fin.tail (Fin.tail (h ∘ Equiv.swap 0 (Fin.succ 0))) = Fin.tail (Fin.tail h) := by
    funext i
    change h (Equiv.swap 0 (Fin.succ 0) i.succ.succ) = h i.succ.succ
    apply congrArg h
    exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (fun eq => Fin.succ_ne_zero i (Fin.succ_injective _ eq))
  change (evaluateTuple K Y n (Fin.tail (Fin.tail (h ∘ Equiv.swap 0 (Fin.succ 0))))).val
      ((B.val (h (Equiv.swap 0 (Fin.succ 0) 0))).val (h (Equiv.swap 0 (Fin.succ 0) (Fin.succ 0)))) =
    (evaluateTuple K Y n (Fin.tail (Fin.tail h))).val ((B.val (h 0)).val (h (Fin.succ 0)))
  rw [tail, Equiv.swap_apply_left, Equiv.swap_apply_right, reversed]

-- To exchange the first argument with a later one, bring that
-- argument to the second position, interchange the first two,
-- and undo the initial move.
private theorem allPairExchanges {E W : Type*} {n : ℕ} (value : (Fin (n + 2) → E) → W)
    (front : ∀ h, value (h ∘ Equiv.swap 0 (Fin.succ 0)) = value h)
    (later : ∀ h (i j : Fin (n + 1)), value (h ∘ Equiv.swap i.succ j.succ) = value h)
    (h : Fin (n + 2) → E) (i j : Fin (n + 2)) : value (h ∘ Equiv.swap i j) = value h := by
  have move (k : Fin (n + 1)) : value (h ∘ Equiv.swap k.succ 0) = value h := by
    rw [← Equiv.swap_mul_swap_mul_swap (Fin.succ_ne_zero (0 : Fin (n + 1))).symm
      (Fin.succ_ne_zero k).symm]
    let shift := Equiv.swap (Fin.succ 0) k.succ
    change value (((h ∘ shift) ∘ Equiv.swap 0 (Fin.succ 0)) ∘ shift) = value h
    exact (later _ 0 k).trans ((front _).trans (later h 0 k))
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j
    · simp
    rw [Equiv.swap_comm]
    exact move b
  exact Fin.cases (move a) (fun b => later h a b) j

-- Differentiate the lower-order symmetry identity to handle
-- exchanges among all but the first argument.
theorem nestedDifferentialSwap (n : ℕ)
    (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain)
    (h : Fin (n + 1) → X) (i j : Fin (n + 1)) :
    let A := (definition_10_5_1 K U f (n + 1)).representative x
    (evaluateTuple K Y (n + 1) (h ∘ Equiv.swap i j)).val A =
      (evaluateTuple K Y (n + 1) h).val A := by
  induction n generalizing x with
  | zero =>
    have same : i = j := by omega
    simp [same]
  | succ n previous =>
    let F := definition_10_5_1 K U f (n + 1)
    let A := (definition_10_5_1 K U f (n + 2)).representative x
    apply allPairExchanges (fun v => (evaluateTuple K Y (n + 2) v).val A)
      (exchangeInitial K n member) _ h i j
    intro v a b
    have tail : Fin.tail (v ∘ Equiv.swap a.succ b.succ) = Fin.tail v ∘ Equiv.swap a b := by
      funext k
      simp only [Function.comp_apply, Fin.tail, Equiv.swap_apply_def, Fin.succ_inj]
      split_ifs <;> rfl
    have head : Equiv.swap a.succ b.succ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
    change (evaluateTuple K Y (n + 1) (Fin.tail (v ∘ Equiv.swap a.succ b.succ))).val
        (A.val (v (Equiv.swap a.succ b.succ 0))) =
      (evaluateTuple K Y (n + 1) (Fin.tail v)).val (A.val (v 0))
    rw [tail, head]
    exact equalEvaluations K _ _ (formula_10_60 K U f (n + 1) member).1
      (fun _ point => previous point (Fin.tail v) a b) (v 0)

-- Recover the continuous multilinear form by the same grouping
-- as in (10.67), without any restriction to real scalars.
theorem evaluateTupleValue (n : ℕ) (h : Fin (n + 1) → X)
    (A : (derivativeRange K X Y (n + 1)).carrier) :
    (differentialArguments K X Y n A).val h = (evaluateTuple K Y (n + 1) h).val A := by
  induction n with
  | zero => rfl
  | succ n previous =>
    rw [differentialArgumentsStep]
    exact previous (Fin.tail h) (A.val (h 0))

-- PDF 99:53–55, proof completed on PDF 101:7–10. Existence at
-- the point suffices for symmetry with respect to any two inputs.
theorem proposition_10_5_1 (n : ℕ)
    (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain)
    (h : Fin (n + 1) → X) (i j : Fin (n + 1)) :
    (multilinearDifferential n member).val (h ∘ Equiv.swap i j) =
      (multilinearDifferential n member).val h := by
  unfold multilinearDifferential
  rw [evaluateTupleValue, evaluateTupleValue]
  exact nestedDifferentialSwap K n member h i j

abbrev SymmetryOfHigherDifferentials := @proposition_10_5_1

end
end Zorich.MathematicalAnalysis2.Chapter10

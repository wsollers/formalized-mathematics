import Zorich.MathematicalAnalysis2.Chapter10.HigherDifferentialSymmetry
import Zorich.MathematicalAnalysis2.Chapter10.LocallyBoundedPartials
import Mathlib.GroupTheory.Perm.Fin

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget ArgumentSplit Filter Topology Equiv

universe u
variable (K : Type*) [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {x : X}

-- PDF 103:10–11. Details of the induction on PDF 101:7–10.
-- Fix all the arguments except the first. Evaluating a lower
-- differential at the fixed arguments is continuous linear. Thus
-- the new tangent is obtained by inserting its input in front.
theorem tangentOfFixedEvaluation (n : ℕ)
    (member : x ∈ (definition_10_5_1 K U f (n + 2)).domain)
    (v : Fin (n + 1) → X) :
    let F := definition_10_5_1 K U f (n + 1)
    let A := (definition_10_5_1 K U f (n + 2)).representative x
    let evaluation := evaluateTuple K Y (n + 1) v
    definition_10_3_2 Set.univ (evaluation.val ∘ F.representative) x
      (composeContinuousLinear evaluation A) := by
  let F := definition_10_5_1 K U f (n + 1)
  let A := (definition_10_5_1 K U f (n + 2)).representative x
  have tangent := localTangent (formula_10_60 K U f (n + 1) member).1
    univ_mem EventuallyEq.rfl
  have d : definition_10_3_1 Set.univ F.representative x K :=
    ⟨tangent.1, A, tangent.2⟩
  obtain ⟨evaluated, chain⟩ := example_10_3_3 isOpen_univ d (evaluateTuple K Y (n + 1) v)
  have result := differentialAt_spec evaluated
  rw [chain, (proposition_10_3_1 d).unique (differentialAt_spec d) tangent] at result
  exact result

-- For any permutation choose the argument that moves to the front.
-- After exchanging it with the first, only the tail is permuted.
-- To exchange the first with a later argument, move the latter to
-- second place, exchange the first two, then undo the tail move.
private theorem reorderInputs {E W : Type*} {n : ℕ} (value : (Fin (n + 2) → E) → W)
    (initial : ∀ h, value (h ∘ swap 0 (Fin.succ 0)) = value h)
    (later : ∀ g h, g 0 = h 0 → ∀ σ : Perm (Fin (n + 1)),
      Fin.tail g = Fin.tail h ∘ σ → value g = value h)
    (h : Fin (n + 2) → E) (π : Perm (Fin (n + 2))) : value (h ∘ π) = value h := by
  have shift (g : Fin (n + 2) → E) (k : Fin (n + 1)) :
      value (g ∘ swap (Fin.succ 0) k.succ) = value g := by
    refine later _ _ ?_ (swap 0 k) ?_
    · exact congrArg g
        (swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm)
    · funext j
      simp only [Function.comp_apply, Fin.tail, swap_apply_def, Fin.succ_inj]
      split_ifs <;> rfl
  have move (i : Fin (n + 2)) : value (h ∘ swap 0 i) = value h := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    rw [swap_comm, ← swap_mul_swap_mul_swap (Fin.succ_ne_zero (0 : Fin (n + 1))).symm
      (Fin.succ_ne_zero k).symm]
    let bring := swap (Fin.succ 0) k.succ
    change value (((h ∘ bring) ∘ swap 0 (Fin.succ 0)) ∘ bring) = value h
    exact (shift _ k).trans ((initial _).trans (shift h k))
  obtain ⟨⟨i, σ⟩, rfl⟩ := Perm.decomposeFin.symm.surjective π
  refine Eq.trans (later _ _ ?_ σ ?_) (move i)
  · simp only [Function.comp_apply, Perm.decomposeFin_symm_apply_zero, swap_apply_left]
  funext j
  simp only [Fin.tail, Function.comp_apply, Perm.decomposeFin_symm_apply_succ]

-- The first two arguments belong to the second differential of
-- the operator-valued mapping of order n. For the other arguments,
-- differentiate the lower-order symmetry on a neighborhood of x.
theorem exercise_10_5_2 (n : ℕ)
    (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain)
    (h : Fin (n + 1) → X) (π : Perm (Fin (n + 1))) :
    (multilinearDifferential n member).val (h ∘ π) =
      (multilinearDifferential n member).val h := by
  induction n generalizing x with
  | zero =>
    rw [show h ∘ π = h from funext fun i => congrArg h (show π i = i by omega)]
  | succ n previous =>
    let A := (definition_10_5_1 K U f (n + 2)).representative x
    let F := definition_10_5_1 K U f (n + 1)
    unfold multilinearDifferential
    rw [evaluateTupleValue, evaluateTupleValue]
    apply reorderInputs (fun v => (evaluateTuple K Y (n + 2) v).val A) _ _ h π
    · intro v
      let G := definition_10_5_1 K U f n
      have twice : x ∈ (definition_10_5_1 K G.domain G.representative 2).domain := member
      have exchange : (A.val (v (Fin.succ 0))).val (v 0) = (A.val (v 0)).val (v (Fin.succ 0)) :=
        secondOperatorSwap K twice _ _
      let swapFirst := swap (0 : Fin (n + 2)) (Fin.succ 0)
      have tail : Fin.tail (Fin.tail (v ∘ swapFirst)) = Fin.tail (Fin.tail v) := by
        funext j
        exact congrArg v (swap_apply_of_ne_of_ne (Fin.succ_ne_zero j.succ)
          (fun eq => Fin.succ_ne_zero j (Fin.succ_injective _ eq)))
      change (evaluateTuple K Y n (Fin.tail (Fin.tail (v ∘ swapFirst)))).val
          ((A.val (v (swapFirst 0))).val (v (swapFirst (Fin.succ 0)))) =
        (evaluateTuple K Y n (Fin.tail (Fin.tail v))).val ((A.val (v 0)).val (v (Fin.succ 0)))
      rw [tail, show swapFirst 0 = Fin.succ 0 from swap_apply_left _ _,
        show swapFirst (Fin.succ 0) = 0 from swap_apply_right _ _, exchange]
    intro u v sameHead σ sameTail
    let left := evaluateTuple K Y (n + 1) (Fin.tail u)
    let right := evaluateTuple K Y (n + 1) (Fin.tail v)
    have near : F.domain ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp member.1
    have agrees : left.val ∘ F.representative =ᶠ[𝓝 x] right.val ∘ F.representative := by
      filter_upwards [near] with z inside
      have identity := previous (x := z) inside (Fin.tail v) σ
      unfold multilinearDifferential at identity
      rw [evaluateTupleValue, evaluateTupleValue, ← sameTail] at identity
      exact identity
    have first := localTangent (tangentOfFixedEvaluation K n member (Fin.tail u))
      univ_mem agrees
    have second := tangentOfFixedEvaluation K n member (Fin.tail v)
    have d : definition_10_3_1 Set.univ (right.val ∘ F.representative) x K :=
      ⟨second.1, composeContinuousLinear right A, second.2⟩
    change left.val (A.val (u 0)) = right.val (A.val (v 0))
    rw [sameHead]
    exact congrArg (fun T : continuousLinearSubspace K X Y => T.val (v 0))
      ((proposition_10_3_1 d).unique first second)

abbrev HigherDifferentialUnderPermutations := @exercise_10_5_2

end
end Zorich.MathematicalAnalysis2.Chapter10

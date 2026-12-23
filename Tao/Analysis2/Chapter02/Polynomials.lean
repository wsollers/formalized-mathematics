import Tao.Analysis2.Chapter02.Arithmetic

/-! §2.2. Euclidean products and polynomials (PDF 42). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Finset
open scoped Classical

variable {X : Type*} {d : X → X → ℝ} {n m : ℕ}

theorem constantContinuous (d : X → X → ℝ) (c : ℝ) :
    ContinuousIn d RealDistance (fun _ => c) :=
  fun _ ε hε => ⟨1, zero_lt_one, fun _ _ => by rw [example_1_1_4.self]; exact hε⟩

theorem sumContinuous (hd : MetricLaws d) {ι : Type*} (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i, ContinuousIn d RealDistance (f i)) :
    ContinuousIn d RealDistance (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using constantContinuous d 0
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (corollary_2_2_3_b hd (hf i) ih 1).1

def planePolynomial (c : Fin (n + 1) → Fin (m + 1) → ℝ) (z : Coordinates 2) :=
  ∑ i, ∑ j, c i j * z 0 ^ (i : ℕ) * z 1 ^ (j : ℕ)

theorem coordinatePower {k : ℕ} (i : Fin k) (a : ℕ) :
    ContinuousIn euclideanDistance RealDistance (fun z : Coordinates k => z i ^ a) := by
  have h := continuousBridge.mpr (show Continuous (fun t : ℝ => t ^ a) from continuous_id.pow a)
  exact corollary_2_1_7_b (example_1_1_6 _) example_1_1_4 example_1_1_4
    (projectionContinuous i) h

theorem exercise_2_2_5 (c : Fin (n + 1) → Fin (m + 1) → ℝ) :
    ContinuousIn euclideanDistance RealDistance (planePolynomial c) := by
  apply sumContinuous (example_1_1_6 2)
  intro i
  apply sumContinuous (example_1_1_6 2)
  intro j
  have hx := coordinatePower (k := 2) 0 i
  have hy := coordinatePower (k := 2) 1 j
  have hc := (corollary_2_2_3_b (example_1_1_6 2) hx hx (c i j)).2.2.2.2.2.1
  exact (corollary_2_2_3_b (example_1_1_6 2) hc hy 1).2.2.1

abbrev PlanePolynomialContinuous := @exercise_2_2_5

theorem exercise_2_2_5_comp (c : Fin (n + 1) → Fin (m + 1) → ℝ)
    (hd : MetricLaws d) {f g : X → ℝ} (hf : ContinuousIn d RealDistance f)
    (hg : ContinuousIn d RealDistance g) :
    ContinuousIn d RealDistance (fun x => planePolynomial c ![f x, g x]) :=
  corollary_2_1_7_b (f := realPair f g) (g := planePolynomial c) hd (example_1_1_6 2) example_1_1_4
    ((lemma_2_2_1_b hd f g).mp ⟨hf, hg⟩) (exercise_2_2_5 c)

abbrev PlanePolynomialSubstitution := @exercise_2_2_5_comp

theorem p042_l19 (z : Coordinates 2) :
    planePolynomial (n := 3) (m := 2)
      ![![6,3,0], ![0,0,2], ![-1,0,0], ![1,0,0]] z =
        z 0 ^ 3 + 2 * z 0 * z 1 ^ 2 - z 0 ^ 2 + 3 * z 1 + 6 := by
  norm_num [planePolynomial, Fin.sum_univ_succ]
  ring

abbrev PlanePolynomialExample := p042_l19

theorem exercise_2_2_6 (hd : MetricLaws d) (f : X → Coordinates m) (g : X → Coordinates n) :
    (ContinuousIn d euclideanDistance f ∧ ContinuousIn d euclideanDistance g) ↔
      ContinuousIn d euclideanDistance (fun x => Fin.append (f x) (g x)) := by
  rw [coordinateContinuity hd, coordinateContinuity hd, coordinateContinuity hd]
  constructor
  · rintro ⟨hf, hg⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · simpa only [Fin.append_left] using hf i
    · simpa only [Fin.append_right] using hg j
  · exact fun h => ⟨fun i => by simpa only [Fin.append_left] using h (Fin.castAdd n i),
      fun j => by simpa only [Fin.append_right] using h (Fin.natAdd m j)⟩

abbrev ConcatenateContinuous := @exercise_2_2_6

theorem monomialContinuous (hd : MetricLaws d) (k : ℕ) (f : X → Coordinates k)
    (hf : ContinuousIn d euclideanDistance f) (a : Fin k → ℕ) :
    ContinuousIn d RealDistance (fun x => ∏ i, f x i ^ a i) := by
  induction k with
  | zero => simpa using constantContinuous d 1
  | succ k ih =>
    let u : X → Coordinates k := fun x i => f x (Fin.castSucc i)
    let v : X → Coordinates 1 := fun x _ => f x (Fin.last k)
    have he : (fun x => Fin.append (u x) (v x)) = f := by
      funext x
      refine funext (Fin.addCases (fun i => ?_) (fun j => ?_))
      · rw [Fin.append_left]
        rfl
      · rw [Fin.append_right]
        fin_cases j
        rfl
    obtain ⟨hu, hv⟩ := (exercise_2_2_6 hd u v).mpr (by rwa [he])
    have hleft := ih u hu (fun i => a (Fin.castSucc i))
    have hright := corollary_2_1_7_b hd (example_1_1_6 _) example_1_1_4 hv
      (coordinatePower 0 (a (Fin.last k)))
    simp_rw [Fin.prod_univ_castSucc]
    exact (corollary_2_2_3_b hd hleft hright 1).2.2.1

def polynomial {k : ℕ} (I : Finset (Fin k → ℕ)) (c : I → ℝ) (z : Coordinates k) :=
  ∑ i : I, c i * ∏ j, z j ^ i.val j

theorem exercise_2_2_7 {k : ℕ} (_hk : 1 ≤ k) (I : Finset (Fin k → ℕ)) (c : I → ℝ) :
    ContinuousIn euclideanDistance RealDistance (polynomial I c) := by
  apply sumContinuous (example_1_1_6 k)
  intro i
  have hh := monomialContinuous (example_1_1_6 k) k id
    (fun _ ε hε => ⟨ε, hε, fun _ h => h⟩) i.val
  exact (corollary_2_2_3_b (example_1_1_6 k) hh hh (c i)).2.2.2.2.2.1

abbrev MultivariatePolynomialContinuous := @exercise_2_2_7

theorem p042_l35 :
    ∃ (I : Finset (Fin 3 → ℕ)) (c : I → ℝ), ∀ z : Coordinates 3,
      polynomial I c z = 3 * z 0 ^ 3 * z 1 * z 2 ^ 2 - z 1 * z 2 ^ 2 + z 0 + 5 := by
  let I : Finset (Fin 3 → ℕ) := {![3,1,2], ![0,1,2], ![1,0,0], ![0,0,0]}
  let c : (Fin 3 → ℕ) → ℝ := fun i =>
    if i 0 = 3 then 3 else if i 1 = 1 then -1 else if i 0 = 1 then 1 else 5
  refine ⟨I, fun i => c i.val, fun z => ?_⟩
  have he : polynomial I (fun i => c i.val) z =
      ∑ i ∈ I, c i * ∏ j, z j ^ i j :=
    Finset.sum_attach I (fun i => c i * ∏ j, z j ^ i j)
  rw [he]
  have h₁ : ![3,1,2] ∉ ({![0,1,2], ![1,0,0], ![0,0,0]} : Finset (Fin 3 → ℕ)) := by decide
  have h₂ : ![0,1,2] ∉ ({![1,0,0], ![0,0,0]} : Finset (Fin 3 → ℕ)) := by decide
  have h₃ : ![1,0,0] ∉ ({![0,0,0]} : Finset (Fin 3 → ℕ)) := by decide
  unfold I
  rw [sum_insert h₁, sum_insert h₂, sum_insert h₃, sum_singleton]
  norm_num [c, Fin.prod_univ_succ]
  ring

abbrev ThreeVariablePolynomialExample := p042_l35

end

end Tao.Analysis2.Chapter02

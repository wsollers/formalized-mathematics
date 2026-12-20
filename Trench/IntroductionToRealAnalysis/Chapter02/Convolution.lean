import Trench.IntroductionToRealAnalysis.Chapter01.Applications
import Trench.IntroductionToRealAnalysis.Chapter02.Corners

/-! §2.3 and §2.5. Differentiate the normalized convolution. The two
boundary terms have weight zero on opposite ends of the next row. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Finset Filter Topology
variable {f g : ℝ → ℝ} {a : ℝ} {k n : ℕ}

def convolution (f g : ℝ → ℝ) (k : ℕ) (x : ℝ) :=
  ∑ i ∈ range (k+1), jet f x i * jet g x (k-i)

theorem jetStep (h : p082_l40 (k+1) f a) :
    HasDerivAt (fun x => jet f x k) ((↑k+1)*jet f a (k+1)) a := by
  apply (h.2.hasDerivAt.div_const (k.factorial:ℝ)).congr_deriv
  unfold jet; rw [iteratedDeriv_succ,Nat.factorial_succ]
  push_cast; field_simp

theorem convolutionStep (u : p082_l40 (n+1) f a) (v : p082_l40 (n+1) g a) :
    HasDerivAt (convolution f g n) ((↑n+1)*convolution f g (n+1) a) a := by
  let p := fun i => jet f a i * jet g a (n+1-i)
  let l := fun i : ℕ => (i:ℝ) * p i
  let r := fun i : ℕ => ((n:ℝ)+1-i) * p i
  have term (i) (hi : i ∈ range (n+1)) : HasDerivAt
      (fun y => jet f y i * jet g y (n-i)) (l (i+1)+r i) a := by
    have m := mem_range.mp hi
    apply ((jetStep (orderDown u (show i+1 ≤ n+1 by omega))).fun_mul
      (jetStep (orderDown v (show n-i+1 ≤ n+1 by omega)))).congr_deriv
    simp only [l,r,p,show n+1-(i+1) = n-i by omega,show n+1-i = n-i+1 by omega]
    rw [Nat.cast_sub (by omega : i ≤ n)]
    push_cast; ring
  apply (HasDerivAt.fun_sum term).congr_deriv
  rw [sum_add_distrib]
  have s : (∑ i ∈ range (n+1), l (i+1)) = ∑ i ∈ range (n+2), l i := by
    rw [sum_range_succ' l (n+1)]; simp [l]
  have t : (∑ i ∈ range (n+1), r i) = ∑ i ∈ range (n+2), r i := by
    rw [sum_range_succ r (n+1)]; simp [r]
  rw [s,t,← sum_add_distrib,convolution,mul_sum]
  exact sum_congr rfl fun i _ => by unfold l r p; ring

theorem productJet (u : p082_l40 n f a) (v : p082_l40 n g a) :
    p082_l40 n (f*g) a ∧ jet (f*g) a n = convolution f g n a := by
  induction n generalizing a with
  | zero => exact ⟨trivial,by simp [jet,convolution]⟩
  | succ n ih =>
    have near := u.1.and v.1
    have eq : iteratedDeriv n (f*g) =ᶠ[𝓝 a] fun y => convolution f g n y * n.factorial := by
      filter_upwards [near] with y ⟨m,k⟩
      exact (div_eq_iff (by positivity : (n.factorial:ℝ) ≠ 0)).mp (ih m k).2
    have d := ((convolutionStep u v).mul_const (n.factorial:ℝ)).congr_of_eventuallyEq eq
    refine ⟨⟨near.mono fun _ p => (ih p.1 p.2).1,d.differentiableAt⟩,?_⟩
    unfold jet; rw [iteratedDeriv_succ,d.deriv,Nat.factorial_succ]
    push_cast; field_simp

-- @95:7-19 LeibnizAtOnePoint
theorem exercise_2_3_12 (u : p082_l40 n f a) (v : p082_l40 n g a) :
    p082_l40 n (f*g) a ∧ iteratedDeriv n (f*g) a =
      ∑ i ∈ range (n+1), (n.choose i : ℝ)*iteratedDeriv i f a*iteratedDeriv (n-i) g a := by
  obtain ⟨w,h⟩ := productJet u v
  refine ⟨w,?_⟩
  change iteratedDeriv n (f*g) a / (n.factorial:ℝ) = _ at h
  rw [(div_eq_iff (by positivity : (n.factorial:ℝ) ≠ 0)).mp h,convolution,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(Chapter01.exercise_1_2_19_a n i (Nat.le_of_lt_succ (mem_range.mp hi))).2]
  unfold jet; field_simp

-- @118:27-30 TruncatedProductCoefficients
theorem exercise_2_5_10_a (u : p082_l40 n f a) (v : p082_l40 n g a) :
    p108_l19 (f*g) n a = p107_l35 (fun k => convolution f g k a) n a := by
  rw [(p108_l27 ..).1]
  funext x
  refine sum_congr rfl fun i hi => ?_
  have k := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [(productJet (orderDown u k) (orderDown v k)).2]

theorem reciprocalPoint (u : p082_l40 n f a) (m : f a ≠ 0) :
    p082_l40 n (fun x => (f x)⁻¹) a := by
  induction n generalizing a f with
  | zero => trivial
  | succ n ih =>
    let g := fun x => (f x)⁻¹
    have h := pointFirst u
    have near := u.1.and (h.continuousAt.eventually (isOpen_ne.mem_nhds m))
    refine ⟨near.mono fun _ q => ih q.1 q.2,?_⟩
    cases n with
    | zero => simpa using! h.inv m
    | succ n =>
      have w := ih u.1.self_of_nhds m
      have t := (productJet (pointShift u) (productJet w w).1).1
      have e : deriv g =ᶠ[𝓝 a] fun x => -((deriv f * (g*g)) x) := by
        filter_upwards [near] with x ⟨q,k⟩
        unfold g
        change deriv f⁻¹ x = _
        rw [((pointFirst q).hasDerivAt.inv k).deriv]
        simp only [Pi.mul_apply]; field_simp
      have eq (j : ℕ) : iteratedDeriv j (deriv g) =ᶠ[𝓝 a]
          fun x => (-1:ℝ)*iteratedDeriv j (deriv f * (g*g)) x := by
        induction j with
        | zero => simpa using e
        | succ j step =>
          rw [iteratedDeriv_succ,iteratedDeriv_succ,← deriv_const_mul_field']
          exact step.deriv
      rw [iteratedDeriv_succ']
      exact (t.2.const_mul (-1)).congr_of_eventuallyEq (eq n)

-- @119:11-13 ReciprocalPreservesPointOrder
abbrev p119_l11 := @reciprocalPoint

-- @119:14-19 MissingConstantInGeometricSum
theorem exercise_2_5_12_a_counterexample (n : ℕ) (u : ℝ → ℝ) (h : u a = 1) :
    (∑ i ∈ range n, (1-u a)^(i+1)) ≠ (u a)⁻¹ := by simp [h]

-- @119:31-43 RecursiveReciprocalCoefficients
theorem exercise_2_5_12_c (u : p082_l40 n f a) (h : f a = 1) :
    let g := fun x => (f x)⁻¹
    jet g a 0 = 1 ∧ ∀ k < n, jet g a (k+1) =
      -(∑ j ∈ range (k+1), jet f a (j+1)*jet g a (k-j)) := by
  intro g
  refine ⟨by simp [jet,g,h],fun k hk => ?_⟩
  have w := orderDown u hk
  have m : f a ≠ 0 := by simp [h]
  have eq : f*g =ᶠ[𝓝 a] fun _ => (1:ℝ) :=
    ((pointFirst w).continuousAt.eventually (isOpen_ne.mem_nhds m)).mono
      fun _ p => mul_inv_cancel₀ p
  have z (i : ℕ) : iteratedDeriv (i+1) (f*g) =ᶠ[𝓝 a] fun _ => 0 := by
    induction i with
    | zero => simpa using eq.deriv
    | succ j ih =>
      rw [iteratedDeriv_succ]
      simpa using ih.deriv
  have t : (0:ℝ) = convolution f g (k+1) a := by
    rw [← (productJet w (reciprocalPoint w m)).2]
    change 0 = iteratedDeriv (k+1) (f*g) a / _
    rw [(z k).self_of_nhds, zero_div]
  rw [convolution,sum_range_succ',Nat.sub_zero,show jet f a 0 = 1 by simp [jet,h],one_mul] at t
  simp only [Nat.add_sub_add_right] at t
  linarith

abbrev LeibnizAtOnePoint := @exercise_2_3_12
abbrev TruncatedProductCoefficients := @exercise_2_5_10_a
abbrev ReciprocalPreservesPointOrder := @p119_l11
abbrev MissingConstantInGeometricSum := @exercise_2_5_12_a_counterexample
abbrev RecursiveReciprocalCoefficients := @exercise_2_5_12_c

end
end Trench.IntroductionToRealAnalysis.Chapter02

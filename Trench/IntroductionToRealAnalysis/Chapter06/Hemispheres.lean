import Trench.IntroductionToRealAnalysis.Chapter06.GraphData
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Metric Filter Real Matrix
open scoped Topology
open Chapter05 (E ray)
open Lebl.BasicAnalysis2.Chapter08 (normSquarePlane axis)

def upper (z : E 2) := √(1-‖z‖^2)

theorem p428_l86 (z : E 2) (u : ℝ) :
    1-z 0^2-z 1^2-u^2 = 0 ↔ ‖z‖ ≤ 1 ∧ (u = upper z ∨ u = -upper z) := by
  have e := normSquarePlane z
  constructor
  · intro h
    have a : 0 ≤ 1-‖z‖^2 := by nlinarith
    refine ⟨by nlinarith,eq_or_eq_neg_of_sq_eq_sq _ _ ?_⟩
    rw [upper,sq_sqrt a]; linarith
  · rintro ⟨h,rfl|rfl⟩ <;> unfold upper <;>
      nlinarith [sq_sqrt (show 0 ≤ 1-‖z‖^2 by nlinarith [norm_nonneg z])]

lemma insideHeight {z : E 2} (h : z ∈ ball (0:E 2) 1) : 0 < upper z := by
  rw [mem_ball,dist_zero_right] at h
  exact sqrt_pos.mpr (by nlinarith [norm_nonneg z])

theorem p429_l06 :
    ∃ f : ℕ → E 2 → ℝ, (∀ k, ∀ z ∈ closedBall (0:E 2) 1,
      1-z 0^2-z 1^2-f k z^2 = 0) ∧
      ∀ i j, Set.EqOn (f i) (f j) (closedBall 0 1) → i = j := by
  let a := fun k : ℕ => 1/((k:ℝ)+2)
  let z := fun k => (!₂[a k,0] : E 2)
  let f := fun k y => if y = z k then -upper y else upper y
  have m (k) : z k ∈ ball (0:E 2) 1 := by
    rw [mem_ball,dist_zero_right]
    have p : 0 < a k := by unfold a; positivity
    have q : a k < 1 := (div_lt_one (by positivity : 0 < (k:ℝ)+2)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have e := normSquarePlane (z k)
    simp [z] at e
    change ‖(!₂[a k,0] : E 2)‖ < 1
    nlinarith
  refine ⟨f,fun k y h => (p428_l86 y _).mpr ⟨by simpa [mem_closedBall] using h,?_⟩,?_⟩
  · unfold f; split <;> simp
  · intro i j h
    by_contra ne
    have w : z i ≠ z j := by
      intro e; apply ne
      simpa [z,a] using congrArg (fun v : E 2 => v 0) e
    have e := h (ball_subset_closedBall (m i))
    simp only [f,if_pos rfl,if_neg w] at e
    linarith [insideHeight (m i)]

theorem p429_l13 {f : E 2 → ℝ} (c : ContinuousOn f (closedBall 0 1))
    (h : ∀ z ∈ closedBall (0:E 2) 1, 1-z 0^2-z 1^2-f z^2 = 0) :
    EqOn f upper (closedBall 0 1) ∨ EqOn f (fun z => -upper z) (closedBall 0 1) := by
  have e (z) (m : z ∈ closedBall (0:E 2) 1) := ((p428_l86 z (f z)).mp (h z m)).2
  have w (x) (m : x ∈ closedBall (0:E 2) 1) (n : f x ≠ 0) : x ∈ ball (0:E 2) 1 := by
    rw [mem_ball,dist_zero_right]
    nlinarith [sq_pos_of_ne_zero n,h x m,normSquarePlane x]
  have nz (x) (m : x ∈ ball (0:E 2) 1) : f x ≠ 0 := by
    rcases e x (ball_subset_closedBall m) with t|t <;> linarith [insideHeight m]
  have same (x y) (m : x ∈ ball (0:E 2) 1) (n : y ∈ ball (0:E 2) 1)
      (a : f x ≤ 0) (b : 0 ≤ f y) : False := by
    obtain ⟨u,p,t⟩ := (convex_ball (0:E 2) (1:ℝ)).isPreconnected.intermediate_value
      m n (c.mono ball_subset_closedBall) (show (0:ℝ) ∈ Icc (f x) (f y) from ⟨a,b⟩)
    exact nz u p t
  have o : (0:E 2) ∈ ball (0:E 2) 1 := mem_ball_self one_pos
  rcases le_total 0 (f 0) with a|a
  · left; intro z m
    rcases e z m with t|t; exact t
    have p : 0 ≤ upper z := sqrt_nonneg _
    by_cases q : f z = 0; linarith
    exact (same z 0 (w z m q) o (by linarith) a).elim
  · right; intro z m
    rcases e z m with t|t
    · have p : 0 ≤ upper z := sqrt_nonneg _
      by_cases q : f z = 0; linarith
      exact (same 0 z o (w z m q) a (by linarith)).elim
    · exact t

theorem p429_l22 {f : E 2 → ℝ} (c : ContinuousOn f (closedBall 0 1))
    (h : ∀ z ∈ closedBall (0:E 2) 1, 1-z 0^2-z 1^2-f z^2 = 0)
    (p : f !₂[1/√3,1/√3] = 1/√3) : EqOn f upper (closedBall 0 1) := by
  rcases p429_l13 c h with r|r; exact r
  have m : (!₂[1/√3,1/√3] : E 2) ∈ closedBall 0 1 := by
    rw [mem_closedBall,dist_zero_right]
    have a := normSquarePlane !₂[1/√3,1/√3]
    norm_num [div_pow,sq_sqrt] at a ⊢; nlinarith
  have t := r m
  change f _ = -upper _ at t
  rw [p] at t
  have q : 0 ≤ upper !₂[1/√3,1/√3] := sqrt_nonneg _
  linarith [show (0:ℝ) < 1/√3 by positivity]

theorem example_6_4_1 :
    upper !₂[1/2,-1/2] = 1/√2 ∧ ∀ z ∈ ball (0:E 2) 1,
      1-z 0^2-z 1^2-upper z^2 = 0 ∧
      HasFDerivAt (fun y => (!₂[upper y] : E 1)) (act !![-z 0/upper z,-z 1/upper z]) z := by
  constructor
  · rw [upper,normSquarePlane]
    calc
      _ = √((1:ℝ)/2) := by congr 1; norm_num
      _ = _ := by rw [sqrt_div (by norm_num),sqrt_one]
  intro z m
  have p := insideHeight m
  have q : 0 < 1-‖z‖^2 := sqrt_pos.mp p
  refine ⟨(p428_l86 _ _).mpr ⟨by nlinarith,.inl rfl⟩,?_⟩
  have a : upper = fun x : E 2 => √(1-(x 0^2+x 1^2)) := by
    funext y; rw [upper,normSquarePlane]
  rw [normSquarePlane] at q
  apply byRows
  · rw [a,differentiableAt_piLp]; intro i; fin_cases i; simp; fun_prop (disch := exact q.ne')
  intro i j
  have r := ray z (axis j)
  have d := ((((r 0).pow 2).add ((r 1).pow 2)).const_sub 1).sqrt (by simpa using q.ne')
  change HasDerivAt (fun t : ℝ => (!₂[upper (z+t • axis j)] : E 1) i) _ 0
  rw [a]; fin_cases i
  convert d using 1 <;> fin_cases j <;> norm_num [axis,EuclideanSpace.single_apply] <;> ring

abbrev SphereFibersIncludingTheEquator := @p428_l86 -- 428:86-429:13
abbrev InfinitelyManyUnrestrictedSphereSelections := @p429_l06 -- 429:6-13
abbrev ContinuousSphereSheetSelectedAtOneInteriorPoint := @p429_l13 -- 429:13-37
abbrev PositiveDiagonalDeterminesTheUpperSheet := @p429_l22 -- 429:22-37
abbrev UpperHemisphereAndItsTwoSlopes := @example_6_4_1 -- 433:36-73

end Trench.IntroductionToRealAnalysis.Chapter06

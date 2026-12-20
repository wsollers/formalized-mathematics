import Trench.IntroductionToRealAnalysis.Chapter05.Convergence
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Metric Real
open scoped ENNReal RealInnerProductSpace

def radii {n : ℕ} (x : E n) (S : Set (E n)) := {r : ℝ | 0 < r ∧ ball x r ⊆ S}
def tri : Set (E 2) := {p | 2 ≤ p 0 ∧ p 1 ≤ p 0 ∧ 2*p 0-4 ≤ p 1}

theorem boundCoord {n : ℕ} (p : E n) (i : Fin n) : |p i| ≤ ‖p‖ :=
  PiLp.norm_apply_le p i

private theorem sharp {n : ℕ} {x : E n} {S : Set (E n)} {r : ℝ} (hr : 0 < r)
    (inside : ball x r ⊆ S) (u : E n) (hu : 0 < ‖u‖)
    (out : ∀ t : ℝ, r < t*‖u‖ → x+t • u ∉ S) : IsGreatest (radii x S) r := by
  refine ⟨⟨hr,inside⟩,fun s h => le_of_not_gt fun e => ?_⟩
  let t := (r+s)/2/‖u‖
  have q : t * ‖u‖ = (r+s)/2 := div_mul_cancel₀ _ hu.ne'
  have p : 0 < t := by unfold t; have := h.1; positivity
  apply out t (by linarith)
  apply h.2; rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos p]; linarith

theorem exercise_5_1_10_a :
    IsGreatest (radii (!₂[1,2,-1,3] : E 4) (ball !₂[0,3,-2,2] 7)) 5 := by
  let a : E 4 := !₂[1,2,-1,3]
  let b : E 4 := !₂[0,3,-2,2]
  have d : ‖a-b‖ = 2 := lengthOfSquare (by norm_num) (by norm_num [a,b,Fin.sum_univ_succ])
  apply sharp (by norm_num) _ (a-b) (by rw [d]; norm_num)
  · intro t ht; rw [d] at ht
    change ¬dist (a+t • (a-b)) b < 7
    rw [dist_eq_norm,show a+t • (a-b)-b = (1+t) • (a-b) by module,norm_smul,d,
      Real.norm_eq_abs,abs_of_pos (by linarith)]; linarith
  · intro y h; change dist y a < 5 at h
    exact (dist_triangle y a b).trans_lt (by rw [dist_eq_norm a b,d]; linarith)

theorem exercise_5_1_10_b : IsGreatest
    (radii (!₂[1,2,-1,3] : E 4) {x | ∀ i, |x i| ≤ 5}) 2 := by
  let a : E 4 := !₂[1,2,-1,3]
  let u : E 4 := !₂[0,0,0,1]
  have d : ‖u‖ = 1 := lengthOfSquare (by norm_num) (by norm_num [u,Fin.sum_univ_succ])
  apply sharp (by norm_num) _ u (by rw [d]; norm_num)
  · intro t ht h; rw [d] at ht; have e := h 3
    change |3+t*1| ≤ 5 at e; linarith [(abs_le.mp e).2]
  · intro y h i; rw [mem_ball,dist_eq_norm] at h
    have e : |y i-a i| < 2 := (boundCoord (y-a) i).trans_lt h
    have g : |a i| ≤ 3 := by fin_cases i <;> norm_num [a]
    rw [abs_lt] at e; rw [abs_le] at g ⊢; constructor <;> linarith

theorem exercise_5_1_10_c : IsGreatest (radii (!₂[3,5/2] : E 2) tri) (1/(2*√5)) := by
  let a : E 2 := !₂[3,5/2]
  let u : E 2 := !₂[2,-1]
  have d : ‖u‖ = √5 := lengthOfSquare (by positivity) (by norm_num [u,Fin.sum_univ_succ,Real.sq_sqrt])
  have sq := sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have r : 1/(2*√5) = √5/10 := by field_simp; nlinarith
  rw [r]
  apply sharp (by positivity) _ u (by rw [d]; positivity)
  · intro t ht h; rw [d] at ht
    have hh : 2*(3+t*2)-4 ≤ 5/2+t*(-1) := h.2.2
    nlinarith [mul_le_mul_of_nonneg_right hh (sqrt_nonneg 5)]
  · intro p h; rw [mem_ball,dist_eq_norm] at h
    have b : √5/10 < 1/4 := by nlinarith
    have i : |p 0-3| < 1/4 := (boundCoord (p-a) 0).trans_lt (h.trans b)
    have j : |p 1-5/2| < 1/4 := (boundCoord (p-a) 1).trans_lt (h.trans b)
    have k := (real_inner_le_norm u (p-a)).trans (mul_le_mul_of_nonneg_left h.le (norm_nonneg _))
    rw [d,definition_5_1_4] at k
    norm_num [Fin.sum_univ_succ,u,a] at k
    rw [abs_lt] at i j; exact ⟨by linarith,by linarith,by nlinarith⟩

private theorem diamByPair {n : ℕ} {S : Set (E n)} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖^2 ≤ r^2)
    (x y : E n) (hx : x ∈ S) (hy : y ∈ S) (d : ‖x-y‖^2 = r^2) :
    ediam S = ENNReal.ofReal r := by
  apply le_antisymm
  · apply ediam_le_of_forall_dist_le; intro u hu v hv; rw [dist_eq_norm]
    nlinarith [h u hu v hv]
  · have e := edist_le_ediam_of_mem hx hy
    rwa [edist_dist,dist_eq_norm,show ‖x-y‖ = r by nlinarith [norm_nonneg (x-y)]] at e

private theorem deltaSq {x y a r : ℝ} (h : |x-a| ≤ r) (k : |y-a| ≤ r) :
    (x-y)^2 ≤ (2*r)^2 := by
  rw [abs_le] at h k
  nlinarith [mul_nonneg (show 0 ≤ 2*r-(x-y) by linarith) (show 0 ≤ 2*r+(x-y) by linarith)]

theorem exercise_5_1_19_a_corrected : ediam {x : E 3 | |x 0| ≤ 2 ∧ |x 1| ≤ 1 ∧ |x 2-2| ≤ 2}
    = ENNReal.ofReal 6 := by
  refine diamByPair (by norm_num) ?_ !₂[-2,-1,0] !₂[2,1,4]
    (by norm_num; change |(0:ℝ)-2| ≤ 2; norm_num) (by norm_num; change |(4:ℝ)-2| ≤ 2; norm_num)
    (by norm_num [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ])
  rintro x ⟨a,b,c⟩ y ⟨d,e,f⟩
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,PiLp.sub_apply]
  norm_num
  nlinarith [deltaSq (a := 0) (by simpa using a : |x 0-0| ≤ 2) (by simpa using d : |y 0-0| ≤ 2),
    deltaSq (by simpa using b : |x 1-0| ≤ 1) (by simpa using e : |y 1-0| ≤ 1),deltaSq c f]

theorem p310_l83 : ediam {x : E 3 | |x 0| ≤ 2 ∧ |x 1| ≤ 1 ∧ x 2 = x 0}
    = ENNReal.ofReal 6 := by
  refine diamByPair (by norm_num) ?_ !₂[-2,-1,-2] !₂[2,1,2] (by norm_num; rfl) (by norm_num; rfl)
    (by norm_num [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ])
  rintro x ⟨a,b,c⟩ y ⟨d,e,f⟩
  norm_num [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,c,f]
  nlinarith [deltaSq (by simpa using a : |x 0-0| ≤ 2) (by simpa using d : |y 0-0| ≤ 2),
    deltaSq (by simpa using b : |x 1-0| ≤ 1) (by simpa using e : |y 1-0| ≤ 1)]

theorem exercise_5_1_19_b : ediam {p : E 2 | (p 0-1)^2/9 + (p 1-2)^2/4 = 1}
    = ENNReal.ofReal 6 := by
  refine diamByPair (by norm_num) ?_ !₂[-2,2] !₂[4,2] (by norm_num) (by norm_num)
    (by norm_num [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ])
  intro x hx y hy; simp only [mem_setOf_eq] at hx hy
  norm_num [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  nlinarith [sq_nonneg (x 0 + y 0 - 2),sq_nonneg (x 1+y 1-4),
    sq_nonneg (x 1-2),sq_nonneg (y 1-2)]

theorem exercise_5_1_19_c : ediam tri = ENNReal.ofReal (2*√5) := by
  refine diamByPair (by positivity) ?_ !₂[2,0] !₂[4,4] (by norm_num [tri]) (by norm_num [tri])
    (by norm_num [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,mul_pow,Real.sq_sqrt])
  rintro x ⟨a,b,c⟩ y ⟨d,e,f⟩
  norm_num [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,mul_pow,Real.sq_sqrt]
  nlinarith [deltaSq (by rw [abs_le]; constructor <;> linarith : |x 0-3| ≤ 1)
    (by rw [abs_le]; constructor <;> linarith : |y 0-3| ≤ 1),
    deltaSq (by rw [abs_le]; constructor <;> linarith : |x 1-2| ≤ 2)
    (by rw [abs_le]; constructor <;> linarith : |y 1-2| ≤ 2)]

theorem exercise_5_1_19_d (n : ℕ) {L : ℝ} (p : 0 ≤ L) :
    ediam {x : E n | ∀ i, |x i| ≤ L} = ENNReal.ofReal (2*L*√(n:ℝ)) := by
  refine diamByPair (by positivity) ?_ (WithLp.toLp 2 fun _ => L) (WithLp.toLp 2 fun _ => -L)
    (fun _ => (abs_of_nonneg p).le) (fun _ => by simp [abs_of_nonneg p]) ?_
  · intro x hx y hy
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin n, (2*L)^2 := Finset.sum_le_sum fun i _ =>
        deltaSq (by simpa using hx i : |x i-0| ≤ L) (by simpa using hy i : |y i-0| ≤ L)
      _ = _ := by simp [mul_pow,Real.sq_sqrt]; ring
  · simp [EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt]; ring

theorem p310_l98 (n : ℕ) [NeZero n] {L : ℝ} (p : L < 0) :
    {x : E n | ∀ i, |x i| ≤ L} = ∅ := by
  exact eq_empty_of_forall_notMem fun x h => p.not_ge ((abs_nonneg (x 0)).trans (h 0))

theorem exercise_5_1_19_e : ediam {x : E 3 | x 0 ≠ 0 ∧ |x 1| ≤ 1 ∧ x 2 > 2} = ⊤ := by
  apply ediam_of_unbounded; intro h
  obtain ⟨C,b⟩ := h.exists_norm_le
  have k := (boundCoord (!₂[1,0,|C|+3] : E 3) 2).trans
    (b _ ⟨one_ne_zero,by norm_num,by change |C|+3 > 2; linarith [abs_nonneg C]⟩)
  change abs (|C|+3) ≤ C at k; linarith [le_abs_self (|C|+3),le_abs_self C]

abbrev EccentricBallRadius := @exercise_5_1_10_a -- 310:10-11
abbrev BoxInscribedRadius := @exercise_5_1_10_b -- 310:12-14
abbrev TriangleInscribedRadius := @exercise_5_1_10_c -- 310:15-17
abbrev BoxWithFreeThirdCoordinate := @exercise_5_1_19_a_corrected -- 310:81-83
abbrev DiameterWithRepeatedCoordinate := @p310_l83 -- 310:81-83
abbrev MajorAxisDiameter := @exercise_5_1_19_b -- 310:84-93
abbrev LongTriangleDiagonal := @exercise_5_1_19_c -- 310:94-95
abbrev CubeDiameter := @exercise_5_1_19_d -- 310:96-98
abbrev EmptyCubeAtNegativeBound := @p310_l98 -- 310:96-98
abbrev InfiniteDiameterSlab := @exercise_5_1_19_e -- 310:99-101

end Trench.IntroductionToRealAnalysis.Chapter05

import Trench.IntroductionToRealAnalysis.Chapter05.Taylor

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Metric Real Asymptotics
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial Mixed IteratedPartial alongLine)
variable {n : ℕ} {f : E n → ℝ} {x : E n} {i j : Fin n}

theorem sideMean {g d : ℝ → ℝ}
    (h : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt g (d r) r) :
    ∃ r ∈ Ioo (0:ℝ) 1, g 1-g 0 = d r := by
  obtain ⟨r,hr,e⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  exact ⟨r,hr,by simpa using e.symm⟩

theorem exercise_5_3_17 {f : E 2 → ℝ} {x : E 2}
    (h : ∀ᶠ y in 𝓝 x, HasPartial f (part f y 0) y 0)
    (c : ContinuousAt (slice f 0) x) (d : HasPartial f (part f x 1) x 1) :
    HasFDerivAt f (p335_l10 (part f x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε e
  obtain ⟨δ,hδ,b⟩ := Metric.mem_nhds_iff.mp (h.and
    (c.tendsto.eventually (ball_mem_nhds _ (half_pos e))))
  have w := (isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp
    (show HasDerivAt (fun t : ℝ => f (x+t • axis 1)) (part f x 1) 0 from d).hasFDerivAt)) (half_pos e)
  have a : Tendsto (fun v : E 2 => v 1) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun v : E 2 => v 1) by fun_prop).tendsto 0
  filter_upwards [a.eventually w,ball_mem_nhds 0 (half_pos hδ)] with v hv l
  let z := x+v 1 • axis 1
  let p := fun t : ℝ => z+t • (v 0 • axis 0)
  have r (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : p t ∈ ball x δ := by
    unfold p z
    rw [mem_ball,dist_eq_norm,add_assoc,add_sub_cancel_left]
    apply lt_of_le_of_lt (norm_add_le ..)
    rw [mem_ball,dist_zero_right] at l
    simp [axis,norm_smul,abs_of_nonneg ht.1]
    linarith [boundCoord v 0,boundCoord v 1,mul_le_of_le_one_left (abs_nonneg (v 0)) ht.2]
  obtain ⟨t,ht,q⟩ := sideMean (g := fun t => f (p t)) (d := fun t => v 0*part f (p t) 0)
    (fun t ht => alongLine ((b (r t ht)).1.smul (v 0)))
  have u : p 1 = x+v := by ext i; fin_cases i <;> simp [p,z,axis,EuclideanSpace.single_apply]
  rw [u,show p 0 = z by simp [p]] at q
  have s := (b (r t (Ioo_subset_Icc_self ht))).2
  unfold slice at s
  rw [Real.dist_eq] at s
  have k := mul_le_mul (boundCoord v 0) s.le (abs_nonneg _) (norm_nonneg _)
  rw [← abs_mul,abs_le] at k
  simp [Real.norm_eq_abs,abs_le] at hv
  rw [Real.norm_eq_abs,abs_le,form_eval,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Fin.succ_zero_eq_one,add_zero]
  unfold z at q
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left (boundCoord v 1) e.le]

def square (f : E n → ℝ) (x : E n) (i j : Fin n) (t : ℝ) :=
  f (x+t • axis i+t • axis j)-f (x+t • axis i)-f (x+t • axis j)+f x

def nearby (f : E n → ℝ) (x : E n) (i : Fin n) :=
  ∀ᶠ z in 𝓝 x, HasPartial f (part f z i) z i

theorem closeCorner (x : E n) (i j : Fin n) (t u : ℝ) (hu : u ∈ Icc (0:ℝ) 1)
    (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    ‖x+v • (t • axis j)+u • (t • axis i)-x‖ ≤ 2*|t| := by
  rw [add_assoc,add_sub_cancel_left]
  apply le_trans (norm_add_le ..)
  simp [norm_smul,axis,abs_of_nonneg hu.1,abs_of_nonneg hv.1]
  linarith [mul_le_of_le_one_left (abs_nonneg t) hu.2,mul_le_of_le_one_left (abs_nonneg t) hv.2]

theorem exercise_5_3_21_a_corrected (b : nearby f x i) (d : DifferentiableAt ℝ (slice f i) x)
    (j : Fin n) :
    (∀ᶠ t : ℝ in 𝓝[≠] 0, ∃ u ∈ Ioo (0:ℝ) 1, square f x i j t =
      t*(part f (x+t • axis j+u • (t • axis i)) i-part f (x+u • (t • axis i)) i)) ∧
    Tendsto (fun t => square f x i j t/t^2) (𝓝[≠] 0) (𝓝 (Mixed f j i x)) := by
  obtain ⟨δ,hδ,p⟩ := Metric.mem_nhds_iff.mp b
  have a : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∃ u ∈ Ioo (0:ℝ) 1, square f x i j t =
      t*(part f (x+t • axis j+u • (t • axis i)) i-part f (x+u • (t • axis i)) i) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 (half_pos hδ))] with t ht
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
    have l (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
        HasDerivAt (fun r : ℝ => f (x+v • (t • axis j)+r • (t • axis i)))
          (t*part f (x+v • (t • axis j)+u • (t • axis i)) i) u :=
      alongLine ((p (by rw [mem_ball,dist_eq_norm]; linarith [closeCorner x i j t u hu v hv])).smul t)
    obtain ⟨u,hu,e⟩ := sideMean (fun u hu => (l 1 (by simp) u hu).sub (l 0 (by simp) u hu))
    refine ⟨u,hu,?_⟩
    simp only [Pi.sub_apply,one_smul,zero_smul,add_zero] at e
    rw [square,add_right_comm x (t • axis i)]; linarith
  refine ⟨a,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨ρ,hρ,w⟩ := Metric.mem_nhds_iff.mp
    ((isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp d.hasFDerivAt)) (show 0 < ε/5 by positivity))
  filter_upwards [a,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0:ℝ) (half_pos hρ))] with t r ht l
  obtain ⟨u,hu,g⟩ := r
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at l
  let L := fderiv ℝ (slice f i) x
  have m : Mixed f j i x = L (axis j) := (d.hasFDerivAt.hasLineDerivAt (axis j)).lineDeriv
  have q (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      |part f (x+v • (t • axis j)+u • (t • axis i)) i-part f x i-
        (v*(t*L (axis j))+u*(t*L (axis i)))| ≤ ε/5*(2*|t|) := by
    have h := closeCorner x i j t u (Ioo_subset_Icc_self hu) v hv
    have r := (w (show x+v • (t • axis j)+u • (t • axis i) ∈ ball x ρ from
      by rw [mem_ball,dist_eq_norm]; linarith)).trans (mul_le_mul_of_nonneg_left h (by positivity))
    simpa [L,slice,add_assoc,map_add,map_smul,smul_eq_mul,Real.norm_eq_abs] using r
  have r := q 1 (by simp); have s := q 0 (by simp)
  simp only [abs_le,one_smul,one_mul,zero_smul,zero_mul,add_zero,zero_add] at r s
  have h : t ≠ 0 := ht
  rw [Real.dist_eq,g,m,show ∀ a b : ℝ, t*a/t^2-b = (a-t*b)/t from
    fun a b => by field_simp <;> ring,abs_div,div_lt_iff₀ (abs_pos.mpr h),abs_lt]
  constructor <;> linarith [mul_pos e (abs_pos.mpr h)]

theorem exercise_5_3_21_b_corrected (b : nearby f x j) (d : DifferentiableAt ℝ (slice f j) x)
    (i : Fin n) :
    (∀ᶠ t : ℝ in 𝓝[≠] 0, ∃ u ∈ Ioo (0:ℝ) 1, square f x i j t =
      t*(part f (x+t • axis i+u • (t • axis j)) j-part f (x+u • (t • axis j)) j)) ∧
    Tendsto (fun t => square f x i j t/t^2) (𝓝[≠] 0) (𝓝 (Mixed f i j x)) := by
  have a : square f x i j = square f x j i := by
    funext t; rw [square,square,add_right_comm x (t • axis j)]; ring
  rw [a]; exact exercise_5_3_21_a_corrected b d i

theorem p348_l10 (b : nearby f x i) (d : DifferentiableAt ℝ (slice f i) x) (j : Fin n) :
    ∃ e : ℝ → ℝ, (∀ t, square f x i j t = t^2*Mixed f j i x+t*e t) ∧
      Tendsto (fun t => e t/t) (𝓝[≠] 0) (𝓝 0) := by
  refine ⟨fun t => t*(square f x i j t/t^2-Mixed f j i x),fun t => ?_,?_⟩
  · by_cases h : t = 0
    · simp [h,square]
    field_simp <;> ring
  have a := (exercise_5_3_21_a_corrected b d j).2.sub_const (Mixed f j i x)
  rw [sub_self] at a
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin] with t (h : t ≠ 0)
  field_simp

theorem exercise_5_3_21_c (p : nearby f x i) (q : nearby f x j)
    (a : DifferentiableAt ℝ (slice f i) x) (b : DifferentiableAt ℝ (slice f j) x) :
    Mixed f j i x = Mixed f i j x :=
  tendsto_nhds_unique (exercise_5_3_21_a_corrected p a j).2 (exercise_5_3_21_b_corrected q b i).2

abbrev exercise_5_3_22_a := @exercise_5_3_21_c

theorem reorderThrough {U : Set (E n)} (o : IsOpen U) {l r : List (Fin n)}
    (e : l.Perm r) (h : ∀ y ∈ U, through (l.length-1) f y) :
    EqOn (IteratedPartial f l) (IteratedPartial f r) U := by
  have congr (s : List (Fin n)) {a b : E n → ℝ} (k : EqOn a b U) :
      EqOn (IteratedPartial a s) (IteratedPartial b s) U := by
    induction s generalizing a b with
    | nil => exact k
    | cons i l ih =>
      apply ih; intro y hy
      exact (show a =ᶠ[𝓝 y] b from (eventually_mem_set.mpr (o.mem_nhds hy)).mono fun _ hz => k hz).lineDeriv_eq
  refine byOrder (fun a b => ∀ g : E n → ℝ, (∀ y ∈ U, through (a.length-1) g y) →
    EqOn (IteratedPartial g a) (IteratedPartial g b) U)
    (fun _ _ => fun _ _ => rfl) ?_ ?_
    (fun _ _ _ q a b g u => (a g u).trans (b g (q.length_eq ▸ u))) e f h
  · intro i l r s ih g u
    cases l with
    | nil => have t := s.length_eq; simp [eq_comm] at t; subst r; exact fun _ _ => rfl
    | cons j l => exact ih (slice g i) (fun y hy => (u y hy).2 i)
  · intro i j l f h
    apply congr l; intro y hy
    have k (z) (hz : z ∈ U) : through 1 f z := (h z hz).down (by simp)
    have p (i) : nearby f y i := (eventually_mem_set.mpr (o.mem_nhds hy)).mono fun z hz =>
      by
        have D := (k z hz).1.hasFDerivAt.hasLineDerivAt (axis i)
        rw [show part f z i = _ from D.lineDeriv]; exact D
    exact exercise_5_3_22_a (p j) (p i) ((k y hy).2 j) ((k y hy).2 i)

-- The earlier slices must exist, not be differentiable by assumption.
def differentiableLayer (U : Set (E n)) : ℕ → (E n → ℝ) → Prop
  | 0, g => ∀ y ∈ U, DifferentiableAt ℝ g y
  | k+1, g => ∀ i, (∀ y ∈ U, HasPartial g (part g y i) y i) ∧
      differentiableLayer U k (slice g i)

theorem completeTower {U : Set (E n)} (o : IsOpen U) {k : ℕ}
    (a : differentiableLayer U k f) (y : E n) (hy : y ∈ U) : through k f y := by
  induction k generalizing f with
  | zero => exact a y hy
  | succ k ih =>
    have t (i : Fin n) : through k (slice f i) y := ih (a i).2
    refine ⟨?_,t⟩
    have d : ∀ᶠ z in 𝓝 y, ∀ i, HasPartial f (part f z i) z i :=
      (eventually_mem_set.mpr (o.mem_nhds hy)).mono fun z hz i => (a i).1 z hz
    apply (theorem_5_3_10 d _).differentiableAt
    intro i
    exact (show DifferentiableAt ℝ (slice f i) y from
      (t i).down (Nat.zero_le k)).continuousAt

theorem exercise_5_3_22_b {U : Set (E n)} (o : IsOpen U) {l r : List (Fin n)}
    (e : l.Perm r) (h : differentiableLayer U (l.length-1) f) :
    EqOn (IteratedPartial f l) (IteratedPartial f r) U :=
  reorderThrough o e (completeTower o h)

abbrev OneContinuousPartialSufficesInThePlane := @exercise_5_3_17 -- 347:30-32
abbrev SquareMeanValueWithEqualSideLengths := @exercise_5_3_21_a_corrected -- 348:5-16
abbrev VerticalFirstDifferenceError := @exercise_5_3_21_b_corrected -- 348:17-32
abbrev ExplicitSquareErrorFactor := @p348_l10 -- 348:8-32
abbrev TwoSquareLimitsAgree := @exercise_5_3_21_c -- 348:33-34
abbrev CoordinateSquaresInAnyDimension := @exercise_5_3_22_a -- 348:36-38
abbrev AdjacentInterchangesWithoutTopOrderContinuity := @exercise_5_3_22_b -- 348:39-43

end Trench.IntroductionToRealAnalysis.Chapter05

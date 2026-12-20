import Lebl.BasicAnalysis2.Chapter08.Continuity
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Set Filter Metric
open scoped Topology ContDiff
variable {n : ℕ} {U : Set (E n)} {f : E n → ℝ}

def p060_l06 (f : E n → ℝ) (i j : Fin n) (x : E n) := part (fun y => part f y j) x i
abbrev Mixed := @p060_l06 -- 60:6-26 The right index is differentiated first, including the repeated-index case.
def p060_l27 (f : E n → ℝ) : List (Fin n) → E n → ℝ
  | [] => f
  | i :: rest => p060_l27 (fun x => part f x i) rest
abbrev IteratedPartial := @p060_l27 -- 60:27-47 Lists record differentiation in execution order, innermost index first.
def definition_8_6_1 (U : Set (E n)) : ℕ → (E n → ℝ) → Prop
  | 0, f => ContinuousOn f U
  | k+1, f => ∀ i, (∀ x ∈ U, HasPartial f (part f x i) x i) ∧
      definition_8_6_1 U k (fun x => part f x i)
abbrev CoordinateSmooth := @definition_8_6_1 -- 60:48-50 Require actual derivatives at each stage and continuity of the final functions.

theorem p060_l51 (hu : IsOpen U) (k : ℕ) :
    CoordinateSmooth U k f ↔ ContDiffOn ℝ k f U := by
  induction k generalizing f with
  | zero => simp [CoordinateSmooth,definition_8_6_1,contDiffOn_zero]
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hu,contDiffOn_clm_apply]
    constructor
    · intro h
      have c (i : Fin n) : ContDiffOn ℝ k (fun x => part f x i) U := ih.mp (h i).2
      have d := ((definition_8_4_5 hu).mp ((scalarCriterion hu).mpr
        (fun i => ⟨(h i).1,(c i).continuousOn⟩))).1
      refine ⟨d,by simp,fun v => ?_⟩
      have q : ContDiffOn ℝ k (fun x => ∑ i, v i • part f x i) U :=
        ContDiffOn.sum fun i _ => (contDiffOn_const (c := v i)).smul (c i)
      exact q.congr fun x hx => p040_l11 (d.differentiableAt (hu.mem_nhds hx)).hasFDerivAt v
    · rintro ⟨d,_,c⟩ i
      have e (x) (hx : x ∈ U) := (d.differentiableAt (hu.mem_nhds hx)).hasFDerivAt.hasLineDerivAt (axis i)
      exact ⟨fun x hx => by rw [part,(e x hx).lineDeriv]; exact e x hx,
        ih.mpr ((c (axis i)).congr fun x hx => (e x hx).lineDeriv)⟩
abbrev SmoothnessBridge := @p060_l51 -- 60:51-57 Lower-order continuity follows automatically; the recursive definition agrees with finite Fréchet regularity.

private theorem mean01 {g d : ℝ → ℝ} (h : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt g (d r) r) :
    ∃ r ∈ Ioo (0:ℝ) 1, g 1-g 0 = d r := by
  obtain ⟨r,hr,e⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
    (fun x hx => (h x hx).continuousAt.continuousWithinAt) (fun x hx => h x (Ioo_subset_Icc_self hx))
  exact ⟨r,hr,by simpa using e.symm⟩

def rectangle (f : E n → ℝ) (p : E n) (i j : Fin n) (s t : ℝ) :=
  (f (p+s • axis i+t • axis j)-f (p+t • axis j)-f (p+s • axis i)+f p)/(s*t)

theorem p061_l07 (p : E n) (i j : Fin n) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (b : ∀ r ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, p+r • (s • axis i)+u • (t • axis j) ∈ U)
    (h : ∀ x ∈ U, HasPartial f (part f x j) x j)
    (k : ∀ x ∈ U, HasPartial (fun z => part f z j) (Mixed f i j x) x i) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∃ u ∈ Ioo (0:ℝ) 1,
      rectangle f p i j s t = Mixed f i j (p+r • (s • axis i)+u • (t • axis j)) := by
  let a := s • axis i
  let b' := t • axis j
  have d (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun v : ℝ => f (p+r • a+v • b')) (t*part f (p+r • a+u • b') j) u :=
    alongLine ((h _ (b r hr u hu)).smul t)
  obtain ⟨u,hu,e⟩ := mean01 (fun u hu => (d 1 (by simp) u hu).sub (d 0 (by simp) u hu))
  have m (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun v : ℝ => part f (p+u • b'+v • a) j) (s*Mixed f i j (p+u • b'+r • a)) r :=
    alongLine ((k _ (by rw [add_right_comm]; exact b r hr u (Ioo_subset_Icc_self hu))).smul s)
  obtain ⟨r,hr,q⟩ := mean01 m
  refine ⟨r,hr,u,hu,?_⟩
  simp only [Pi.sub_apply,one_smul,zero_smul,add_zero] at e q
  rw [add_right_comm p (u • b') a,add_right_comm p (u • b') (r • a)] at q
  unfold rectangle
  rw [div_eq_iff (mul_ne_zero hs ht)]
  dsimp [a,b'] at e q
  linear_combination e + t*q
abbrev DoubleMeanValue := @p061_l07 -- 61:3-45 Apply the scalar mean value theorem twice to the four corners of a coordinate rectangle.

theorem p061_l46 (p : E n) (i j : Fin n) (hu : IsOpen U) (hp : p ∈ U)
    (h : ∀ x ∈ U, HasPartial f (part f x j) x j)
    (k : ∀ x ∈ U, HasPartial (fun z => part f z j) (Mixed f i j x) x i)
    (c : ContinuousAt (Mixed f i j) p) {α : Type*} {l : Filter α} {s t : α → ℝ}
    (hs : Tendsto s l (𝓝 0)) (ht : Tendsto t l (𝓝 0))
    (nz : ∀ᶠ a in l, s a ≠ 0 ∧ t a ≠ 0) :
    Tendsto (fun a => rectangle f p i j (s a) (t a)) l (𝓝 (Mixed f i j p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,b⟩ := Metric.mem_nhds_iff.mp (inter_mem (hu.mem_nhds hp)
    (c.preimage_mem_nhds (ball_mem_nhds _ hε)))
  have v := ball_mem_nhds (0:ℝ) (show 0 < δ/2 by positivity)
  filter_upwards [nz,hs.eventually v,ht.eventually v] with a ha hs' ht'
  rw [dist_zero_right,Real.norm_eq_abs] at hs' ht'
  have close (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (u : ℝ) (hu' : u ∈ Icc (0:ℝ) 1) :
      p+r • (s a • axis i)+u • (t a • axis j) ∈ ball p δ := by
    rw [mem_ball,dist_eq_norm,add_assoc,add_sub_cancel_left]
    refine (norm_add_le _ _).trans_lt ?_
    simp [norm_smul,axis,abs_of_nonneg hr.1,abs_of_nonneg hu'.1]
    linarith [mul_le_of_le_one_left (abs_nonneg (s a)) hr.2,
      mul_le_of_le_one_left (abs_nonneg (t a)) hu'.2]
  obtain ⟨r,hr,u,hu',e⟩ := p061_l07 p i j ha.1 ha.2
    (fun r hr u hu' => (b (close r hr u hu')).1) h k
  rw [e]
  exact (b (close r (Ioo_subset_Icc_self hr) u (Ioo_subset_Icc_self hu'))).2
abbrev IndependentSideLimit := @p061_l46 -- 61:46-62:19 Both nonzero side lengths may shrink independently and from either sign.

theorem rectangularLimit (p : E n) (i j : Fin n) (hu : IsOpen U) (hp : p ∈ U)
    (h : ∀ x ∈ U, HasPartial f (part f x j) x j)
    (k : ∀ x ∈ U, HasPartial (fun z => part f z j) (Mixed f i j x) x i)
    (c : ContinuousAt (Mixed f i j) p) (σ : ℝ) (hσ : |σ| = 1) :
    Tendsto (fun t => rectangle f p i j t (σ*t)) (𝓝[≠] 0) (𝓝 (Mixed f i j p)) := by
  have hd : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine p061_l46 p i j hu hp h k c (s := fun t => t) (t := fun t => σ*t)
    hd (by simpa using hd.const_mul σ) ?_
  have hσ' : σ ≠ 0 := by intro e; simp [e] at hσ
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨ht,mul_ne_zero hσ' ht⟩

theorem p062_l24 (p : E n) (i j : Fin n) (hu : IsOpen U) (hp : p ∈ U)
    (a : ∀ x ∈ U, HasPartial f (part f x j) x j) (b : ∀ x ∈ U, HasPartial f (part f x i) x i)
    (c : ∀ x ∈ U, HasPartial (fun z => part f z j) (Mixed f i j x) x i)
    (d : ∀ x ∈ U, HasPartial (fun z => part f z i) (Mixed f j i x) x j)
    (e : ContinuousAt (Mixed f i j) p) (g : ContinuousAt (Mixed f j i) p) :
    Mixed f i j p = Mixed f j i p := by
  apply tendsto_nhds_unique (rectangularLimit p i j hu hp a c e 1 (by simp))
  apply (rectangularLimit p j i hu hp b d g 1 (by simp)).congr'
  exact Eventually.of_forall fun t => by simp [rectangle,add_right_comm p (t • axis j)]; ring
abbrev TwoMixedPartialsSuffice := @p062_l24 -- 62:22-25 Only the relevant first and mixed partials are needed nearby and continuity of both mixed ones at the base point.

theorem proposition_8_6_2 (hu : IsOpen U) (h : CoordinateSmooth U 2 f)
    {p} (hp : p ∈ U) (i j : Fin n) : Mixed f i j p = Mixed f j i p :=
  p062_l24 p i j hu hp (h j).1 (h i).1 ((h j).2 i).1 ((h i).2 j).1
    (((h j).2 i).2.continuousAt (hu.mem_nhds hp)) (((h i).2 j).2.continuousAt (hu.mem_nhds hp))
abbrev InterchangePartials := @proposition_8_6_2 -- 60:58-62:21 Compare the two limits of the same rectangular difference.

theorem exercise_8_6_1 (hu : IsOpen U) (h : CoordinateSmooth U 2 f)
    {p} (hp : p ∈ U) (i j : Fin n) :
    Tendsto (fun t => rectangle f p i j t t) (𝓝[≠] 0) (𝓝 (Mixed f i j p)) := by
  simpa using rectangularLimit p i j hu hp (h j).1 ((h j).2 i).1
    (((h j).2 i).2.continuousAt (hu.mem_nhds hp)) 1 (by simp)
abbrev ValueOnlyDifference := @exercise_8_6_1 -- 62:28-32 Equal side lengths already give a formula involving only four values.

private theorem iteratedCongr (hu : IsOpen U) (l : List (Fin n)) {g : E n → ℝ} (e : EqOn f g U) :
    EqOn (IteratedPartial f l) (IteratedPartial g l) U := by
  induction l generalizing f g with
  | nil => exact e
  | cons i l ih =>
    apply ih
    intro x hx
    have k : f =ᶠ[𝓝 x] g := (eventually_mem_set.mpr (hu.mem_nhds hx)).mono (fun _ hz => e hz)
    exact k.lineDeriv_eq

theorem exercise_8_6_3 (hu : IsOpen U) {l r : List (Fin n)} (e : l.Perm r)
    (h : CoordinateSmooth U l.length f) : EqOn (IteratedPartial f l) (IteratedPartial f r) U := by
  induction e generalizing f with
  | nil => exact fun _ _ => rfl
  | cons i _ ih => exact ih (h i).2
  | swap i j l =>
    have h₂ : CoordinateSmooth U 2 f := (p060_l51 hu 2).mpr
      (((p060_l51 hu _).mp h).of_le (by simp; norm_cast; omega))
    apply iteratedCongr hu l
    exact fun x hx => proposition_8_6_2 hu h₂ hx i j
  | trans h₁ _ ih₁ ih₂ => exact (ih₁ h).trans (ih₂ (h₁.length_eq ▸ h))
abbrev PermutedDerivatives := @exercise_8_6_3 -- 62:48-55 Adjacent transpositions generate every permutation, including lists with repeated coordinates.

theorem exercise_8_6_5 {f : E 2 → ℝ} (h : CoordinateSmooth univ 2 f) (p : E 2) :
    Tendsto (fun t : ℝ => (f (p+t • axis 0)+f (p-t • axis 0)+f (p+t • axis 1)+
      f (p-t • axis 1)-4*f p)/t^2) (𝓝[≠] 0) (𝓝 (Mixed f 0 0 p+Mixed f 1 1 p)) := by
  have aux (i : Fin 2) := rectangularLimit p i i isOpen_univ (mem_univ p) (h i).1 ((h i).2 i).1
    (((h i).2 i).2.continuousAt (by simp)) (-1) (by simp)
  apply ((aux 0).add (aux 1)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  simp [rectangle,sub_eq_add_neg]
  field_simp
  <;> ring
abbrev FivePointLaplacian := @exercise_8_6_5 -- 62:62-67 Two opposite-step rectangles give the sum of the pure second derivatives.

theorem exercise_8_6_6 {f : E 2 → ℝ}
    (h : ∀ i x, HasPartial f (part f x i) x i)
    (b : ∀ i j, ∃ M, ∀ x, ∃ a, HasPartial (fun z => part f z i) a x j ∧ |a| ≤ M) :
    ContDiff ℝ 1 f := by
  rw [← contDiffOn_univ,scalarCriterion isOpen_univ]
  intro i
  choose M hM using b i
  refine ⟨fun x _ => h i x,(exercise_8_4_5 (M := max (M 0) (M 1)) ?_).continuousOn⟩
  intro x j
  obtain ⟨a,ha,ba⟩ := hM j x
  exact ⟨a,ha,ba.trans (by fin_cases j; exact le_max_left _ _; exact le_max_right _ _)⟩
abbrev BoundedSecondPartials := @exercise_8_6_6 -- 63:3-5 Apply the bounded-partials continuity criterion separately to the two first derivatives.

theorem exercise_8_6_7_b_counterexample (g : E 2 → ℝ) (ε δ : ℝ) (hδ : 0 < δ) :
    ¬∀ x ∈ ball (0:E 2) δ, |g x-‖x‖^2| < ε*‖x‖^2 := by
  intro h
  have a := h 0 (mem_ball_self hδ)
  simp at a
  exact (abs_nonneg _).not_gt a
abbrev StrictRemainderAtCenter := exercise_8_6_7_b_counterexample -- 63:25-34 At the included center the proposed strict error bound would require a negative absolute value.

end Lebl.BasicAnalysis2.Chapter08

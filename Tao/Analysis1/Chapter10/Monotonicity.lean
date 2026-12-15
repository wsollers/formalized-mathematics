import Tao.Analysis1.Chapter10.MeanValue
import Tao.Analysis1.Chapter09.Monotone

noncomputable section
namespace Tao.Analysis1.Chapter10
open Filter Set Chapter09
open scoped Topology

variable {X : Set ℝ} {f : ℝ → ℝ} {a b x y L : ℝ}

private theorem accum (h : HasSlope X f x L) : AccPt x (𝓟 X) :=
  accPt_principal_iff_nhdsWithin.mpr (mem_closure_iff_nhdsWithin_neBot.mp
    ((AdherenceBridge _ _).mp h.2.1))

theorem proposition_10_3_1_inc (m : MonotoneOn f X) (h : HasSlope X f x L) : 0 ≤ L :=
  (withinD h).nonneg_of_monotoneOn (accum h) m
abbrev IncreasingSlopeSign := @proposition_10_3_1_inc

theorem proposition_10_3_1_dec (m : AntitoneOn f X) (h : HasSlope X f x L) : L ≤ 0 :=
  (withinD h).nonpos_of_antitoneOn (accum h) m
abbrev DecreasingSlopeSign := @proposition_10_3_1_dec

theorem exercise_10_3_1 (h : HasSlope X f x L) :
    (MonotoneOn f X → 0 ≤ L) ∧ (AntitoneOn f X → L ≤ 0) :=
  ⟨fun m => proposition_10_3_1_inc m h,fun m => proposition_10_3_1_dec m h⟩
abbrev BothMonotoneSigns := @exercise_10_3_1

-- 277:39-42, 278:17-19. Differentiating the kink would differentiate absolute value.
theorem exercise_10_3_2 :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ioo (-1) 1) ∧ MonotoneOn f (Ioo (-1) 1) ∧
      ¬DifferentiableHere (Ioo (-1) 1) f 0 := by
  refine ⟨fun t => t+|t|,(continuous_id.add continuous_id.abs).continuousOn,?_,?_⟩
  · intro s _ t _ p
    dsimp only
    rcases le_total s 0 with l|l
    · rw [abs_of_nonpos l]
      linarith [neg_le_abs t]
    · rw [abs_of_nonneg l,abs_of_nonneg (l.trans p)]
      linarith
  · rintro ⟨L,h⟩
    have k := theorem_10_1_13_b (f := fun t => t) h.1 h.2.1 fun _ _ => rfl
    have d := (withinD (theorem_10_1_13_f h k)).hasDerivAt (isOpen_Ioo.mem_nhds h.1)
    exact example_10_1_6 ⟨L-1,wholeD.mpr (by simpa using d)⟩
abbrev MonotoneKink := exercise_10_3_2

abbrev remark_10_3_2 := exercise_10_3_2
abbrev MonotoneNeedNotHaveSlope := remark_10_3_2

theorem exercise_10_3_3_hint : StrictMono (fun t : ℝ => t^3) := by
  intro s t h
  have k : 0 < t^2+t*s+s^2 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne'),sq_nonneg (s+t)]
  nlinarith [mul_pos (sub_pos.mpr h) k]
abbrev CubicStrictIncrease := exercise_10_3_3_hint

theorem exercise_10_3_3 :
    ∃ f : ℝ → ℝ, StrictMono f ∧ DomainDifferentiable univ f ∧ HasSlope univ f 0 0 ∧
      (0:ℝ) ≤ 0 ∧ ¬(∀ t L, HasSlope univ f t L → 0 < L) := by
  have k : HasSlope univ (fun t => t^3) 0 0 := by simpa using exercise_10_1_5_hint 3 0
  exact ⟨_,exercise_10_3_3_hint,(exercise_10_1_5 3).1,k,
    proposition_10_3_1_inc (exercise_10_3_3_hint.monotone.monotoneOn univ) k,
    fun h => lt_irrefl _ (h 0 0 k)⟩
abbrev StrictIncreaseFlatAtZero := exercise_10_3_3

-- 278:10-14. The witness is interior; its derivative on the segment
-- is the same one. No integral representation of increments is needed.
theorem exercise_10_3_4_hint (h : DomainDifferentiable (Icc a b) f)
    (m : x ∈ Icc a b) (n : y ∈ Icc a b) (p : x < y) :
    ∃ z ∈ Icc a b, HasSlope (Icc a b) f z ((f y-f x)/(y-x)) := by
  obtain ⟨z,_,u,k⟩ := exercise_10_2_6_hint (corollary_10_1_12 h)
    (restrictD h Ioo_subset_Icc_self) m n p
  have r := Ioo_subset_Icc_self u
  obtain ⟨L,d⟩ := h z r (closedCluster (u.1.trans u.2) r)
  have e := corollary_9_3_13 (exercise_10_1_1 d Ioo_subset_Icc_self u (openCluster u)).2 k.2
  exact ⟨z,r,e ▸ d⟩
abbrev MeanSlopeOnClosedDomain := @exercise_10_3_4_hint

theorem proposition_10_3_3_pos (_p : a < b) (h : DomainDifferentiable (Icc a b) f)
    (k : ∀ t ∈ Icc a b, ∀ L, HasSlope (Icc a b) f t L → 0 < L) :
    StrictMonoOn f (Icc a b) := by
  intro s m t n l
  obtain ⟨z,u,d⟩ := exercise_10_3_4_hint h m n l
  have r := (lt_div_iff₀ (sub_pos.mpr l)).mp (k z u _ d)
  linarith
abbrev PositiveSlopesIncrease := @proposition_10_3_3_pos

theorem proposition_10_3_3_neg (_p : a < b) (h : DomainDifferentiable (Icc a b) f)
    (k : ∀ t ∈ Icc a b, ∀ L, HasSlope (Icc a b) f t L → L < 0) :
    StrictAntiOn f (Icc a b) := by
  intro s m t n l
  obtain ⟨z,u,d⟩ := exercise_10_3_4_hint h m n l
  have r := (div_lt_iff₀ (sub_pos.mpr l)).mp (k z u _ d)
  linarith
abbrev NegativeSlopesDecrease := @proposition_10_3_3_neg

theorem proposition_10_3_3_zero (p : a < b) (h : DomainDifferentiable (Icc a b) f)
    (k : ∀ t ∈ Icc a b, ∀ L, HasSlope (Icc a b) f t L → L = 0) :
    ∃ c, ∀ t ∈ Icc a b, f t = c := by
  refine ⟨f a,fun t m => ?_⟩
  rcases m.1.eq_or_lt with e|l
  · rw [e]
  obtain ⟨z,u,d⟩ := exercise_10_3_4_hint h (left_mem_Icc.mpr p.le) m l
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (k z u _ d)).resolve_right (sub_ne_zero.mpr l.ne'))
abbrev ZeroSlopesConstant := @proposition_10_3_3_zero

abbrev exercise_10_3_4_pos := @proposition_10_3_3_pos
abbrev PositiveSlopeProof := @exercise_10_3_4_pos
abbrev exercise_10_3_4_neg := @proposition_10_3_3_neg
abbrev NegativeSlopeProof := @exercise_10_3_4_neg
abbrev exercise_10_3_4_zero := @proposition_10_3_3_zero
abbrev ZeroSlopeProof := @exercise_10_3_4_zero

theorem exercise_10_3_5_hint :
    let X := univ \ {(0:ℝ)}
    (-1:ℝ) ∈ X ∧ (1:ℝ) ∈ X ∧ (0:ℝ) ∈ Ioo (-1:ℝ) 1 ∧ (0:ℝ) ∉ X ∧
    ¬StrictMonoOn (fun t => -(1/t)) X := by
  intro X
  have l : (-1:ℝ) ∈ X := by norm_num [X]
  have r : (1:ℝ) ∈ X := by norm_num [X]
  refine ⟨l,r,by norm_num,by simp [X],fun k => ?_⟩
  have e := k l r (by norm_num)
  norm_num at e
abbrev MissingMiddlePoint := exercise_10_3_5_hint

theorem exercise_10_3_5 :
    ∃ (X : Set ℝ) (f : ℝ → ℝ), DomainDifferentiable X f ∧
      (∀ x ∈ X, ∃ L, HasSlope X f x L ∧ 0 < L) ∧ ¬StrictMonoOn f X := by
  let X := univ \ {(0:ℝ)}
  have d (x : ℝ) (m : x ∈ X) : HasSlope X (fun t => -(1/t)) x (1/x^2) := by
    have k := theorem_10_1_13_b (f := fun t => t) m (p273_l10 m) fun _ _ => rfl
    simpa [neg_div] using theorem_10_1_13_e (theorem_10_1_13_g k (fun _ u => u.2)) (-1)
  exact ⟨X,_,fun t m _ => ⟨_,d t m⟩,fun t m => ⟨_,d t m,one_div_pos.mpr
    (sq_pos_of_ne_zero m.2)⟩,exercise_10_3_5_hint.2.2.2.2⟩
abbrev IncreasingPiecesNotOrdered := exercise_10_3_5

end Tao.Analysis1.Chapter10

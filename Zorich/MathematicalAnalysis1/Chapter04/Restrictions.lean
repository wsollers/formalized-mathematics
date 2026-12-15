import Zorich.MathematicalAnalysis1.Chapter04.Riemann
import Zorich.MathematicalAnalysis1.Chapter04.Monotonicity
import Mathlib.Topology.Algebra.Order.Floor

namespace Zorich.MathematicalAnalysis1.Chapter04
noncomputable section
open Filter Set Topology Chapter03 Function
variable {a b : ℝ} {A B : Set ℝ} {f g : ℝ → ℝ}

-- 188:14-15 exercise RestrictContinuity | Restrict both the domain and the continuity tests.
theorem exercise_4_2_1_a (h : ContinuousOn f A) (i : B ⊆ A) : ContinuousOn f B := h.mono i

-- 188:16-17 exercise UnionFailure | Separate the singleton zero from the punctured absolute-sign example.
theorem exercise_4_2_1_b :
    let g := fun x => |Real.sign x|
    ContinuousOn g {0} ∧ ContinuousOn g {0}ᶜ ∧ ¬ ContinuousOn g ({0} ∪ {0}ᶜ) := by
  intro g
  refine ⟨continuousOn_singleton _ _,fun x h => (example_4_1_8 h).2.abs.continuousWithinAt,?_⟩
  rw [union_compl_self,continuousOn_univ]
  exact fun h => example_4_1_9.2.2.1 h.continuousAt

local notation "Q" => range ((↑) : ℚ → ℝ)
local notation "R" => example_4_1_12_rule

-- 188:18-20 correction RationalRestriction | On both domains every rational is discontinuous and admits repair at that point.
theorem exercise_4_2_1_c_corrected (q : ℚ) :
    (definition_4_1_4 R univ q ∧ ContinuousWithinAt (update R (q:ℝ) 0) univ q) ∧
    (definition_4_1_4 R Q q ∧ ContinuousWithinAt (update R (q:ℝ) 0) Q q) := by
  have k : ContinuousAt (update R (q:ℝ) 0) q := continuousAt_update_same.mpr (p177_l37 q)
  have i : (q:ℝ) ∈ Q := mem_range_self _
  have t : accum Q (q:ℝ) := accPt_principal_iff_nhdsWithin.mp
    ((Chapter02.p093_l28 _ _).1.mp (Chapter02.p093_l35 q))
  haveI : (approach Q q).NeBot := t
  refine ⟨⟨(p177_l41_corrected q).1,k.continuousWithinAt⟩,
    ⟨i,fun h => ?_⟩,k.continuousWithinAt⟩
  have e := tendsto_nhds_unique ((p171_l63 i t).mp h)
    ((p177_l37 q).mono_left (nhdsWithin_mono _ (fun _ j => j.2)))
  rw [p177_l21.1] at e
  exact (one_div_pos.mpr (show (0:ℝ) < q.den by exact_mod_cast q.den_pos)).ne' e

-- 188:18-20 counterexample RationalZero | Zero fails the test on both domains and the global repair requirement also fails.
theorem exercise_4_2_1_c_obstruction :
    definition_4_1_4 R Q 0 ∧ ¬ ContinuousAt R 0 ∧ ¬ definition_4_1_5 R univ 0 :=
  ⟨by simpa using (exercise_4_2_1_c_corrected 0).2.1,
    p177_l41_obstruction.2,p176_l08_obstruction.2.2⟩

-- 188:21-27 exercise RunningExtrema | Clip a fixed compact parameter interval at the moving right endpoint.
theorem exercise_4_2_2 (p : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun x => sInf (f '' Icc a x)) (Icc a b) ∧
    ContinuousOn (fun x => sSup (f '' Icc a x)) (Icc a b) ∧
    ∀ x ∈ Icc a b, sInf (f '' Icc a x) ∈ f '' Icc a x ∧ sSup (f '' Icc a x) ∈ f '' Icc a x := by
  let F := fun x t : ℝ => f (max a (min b (min x t)))
  have c : Continuous (Function.uncurry F) := by
    apply h.comp_continuous (f := fun z : ℝ × ℝ => max a (min b (min z.1 z.2)))
      (by fun_prop)
    exact fun _ => ⟨le_max_left _ _,max_le p (min_le_left _ _)⟩
  have e (x : ℝ) (hx : x ∈ Icc a b) : F x '' Icc a b = f '' Icc a x := by
    apply Subset.antisymm
    · rintro _ ⟨y,_,rfl⟩
      exact ⟨_,⟨le_max_left _ _,max_le hx.1 ((min_le_right _ _).trans (min_le_left _ _))⟩,rfl⟩
    rintro _ ⟨y,i,rfl⟩
    exact ⟨y,⟨i.1,i.2.trans hx.2⟩,by
      simp [F,min_eq_right i.2,min_eq_right (i.2.trans hx.2),max_eq_right i.1]⟩
  refine ⟨(isCompact_Icc.continuous_sInf (f := F) c).continuousOn.congr
    (fun x hx => congrArg sInf (e x hx).symm),
    (isCompact_Icc.continuous_sSup (f := F) c).continuousOn.congr
    (fun x hx => congrArg sSup (e x hx).symm),fun x hx => ?_⟩
  have k := isCompact_Icc.image_of_continuousOn (h.mono (Icc_subset_Icc le_rfl hx.2))
  have n := (nonempty_Icc.mpr hx.1).image f
  exact ⟨k.sInf_mem n,k.sSup_mem n⟩

-- 188:28-29 exercise OpenIntervalInverse | Existence of an inverse entails injectivity; no continuity of the original is needed.
theorem exercise_4_2_3_a (m : ordered f (Ioo a b)) (h : LeftInvOn g f (Ioo a b)) :
    ContinuousOn g (f '' Ioo a b) := by
  have k : ordered g (f '' Ioo a b) := by
    rcases m with m|m
    · left
      rintro _ ⟨x,i,rfl⟩ _ ⟨y,j,rfl⟩ t
      rw [h i,h j]
      exact le_of_not_gt fun z => z.ne (h.injOn j i (le_antisymm (m j i z.le) t))
    right
    rintro _ ⟨x,i,rfl⟩ _ ⟨y,j,rfl⟩ t
    rw [h i,h j]
    exact le_of_not_gt fun z => z.ne (h.injOn i j (le_antisymm t (m i j z.le)))
  exact continuousOfIntervalImage k (by rw [h.image_image]; infer_instance)

-- 188:30-30 exercise CountablyInfiniteJumps | The floor has at most countably many discontinuities and jumps at every integer.
theorem exercise_4_2_3_b :
    let g := fun x : ℝ => (⌊x⌋:ℝ)
    Monotone g ∧ {x | ¬ ContinuousAt g x}.Countable ∧ {x | ¬ ContinuousAt g x}.Infinite := by
  intro g
  have h : Monotone g := fun x y i => Int.cast_le.mpr (Int.floor_mono i)
  refine ⟨h,h.countable_not_continuousAt,(infinite_range_of_injective
    (Int.cast_injective (α := ℝ))).mono ?_⟩
  rintro _ ⟨n,rfl⟩ t
  have u := tendsto_nhds_unique (show ContinuousAt g (n:ℝ) from t).continuousWithinAt.tendsto
    (tendsto_floor_left' n)
  simp [g] at u <;> linarith

-- 188:31-33 exercise DiscontinuousInverse | Reciprocal fixes isolated zero on the source side and has a pole on the image side.
theorem exercise_4_2_3_c :
    let X := insert (0:ℝ) (Ici 1)
    let Y := Icc (0:ℝ) 1
    let g := fun x : ℝ => x⁻¹
    MapsTo g X Y ∧ MapsTo g Y X ∧ InvOn g g X Y ∧ (0:ℝ) ∈ X ∧
      ContinuousWithinAt g X 0 ∧ ¬ ContinuousWithinAt g Y (g 0) := by
  intro X Y g
  refine ⟨?_,?_,⟨fun _ _ => inv_inv _,fun _ _ => inv_inv _⟩,Or.inl rfl,?_,?_⟩
  · rintro x (rfl|i)
    · simp [Y,g]
    exact ⟨inv_nonneg.mpr (zero_le_one.trans i),inv_le_one_of_one_le₀ i⟩
  · rintro x ⟨i,j⟩
    rcases i.eq_or_lt with e|e
    · subst x; exact Or.inl inv_zero
    exact Or.inr (one_le_inv₀ e |>.mpr j)
  · apply continuousWithinAt_singleton.mono_of_mem_nhdsWithin
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨Iio 1,Iio_mem_nhds zero_lt_one,?_⟩
    rintro x ⟨j,rfl|k⟩
    · rfl
    exact False.elim ((not_lt_of_ge (show 1 ≤ x from k)) (show x < 1 from j))
  intro t
  have z : g 0 = 0 := inv_zero
  rw [z] at t
  have w : ∀ᶠ x in 𝓝[>] (0:ℝ), g x < 1 :=
    (t.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝[Y] 0 from
      tendsto_id'.mp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x i using ⟨i.1.le,i.2.le⟩⟩))).eventually
      (gt_mem_nhds (by rw [z]; norm_num))
  obtain ⟨x,i,j⟩ := (w.and (tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop 1))).exists
  exact i.not_ge j.le

abbrev RestrictContinuity := @exercise_4_2_1_a
abbrev UnionFailure := @exercise_4_2_1_b
abbrev RationalRestriction := @exercise_4_2_1_c_corrected
abbrev RationalZero := @exercise_4_2_1_c_obstruction
abbrev RunningExtrema := @exercise_4_2_2
abbrev OpenIntervalInverse := @exercise_4_2_3_a
abbrev CountablyInfiniteJumps := @exercise_4_2_3_b
abbrev DiscontinuousInverse := @exercise_4_2_3_c

end
end Zorich.MathematicalAnalysis1.Chapter04

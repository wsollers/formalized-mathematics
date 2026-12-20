import Trench.IntroductionToRealAnalysis.Chapter06.Differential

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Metric Matrix
open Chapter05 (E)
open Lebl.BasicAnalysis2.Chapter08 (axis)
variable {n m : ℕ}

theorem p401_l56 {F : E n → E m} {K : Set (E n)} (k : IsCompact K)
    (c : ContinuousOn F K) : ∃ B, ∀ x ∈ K, ‖F x‖ ≤ B :=
  k.exists_bound_of_continuousOn c

theorem exercise_6_2_7_counterexample :
    IsCompact (∅ : Set (E 1)) ∧ ContinuousOn (id : E 1 → E 1) ∅ ∧
    ¬∃ x : E 1, x ∈ (∅ : Set (E 1)) := by simp [continuousOn_id]

theorem exercise_6_2_7_corrected {F : E n → E m} {K : Set (E n)} (k : IsCompact K)
    (ne : K.Nonempty) (c : ContinuousOn F K) :
    ∃ a ∈ K, ∃ b ∈ K, ∀ x ∈ K, ‖F a‖ ≤ ‖F x‖ ∧ ‖F x‖ ≤ ‖F b‖ := by
  obtain ⟨a,ha,e⟩ := k.exists_isMinOn ne c.norm
  obtain ⟨b,hb,d⟩ := k.exists_isMaxOn ne c.norm
  exact ⟨a,ha,b,hb,fun _ hx => ⟨e hx,d hx⟩⟩

def stretch (A : Mat m n) : Set ℝ := (fun x => ‖act A x‖/‖x‖) '' {x | x ≠ 0}

theorem p401_l79 (A : Mat m n) :
    stretch A = (fun x => ‖act A x‖) '' sphere (0 : E n) 1 := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    have p := norm_ne_zero_iff.mpr (show x ≠ 0 from hx)
    exact ⟨‖x‖⁻¹ • x,by simp [mem_sphere,norm_smul,p],by simp [norm_smul,div_eq_inv_mul]⟩
  · rintro ⟨x,hx,rfl⟩
    have e : ‖x‖ = 1 := by simpa [mem_sphere] using hx
    exact ⟨x,show x ≠ 0 from fun h => by simp [h] at e,by simp [e]⟩

theorem exercise_6_2_9_a [NeZero n] (A : Mat m n) :
    (∃ l, IsLeast (stretch A) l) ∧ ∃ h, IsGreatest (stretch A) h := by
  have c : Continuous (act A) := LinearMap.continuous_of_finiteDimensional A.toEuclideanLin
  obtain ⟨a,ha,b,hb,w⟩ := exercise_6_2_7_corrected (isCompact_sphere (0 : E n) 1)
    ⟨axis 0,by simp [mem_sphere,axis]⟩ c.continuousOn
  rw [p401_l79]
  exact ⟨⟨_,mem_image_of_mem _ ha,by rintro _ ⟨x,hx,rfl⟩; exact (w x hx).1⟩,
    ⟨_,mem_image_of_mem _ hb,by rintro _ ⟨x,hx,rfl⟩; exact (w x hx).2⟩⟩

theorem exercise_6_2_9_b [NeZero n] (A : Mat m n) : IsGreatest (stretch A) ‖act A‖ := by
  obtain ⟨b,h⟩ := (exercise_6_2_9_a A).2
  have t : b ≤ ‖act A‖ := by
    obtain ⟨x,hx,rfl⟩ := h.1
    exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mpr ((act A).le_opNorm _)
  have e : ‖act A‖ ≤ b := by
    apply (p379_l27 A).1.2
    intro x
    by_cases v : x = 0
    · simp [v]
    exact (div_le_iff₀ (norm_pos_iff.mpr v)).mp (h.2 ⟨x,v,rfl⟩)
  exact (le_antisymm t e) ▸ h

theorem exercise_6_2_9_c (A : Mat m n)
    (h : m < n ∨ ∃ e : m = n, ¬IsUnit (e ▸ A : Mat n n)) :
    IsLeast (stretch A) 0 := by
  have hn : ¬Function.Injective A.toEuclideanLin := by
    intro u
    rcases h with h|⟨rfl,h⟩
    · have d := LinearMap.finrank_le_finrank_of_injective u
      simp only [finrank_euclideanSpace_fin] at d
      omega
    · apply h; apply Matrix.mulVec_injective_iff_isUnit.mp
      intro x y e
      exact congrArg WithLp.ofLp (u (show A.toEuclideanLin (WithLp.toLp 2 x) =
        A.toEuclideanLin (WithLp.toLp 2 y) from congrArg (WithLp.toLp 2) e))
  unfold Function.Injective at hn; push Not at hn
  obtain ⟨x,y,e,hxy⟩ := hn
  refine ⟨⟨x-y,sub_ne_zero.mpr hxy,?_⟩,?_⟩
  · change ‖A.toEuclideanLin (x-y)‖ / _ = _
    simp [e]
  · rintro _ ⟨x,_,rfl⟩; positivity

lemma undo {A : Mat n n} (h : IsUnit A) (x : E n) : act A⁻¹ (act A x) = x := by
  rw [← ContinuousLinearMap.comp_apply,← theorem_6_1_7_c,
    A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp h),act_one]; rfl

lemma reverseStretch {A : Mat n n} (h : IsUnit A) (x : E n) :
    ‖act A⁻¹‖⁻¹*‖x‖ ≤ ‖act A x‖ := by
  by_cases k : ‖act A⁻¹‖ = 0
  · simpa [k] using norm_nonneg (act A x)
  rw [inv_mul_le_iff₀ ((norm_nonneg _).lt_of_ne (Ne.symm k))]
  simpa [undo h] using (act A⁻¹).le_opNorm (act A x)

theorem exercise_6_2_19 {A : Mat n n} (h : IsUnit A) (x y : E n) :
    ‖act A⁻¹‖⁻¹*‖x-y‖ ≤ ‖act A x-act A y‖ := by rw [← map_sub]; exact reverseStretch h _

private theorem paired [NeZero n] {A : Mat n n} (h : IsUnit A) {l : ℝ}
    (e : IsLeast (stretch A) l) : l * ‖act A⁻¹‖ = 1 := by
  have u := A.isUnit_iff_isUnit_det.mp h
  have v : IsUnit A⁻¹ := (A⁻¹).isUnit_iff_isUnit_det.mpr (A.isUnit_nonsing_inv_det u)
  obtain ⟨y,hy,k⟩ := (exercise_6_2_9_b A⁻¹).1
  have p : act A⁻¹ y ≠ 0 := fun t => hy (by simpa [t] using (undo v y).symm)
  have r : act A (act A⁻¹ y) = y := by simpa [A.nonsing_inv_nonsing_inv u] using undo v y
  have t := e.2 ⟨act A⁻¹ y,p,rfl⟩
  dsimp only at t; rw [r] at t
  have b : 0 < ‖act A⁻¹‖ := k ▸ div_pos (norm_pos_iff.mpr p) (norm_pos_iff.mpr hy)
  apply le_antisymm
  · rw [← k,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr hy),one_mul]
    exact (le_div_iff₀ (norm_pos_iff.mpr p)).mp t
  · rw [← div_le_iff₀ b,one_div]
    obtain ⟨x,hx,rfl⟩ := e.1
    exact (le_div_iff₀ (norm_pos_iff.mpr hx)).mpr (reverseStretch h x)

theorem exercise_6_2_9_d [NeZero n] {A : Mat n n} (h : IsUnit A) {a b : ℝ}
    (l : IsLeast (stretch A) a) (r : IsLeast (stretch A⁻¹) b) :
    a*‖act A⁻¹‖ = 1 ∧ b*‖act A‖ = 1 := by
  have u := A.isUnit_iff_isUnit_det.mp h
  exact ⟨paired h l,by simpa [A.nonsing_inv_nonsing_inv u] using paired ((A⁻¹).isUnit_iff_isUnit_det.mpr (A.isUnit_nonsing_inv_det u)) r⟩

abbrev BoundEvenOnTheEmptyCompactSet := @p401_l56 -- 401:56-57
abbrev EmptyDomainHasNoExtremizers := @exercise_6_2_7_counterexample -- 401:55-60
abbrev ExtremizersOnNonemptyCompactSet := @exercise_6_2_7_corrected -- 401:55-60
abbrev UnitSphereReduction := @p401_l79 -- 401:79-80
abbrev MinimumAndMaximumStretch := @exercise_6_2_9_a -- 401:64-80
abbrev MaximumStretchEqualsOperatorNorm := @exercise_6_2_9_b -- 402:3-4
abbrev ZeroStretchFromDimensionOrSingularity := @exercise_6_2_9_c -- 402:5-7
abbrev ExactLowerLinearBound := @exercise_6_2_19 -- 403:30-35
abbrev ReciprocalStretchProducts := @exercise_6_2_9_d -- 402:8-10

end Trench.IntroductionToRealAnalysis.Chapter06

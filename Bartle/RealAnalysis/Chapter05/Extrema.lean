import Bartle.RealAnalysis.Chapter05.Combinations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.IntermediateValue

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Bornology Chapter03 Chapter04
variable {A : Set ℝ} {a b c : ℝ} {f g : ℝ → ℝ}

def definition_5_3_1 (f : ℝ → ℝ) (A : Set ℝ) := ∃ M > 0, ∀ x ∈ A, |f x| ≤ M
abbrev Bounded := definition_5_3_1

theorem p141_l81 : Bounded f A ↔ IsBounded (f '' A) := by
  rw [isBounded_iff_forall_norm_le]
  simp only [forall_mem_image,Real.norm_eq_abs]
  exact ⟨fun ⟨M,_,H⟩ => ⟨M,H⟩,fun ⟨M,H⟩ =>
    ⟨max 1 M,by positivity,fun x hx => (H hx).trans (le_max_right _ _)⟩⟩
theorem p141_l83 : ¬ Bounded f A ↔ ∀ M > 0, ∃ x ∈ A, M < |f x| := by
  simp [Bounded,definition_5_3_1]

abbrev recip (x : ℝ) := 1/x
theorem p142_l07 : ContinuousOn recip (Ioi 0) ∧ ¬ Bounded recip (Ioi 0) ∧
    ∀ M : ℝ, 0 < M → 1/(M+1) ∈ Ioo (0:ℝ) 1 ∧ recip (1/(M+1)) = M+1 := by
  have H (M : ℝ) (h : 0 < M) : 1/(M+1) ∈ Ioo (0:ℝ) 1 ∧ recip (1/(M+1)) = M+1 :=
    ⟨⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩,by simp [recip]⟩
  refine ⟨example_5_1_6_d,p141_l83.mpr fun M h => ⟨_,(H M h).1.1,?_⟩,H⟩
  rw [(H M h).2,abs_of_pos (by positivity)]; linarith

theorem theorem_5_3_2 (h : ContinuousOn f (Icc a b)) : Bounded f (Icc a b) :=
  p141_l81.mpr (isCompact_Icc.image_of_continuousOn h).isBounded
theorem p142_l16 {u : SeqR} (p : ∀ (n : ℕ), n ≥ 1 → (n:ℝ) < |f (u n)|)
    {s : ℕ → ℕ} (hs : StrictMono s) (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ) ≤ s n ∧ (s n:ℝ) < |f (u (s n))| :=
  ⟨by exact_mod_cast hs.id_le n,p _ (hn.trans (hs.id_le _))⟩
theorem p142_l35 : IsClosed (Ici (0:ℝ)) ∧ ContinuousOn id (Ici (0:ℝ)) ∧ ¬ Bounded id (Ici 0) := by
  refine ⟨isClosed_Ici,continuousOn_id,p141_l83.mpr fun M h => ⟨M+1,by show 0 ≤ M+1; positivity,?_⟩⟩
  simp only [id,abs_of_pos (show 0 < M+1 by positivity)]; linarith
theorem p142_l38 : IsBounded (Ioc (0:ℝ) 1) ∧ ContinuousOn recip (Ioc 0 1) ∧
    ¬ Bounded recip (Ioc 0 1) := by
  refine ⟨Metric.isBounded_Ioc _ _,p142_l07.1.mono Ioc_subset_Ioi_self,p141_l83.mpr fun M h => ?_⟩
  obtain ⟨hx,e⟩ := p142_l07.2.2 M h
  exact ⟨_,⟨hx.1,hx.2.le⟩,by rw [e]; linarith [le_abs_self (M+1)]⟩

abbrev fixedPole (x : ℝ) := if x = 0 then (1:ℝ) else 1/x
theorem p142_l41 : fixedPole 0 = 1 ∧ ¬ ContinuousOn fixedPole (Icc 0 1) ∧
    ¬ Bounded fixedPole (Icc 0 1) := by
  have h : ¬ Bounded fixedPole (Icc 0 1) := by
    rintro ⟨M,hm,H⟩
    apply p142_l38.2.2
    exact ⟨M,hm,fun x hx => by simpa [fixedPole,recip,hx.1.ne'] using H x ⟨hx.1.le,hx.2⟩⟩
  exact ⟨by simp [fixedPole],fun t => h (theorem_5_3_2 t),h⟩

abbrev definition_5_3_3_max (f : ℝ → ℝ) (A : Set ℝ) (x : ℝ) := x ∈ A ∧ IsMaxOn f A x
abbrev definition_5_3_3_min (f : ℝ → ℝ) (A : Set ℝ) (x : ℝ) := x ∈ A ∧ IsMinOn f A x
abbrev HasMax (f : ℝ → ℝ) (A : Set ℝ) := ∃ x ∈ A, IsMaxOn f A x
abbrev HasMin (f : ℝ → ℝ) (A : Set ℝ) := ∃ x ∈ A, IsMinOn f A x

theorem p142_l59_corrected (cl : IsClosed A) (bd : IsBounded A) (p : ContinuousOn f A) :
    Bounded f A ∧ (A.Nonempty → HasMax f A ∧ HasMin f A) := by
  have k := Metric.isCompact_iff_isClosed_bounded.mpr ⟨cl,bd⟩
  exact ⟨p141_l81.mpr (k.image_of_continuousOn p).isBounded,
    fun ne => ⟨k.exists_isMaxOn ne p,k.exists_isMinOn ne p⟩⟩
theorem p142_l59_counterexample : IsClosed (∅ : Set ℝ) ∧ IsBounded (∅ : Set ℝ) ∧
    ContinuousOn (fun _ : ℝ => (0:ℝ)) ∅ ∧ ¬ HasMax (fun _ => 0) ∅ ∧ ¬ HasMin (fun _ => 0) ∅ :=
  ⟨isClosed_empty,isCompact_empty.isBounded,continuousOn_const,by simp [HasMax],by simp [HasMin]⟩

theorem figure_5_3_1 : StrictAntiOn recip (Ioi 0) ∧ recip 1 = 1 ∧ recip 2 = 1/2 :=
  ⟨fun _ hx _ _ l => one_div_lt_one_div_of_lt hx l,by simp [recip],rfl⟩
theorem noRecipMax (s : A ⊆ Ioi 0) (d : ∀ x ∈ A, ∃ y ∈ A, y < x) : ¬ HasMax recip A := by
  rintro ⟨x,hx,H⟩
  obtain ⟨y,hy,l⟩ := d x hx
  exact (figure_5_3_1.1 (s hy) (s hx) l).not_ge (H hy)
theorem noRecipMin (s : A ⊆ Ioi 0) (d : ∀ x ∈ A, ∃ y ∈ A, x < y) : ¬ HasMin recip A := by
  rintro ⟨x,hx,H⟩
  obtain ⟨y,hy,l⟩ := d x hx
  exact (figure_5_3_1.1 (s hx) (s hy) l).not_ge (H hy)
theorem p143_l01 : ¬ HasMax recip (Ioi 0) ∧ ¬ HasMin recip (Ioi 0) ∧
    IsGLB (recip '' Ioi 0) 0 := by
  refine ⟨noRecipMax Subset.rfl (fun x h => ⟨x/2,mem_Ioi.mpr (half_pos (mem_Ioi.mp h)),half_lt_self (mem_Ioi.mp h)⟩),
    noRecipMin Subset.rfl (fun x h => ⟨x+1,Set.mem_Ioi.mpr ((Set.mem_Ioi.mp h).trans (lt_add_one _)),lt_add_one _⟩),?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩; exact (one_div_pos.mpr hx).le
  · intro y hy
    by_contra! e
    have E := hy (mem_image_of_mem recip (show 1/(y/2) ∈ Ioi 0 from one_div_pos.mpr (half_pos e)))
    simp [recip] at E; linarith
theorem p143_l06 : ¬ HasMax recip (Ioo 0 1) ∧ ¬ HasMin recip (Ioo 0 1) :=
  ⟨noRecipMax Ioo_subset_Ioi_self fun x h => ⟨x/2,⟨half_pos h.1,(half_lt_self h.1).trans h.2⟩,half_lt_self h.1⟩,
    noRecipMin Ioo_subset_Ioi_self fun x h => by
      obtain ⟨y,l,r⟩ := exists_between h.2; exact ⟨y,⟨h.1.trans l,r⟩,l⟩⟩
theorem p143_l07 : IsMaxOn recip (Icc 1 2) 1 ∧ IsMinOn recip (Icc 1 2) 2 :=
  ⟨fun _ h => one_div_le_one_div_of_le zero_lt_one h.1,
    fun _ h => one_div_le_one_div_of_le (zero_lt_one.trans_le h.1) h.2⟩
theorem p143_l08 : HasMax recip (Ici 1) ∧ ¬ HasMin recip (Ici 1) ∧
    ¬ HasMax recip (Ioi 1) ∧ ¬ HasMin recip (Ioi 1) := by
  refine ⟨⟨1,mem_Ici.mpr le_rfl,isMaxOn_iff.mpr fun _ h => one_div_le_one_div_of_le zero_lt_one (mem_Ici.mp h)⟩,
    noRecipMin (fun _ h => mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp h))) fun x h => ⟨x+1,h.trans (lt_add_one x).le,lt_add_one _⟩,
    noRecipMax (fun _ h => mem_Ioi.mpr (zero_lt_one.trans (mem_Ioi.mp h))) fun _ h => exists_between h,
    noRecipMin (fun _ h => mem_Ioi.mpr (zero_lt_one.trans (mem_Ioi.mp h))) fun x h => ⟨x+1,Set.mem_Ioi.mpr ((Set.mem_Ioi.mp h).trans (lt_add_one _)),lt_add_one _⟩⟩

theorem figure_5_3_2 (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    (IsMaxOn (fun y => y^2) (Icc (-1:ℝ) 1) x ↔ x = -1 ∨ x = 1) ∧
    (IsMinOn (fun y => y^2) (Icc (-1:ℝ) 1) x ↔ x = 0) := by
  constructor
  · constructor
    · intro h
      have E : (x+1)*(x-1) = 0 := by
        nlinarith [hx.1,hx.2,show (1:ℝ)^2 ≤ x^2 from isMaxOn_iff.mp h 1 (by norm_num)]
      rcases mul_eq_zero.mp E with e|e <;> [left;right] <;> linarith
    · rintro (rfl|rfl) y hy <;> change y^2 ≤ _ <;> nlinarith [hy.1,hy.2]
  · exact ⟨fun h => by nlinarith [show x^2 ≤ (0:ℝ)^2 from isMinOn_iff.mp h 0 (by norm_num)],
      by rintro rfl y hy; simpa using sq_nonneg y⟩
theorem p143_l16 (x : ℝ) : IsMaxOn (fun _ => (1:ℝ)) univ x ∧ IsMinOn (fun _ => (1:ℝ)) univ x :=
  ⟨isMaxOn_iff.mpr fun _ _ => le_rfl,isMinOn_iff.mpr fun _ _ => le_rfl⟩
theorem theorem_5_3_4 (l : a ≤ b) (p : ContinuousOn f (Icc a b)) :
    HasMax f (Icc a b) ∧ HasMin f (Icc a b) :=
  ⟨isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr l) p,isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr l) p⟩
theorem p143_l33 (l : a ≤ b) (p : ContinuousOn f (Icc a b)) :
    sInf (f '' Icc a b) ∈ f '' Icc a b ∧ sSup (f '' Icc a b) ∈ f '' Icc a b ∧
    ∀ n : ℕ, 1 ≤ n → ∃ x ∈ Icc a b, sSup (f '' Icc a b)-1/n < f x ∧ f x ≤ sSup (f '' Icc a b) := by
  have k := isCompact_Icc.image_of_continuousOn p
  have ne := (nonempty_Icc.mpr l).image f
  refine ⟨k.sInf_mem ne,k.sSup_mem ne,fun n hn => ?_⟩
  obtain ⟨x,hx,e⟩ := k.sSup_mem ne
  exact ⟨x,hx,by rw [e]; exact sub_lt_self _ (by positivity),e.le⟩

abbrev BoundedValues := @definition_5_3_1
abbrev BoundedFunctionImage := @p141_l81
abbrev UnboundedTest := @p141_l83
abbrev ReciprocalSpikes := @p142_l07
abbrev IntervalBound := @theorem_5_3_2
abbrev EscapingSubsequence := @p142_l16
abbrev MissingBoundedDomain := @p142_l35
abbrev MissingClosedDomain := @p142_l38
abbrev MissingContinuity := @p142_l41
abbrev AbsoluteMaximum := @definition_5_3_3_max
abbrev AbsoluteMinimum := @definition_5_3_3_min
abbrev ClosedBoundedExtension := @p142_l59_corrected
abbrev EmptyExtrema := @p142_l59_counterexample
abbrev PositiveReciprocalGraph := @figure_5_3_1
abbrev PositiveRayExtrema := @p143_l01
abbrev OpenUnitExtrema := @p143_l06
abbrev CompactReciprocal := @p143_l07
abbrev RayEndpoints := @p143_l08
abbrev SquareGraph := @figure_5_3_2
abbrev ConstantExtrema := @p143_l16
abbrev ExtremeValues := @theorem_5_3_4
abbrev AttainedBounds := @p143_l33

end
end Bartle.RealAnalysis.Chapter05

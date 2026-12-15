import Bartle.RealAnalysis.Chapter05.Inverses
import Bartle.RealAnalysis.Chapter02.Archimedes

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Chapter02
open scoped Classical
variable {f : ℝ → ℝ} {a b c : ℝ}
abbrev flipIrr := splitRat id (fun x => 1-x)
theorem exercise_5_6_9_inverse : MapsTo flipIrr (Icc 0 1) (Icc 0 1) ∧
    InjOn flipIrr (Icc 0 1) ∧ InvOn flipIrr flipIrr (Icc 0 1) (Icc 0 1) := by
  have e : LeftInvOn flipIrr flipIrr (Icc 0 1) := by
    intro x _
    by_cases h : Irrational x
    · have n : Irrational (1-x) := by
        rintro ⟨q,hq⟩
        exact h ⟨1-q,by push_cast; linarith⟩
      simp [flipIrr,splitRat,h,n]
    simp [flipIrr,splitRat,h]
  refine ⟨fun x hx => ?_,e.injOn,e,e⟩
  simp only [flipIrr,splitRat,id_eq]; split
  · constructor <;> linarith [hx.1,hx.2]
  exact hx
theorem exercise_5_6_9_continuity (h : c ∈ Icc (0:ℝ) 1) :
    ContinuousWithinAt flipIrr (Icc 0 1) c ↔ c = 1/2 := by
  constructor
  · intro p
    by_contra k
    let ε := |c-(1-c)|/5
    have he : 0 < ε := div_pos (abs_pos.mpr (by intro t; apply k; linarith)) (by norm_num)
    obtain ⟨d,hd,D⟩ := (definition_5_1_1 h).mp p ε he
    have E : max 0 (c-min d ε) < min 1 (c+min d ε) := by
      have m := lt_min hd he
      rw [max_lt_iff,lt_min_iff,lt_min_iff]
      constructor <;> constructor <;> linarith [h.1,h.2]
    obtain ⟨q,l,r⟩ := theorem_2_4_8 _ _ E
    obtain ⟨x,i,u,v⟩ := corollary_2_4_9 _ _ E
    have N (y : ℝ) (s : max 0 (c-min d ε) < y) (t : y < min 1 (c+min d ε)) :
        |y-c| < ε ∧ |flipIrr y-flipIrr c| < ε := by
      obtain ⟨L,U⟩ := max_lt_iff.mp s
      obtain ⟨R,V⟩ := lt_min_iff.mp t
      have z := min_le_left d ε
      have w := min_le_right d ε
      exact ⟨abs_lt.mpr (by constructor <;> linarith),D y ⟨L.le,R.le⟩ (abs_lt.mpr (by constructor <;> linarith))⟩
    obtain ⟨t,T⟩ := N q l r
    obtain ⟨s,S⟩ := N x u v
    rw [show flipIrr q = q from if_neg (show ¬ Irrational (q:ℝ) from fun h => h ⟨q,rfl⟩)] at T
    rw [show flipIrr x = 1-x from if_pos i] at S
    have G : |c-(1-c)| < 4*ε := by
      rw [abs_lt]; constructor <;> linarith [abs_lt.mp t,abs_lt.mp T,abs_lt.mp s,abs_lt.mp S]
    unfold ε at G he; linarith
  · intro e
    exact ((branchTest (f := id) (g := fun x => 1-x) (c := c)
      continuousAt_id (continuousAt_const.sub continuousAt_id)).mpr
      (show id c = 1-c by norm_num [e])).continuousWithinAt

abbrev skipUp (x : ℝ) := if x ≤ 1 then x else 1+x
abbrev skipBack (x : ℝ) := if x ≤ 1 then x else x-1
abbrev brokenRange : Set ℝ := Icc 0 1 ∪ Ioc 2 3
theorem hint_5_6_11 : skipUp '' Icc 0 2 = brokenRange ∧ ContinuousOn skipBack brokenRange := by
  constructor
  · ext y
    simp only [mem_image,brokenRange,mem_union,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨x,h,rfl⟩; unfold skipUp; split <;> grind
    · rintro (h|h)
      · exact ⟨y,by grind,if_pos h.2⟩
      exact ⟨y-1,by grind,by unfold skipUp; split <;> grind⟩
  intro y hy
  apply (definition_5_1_1 hy).mpr
  intro ε he
  refine ⟨min 1 ε,lt_min zero_lt_one he,fun x hx k => ?_⟩
  simp only [brokenRange,mem_union,mem_Icc,mem_Ioc] at hx hy
  rw [lt_min_iff,abs_lt,abs_lt] at k
  rw [abs_lt]
  unfold skipBack; split_ifs <;> grind
theorem exercise_5_6_11 : StrictMonoOn skipUp (Icc 0 2) ∧ InvOn skipBack skipUp (Icc 0 2) brokenRange ∧
    StrictMonoOn skipBack brokenRange ∧ (∀ x ∈ Icc (0:ℝ) 2, ContinuousWithinAt skipUp (Icc 0 2) x ↔ x ≠ 1) ∧
    ContinuousOn skipBack brokenRange := by
  have m : StrictMonoOn skipUp (Icc 0 2) := by intro x _ y _ l; unfold skipUp; split_ifs <;> grind
  have e : LeftInvOn skipBack skipUp (Icc 0 2) := by intro x _; unfold skipBack skipUp; split_ifs <;> grind
  refine ⟨m,⟨e,?_⟩,hint_5_6_11.1 ▸ (p164_l32 e).1 m,fun x hx => ?_,hint_5_6_11.2⟩
  · intro y hy
    rw [← hint_5_6_11.1] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [e hx]
  · constructor
    · rintro p rfl
      obtain ⟨d,hd,D⟩ := (definition_5_1_1 hx).mp p 1 zero_lt_one
      obtain ⟨y,l,r⟩ := exists_between (lt_min (by norm_num : (1:ℝ)<2) (lt_add_of_pos_right _ hd))
      have t := D y ⟨by linarith,(lt_min_iff.mp r).1.le⟩ (by rw [abs_lt]; constructor <;> linarith [(lt_min_iff.mp r).2])
      simp [skipUp,l.not_ge,abs_lt] at t
      linarith
    intro h
    apply (definition_5_1_1 hx).mpr
    intro ε he
    refine ⟨min ε |x-1|,lt_min he (abs_pos.mpr (sub_ne_zero.mpr h)),fun y _ k => ?_⟩
    rw [lt_min_iff,abs_lt,abs_lt] at k
    rw [abs_lt]
    unfold skipUp; split_ifs <;> rcases lt_or_gt_of_ne h with t|t <;>
      first | rw [abs_of_pos (sub_pos.mpr t)] at k; grind | rw [abs_of_neg (sub_neg.mpr t)] at k; grind

abbrev Twice (f : ℝ → ℝ) := ∀ y ∈ f '' Icc 0 1, ∃ a ∈ Icc (0:ℝ) 1, ∃ b ∈ Icc (0:ℝ) 1,
  a < b ∧ f a = y ∧ f b = y ∧ ∀ x ∈ Icc (0:ℝ) 1, f x = y → x = a ∨ x = b

theorem noTriple (h : Twice f) {x y z : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1)
    (l : x < y) (r : y < z) (e : f x = f y) (d : f y = f z) : False := by
  obtain ⟨a,_,b,_,_,_,_,H⟩ := h _ (mem_image_of_mem _ hy)
  have X := H x hx e
  have Y := H y hy rfl
  have Z := H z hz d.symm
  grind
theorem hint_5_6_13 (p : ContinuousOn f (Icc 0 1)) (h : Twice f) :
    IsMaxOn f (Icc 0 1) 0 ∧ IsMaxOn f (Icc 0 1) 1 := by
  obtain ⟨w,hw,H⟩ := (theorem_5_3_4 zero_le_one p).1
  obtain ⟨a,ha,b,hb,l,u,v,U⟩ := h _ (mem_image_of_mem _ hw)
  obtain ⟨c,L,R⟩ := exists_between l
  have hc : c ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans L.le,R.le.trans hb.2⟩
  have C : f c < f w := (H hc).lt_of_ne fun e => by rcases U c hc e with rfl|rfl <;> grind
  have midPair (y : ℝ) (s : f c < y) (t : y < f w) :
      ∃ i ∈ Ioo a c, ∃ j ∈ Ioo c b, f i = y ∧ f j = y := by
    obtain ⟨i,hi,e⟩ := intermediate_value_Ioo' L.le (p.mono (Icc_subset_Icc ha.1 hc.2)) ⟨s,by linarith⟩
    obtain ⟨j,hj,d⟩ := intermediate_value_Ioo R.le (p.mono (Icc_subset_Icc hc.1 hb.2)) ⟨s,by linarith⟩
    exact ⟨i,hi,j,hj,e,d⟩
  have A : a = 0 := by
    by_contra n
    have t : f 0 < f w := (isMaxOn_iff.mp H 0 (by norm_num)).lt_of_ne fun e => by
      rcases U 0 (by norm_num) e with k|k <;> grind
    obtain ⟨y,k,m⟩ := exists_between (max_lt t C)
    obtain ⟨i,hi,j,hj,e,d⟩ := midPair y (max_lt_iff.mp k).2 m
    obtain ⟨x,hx,q⟩ := intermediate_value_Ioo ha.1 (p.mono (Icc_subset_Icc le_rfl ha.2))
      ⟨(max_lt_iff.mp k).1,by linarith⟩
    exact noTriple h ⟨hx.1.le,hx.2.le.trans ha.2⟩ ⟨ha.1.trans hi.1.le,hi.2.le.trans hc.2⟩
      ⟨hc.1.trans hj.1.le,hj.2.le.trans hb.2⟩ (hx.2.trans hi.1) (hi.2.trans hj.1) (q.trans e.symm) (e.trans d.symm)
  have B : b = 1 := by
    by_contra n
    have t : f 1 < f w := (isMaxOn_iff.mp H 1 (by norm_num)).lt_of_ne fun e => by
      rcases U 1 (by norm_num) e with k|k <;> grind
    obtain ⟨y,k,m⟩ := exists_between (max_lt t C)
    obtain ⟨i,hi,j,hj,e,d⟩ := midPair y (max_lt_iff.mp k).2 m
    obtain ⟨x,hx,q⟩ := intermediate_value_Ioo' hb.2 (p.mono (Icc_subset_Icc hb.1 le_rfl))
      ⟨(max_lt_iff.mp k).1,by linarith⟩
    exact noTriple h ⟨ha.1.trans hi.1.le,hi.2.le.trans hc.2⟩ ⟨hc.1.trans hj.1.le,hj.2.le.trans hb.2⟩
      ⟨hb.1.trans hx.1.le,hx.2.le⟩ (hi.2.trans hj.1) (hj.2.trans hx.1) (e.trans d.symm) (d.trans q.symm)
  subst a b
  exact ⟨fun x hx => (H hx).trans_eq u.symm,fun x hx => (H hx).trans_eq v.symm⟩
theorem exercise_5_6_13 (h : Twice f) : ¬ ContinuousOn f (Icc 0 1) := by
  intro p
  have n : Twice (-f) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,ha,b,hb,l,e,d,t⟩ := h _ (mem_image_of_mem _ hx)
    exact ⟨a,ha,b,hb,l,congrArg Neg.neg e,congrArg Neg.neg d,fun z hz q => t z hz (neg_inj.mp q)⟩
  have E (x : ℝ) (hx : x ∈ Icc 0 1) : f x = f 0 :=
    le_antisymm ((hint_5_6_13 p h).1 hx) (neg_le_neg_iff.mp ((hint_5_6_13 p.neg n).1 hx))
  exact noTriple h (by norm_num : (0:ℝ) ∈ Icc 0 1) (by norm_num : (1/2:ℝ) ∈ Icc 0 1)
    (by norm_num : (1:ℝ) ∈ Icc 0 1) (by norm_num) (by norm_num) (E _ (by norm_num)).symm
    ((E _ (by norm_num)).trans (E _ (by norm_num)).symm)

abbrev RationalReflection := @exercise_5_6_9_inverse
abbrev ReflectionContinuity := @exercise_5_6_9_continuity
abbrev InverseAcrossGap := @hint_5_6_11
abbrev GapAndInverse := @exercise_5_6_11
abbrev DoublePeak := @hint_5_6_13
abbrev NotExactlyTwice := @exercise_5_6_13

end
end Bartle.RealAnalysis.Chapter05

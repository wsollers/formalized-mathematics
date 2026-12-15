import Tao.Analysis1.Chapter11.Steps

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set
open scoped Classical
variable {I J K : Set ℝ} {α f g : ℝ → ℝ}

def fourSteps (x : ℝ) : ℝ := if x < 3 then 7 else if x = 3 then 4 else if x < 6 then 5 else 2
def coarseSix : Finset (Set ℝ) := {Ico 1 3,{3},Ioo 3 6,{6}}
def fineSix : Finset (Set ℝ) := {Ico 1 2,{2},Ioo 2 3,{3},Ioo 3 5,Ico 5 6,{6},∅}

set_option maxHeartbeats 4000000 in
theorem example_11_2_4 :
    Part (Icc 1 6) coarseSix ∧ Flat coarseSix fourSteps ∧
    Part (Icc 1 6) fineSix ∧ Flat fineSix fourSteps := by
  have u : Flat coarseSix fourSteps := by
    simp only [Flat,definition_11_2_3,coarseSix,Finset.forall_mem_insert,Finset.mem_singleton, forall_eq]
    exact ⟨⟨7,fun _ m => if_pos m.2⟩,⟨4,by norm_num [fourSteps]⟩,
      ⟨5,fun _ m => by simp [fourSteps,m.1.not_gt,m.1.ne',m.2]⟩,⟨2,by norm_num [fourSteps]⟩⟩
  refine ⟨?_,u,?_,lemma_11_2_7 u ?_⟩
  · apply Part.flat boxCC <;> simp [coarseSix,boxCO,boxOO,boxPt] <;> grind
  · apply Part.flat boxCC
    · simp [fineSix,boxCO,boxOO,boxPt,boxEmpty]
    · simp [fineSix]; grind
    · intro J j K k x hx hk
      simp only [fineSix,Finset.mem_insert,Finset.mem_singleton] at j k
      rcases j with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
        rcases k with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> first | rfl | simp_all <;> linarith
  simp [Finer,definition_11_1_14,fineSix,coarseSix,subset_def]; grind
abbrev FourValuesTwoPartitions := example_11_2_4

theorem example_11_2_6 : PC (Icc 1 6) fourSteps ∧ (Box I → ConstantOn I f → PC I f) :=
  ⟨⟨_,example_11_2_4.1,example_11_2_4.2.1⟩,pcConst⟩
abbrev StepsIncludeConstants := @example_11_2_6

def threeSteps (x : ℝ) : ℝ := if x < 3 then 2 else if x = 3 then 4 else 6
def coarseFour : Finset (Set ℝ) := {Ico 1 3,{3},Ioc 3 4}
def fineFour : Finset (Set ℝ) := {Ico 1 2,Ico 2 3,{3},Ioc 3 4,∅}

theorem example_11_2_12 :
    Part (Icc 1 4) coarseFour ∧ Flat coarseFour threeSteps ∧ total id coarseFour threeSteps = 10 ∧
    Part (Icc 1 4) fineFour ∧ Flat fineFour threeSteps ∧ total id fineFour threeSteps = 10 := by
  have p : Part (Icc 1 4) coarseFour := by
    apply Part.flat boxCC <;> simp [coarseFour,boxCO,boxPt,boxOC] <;> grind
  have q : Part (Icc 1 4) fineFour := by
    apply Part.flat boxCC <;> simp [fineFour,boxCO,boxPt,boxOC,boxEmpty] <;> grind
  have a : ∀ x ∈ Ico 1 3, threeSteps x = 2 := by simp [threeSteps]; grind
  have b : ∀ x ∈ Ioc 3 4, threeSteps x = 6 := by simp [threeSteps]; grind
  have u : Flat coarseFour threeSteps := by
    simp only [Flat,definition_11_2_3,coarseFour,Finset.forall_mem_insert,Finset.mem_singleton, forall_eq]
    exact ⟨⟨2,a⟩,⟨4,by simp [threeSteps]⟩,⟨6,b⟩⟩
  have v : Flat fineFour threeSteps := lemma_11_2_7 u (by
    simp [Finer,definition_11_1_14,coarseFour,fineFour,subset_def]; grind)
  suffices z : total id coarseFour threeSteps = 10 from
    ⟨p,u,z,q,v,(proposition_11_2_13 q p v u).trans z⟩
  have l : Ico (1:ℝ) 3 ∉ ({ {3},Ioc 3 4 } : Finset (Set ℝ)) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (e|e) <;> have m : (1:ℝ) ∈ Ico 1 3 := by norm_num
    all_goals rw [e] at m; norm_num at m
  have r : ({3} : Set ℝ) ∉ ({Ioc 3 4} : Finset (Set ℝ)) := by
    simp only [Finset.mem_singleton]; intro e
    have m : (3:ℝ) ∈ ({3}:Set ℝ) := by simp
    rw [e] at m; norm_num at m
  unfold total definition_11_8_5 coarseFour
  rw [Finset.sum_insert l,Finset.sum_insert r,Finset.sum_singleton,cellValue id a,cellValue id b,
    inc_pt,(edgeCO (show (1:ℝ) ≤ 3 by norm_num)).value,(edgeOC (show (3:ℝ) ≤ 4 by norm_num)).value]
  norm_num
abbrev TwoSumsGiveTen := example_11_2_12

theorem example_11_2_15 : pc id (Icc 1 4) threeSteps = 10 :=
  (pc_eq example_11_2_12.1 example_11_2_12.2.1 id).trans example_11_2_12.2.2.1
abbrev PartitionFreeTen := example_11_2_15

theorem theorem_11_2_16_a (h : PC I f) (k : PC I g) : pc id I (f+g) = pc id I f + pc id I g :=
  pc_add h k id
abbrev AddStepIntegrals := @theorem_11_2_16_a
theorem theorem_11_2_16_b (h : PC I f) (c : ℝ) : pc id I (fun x => c*f x) = c * pc id I f :=
  pc_scale h id c
abbrev ScaleStepIntegral := @theorem_11_2_16_b
theorem theorem_11_2_16_c (h : PC I f) (k : PC I g) : pc id I (f-g) = pc id I f - pc id I g :=
  pc_sub h k id
abbrev SubtractStepIntegrals := @theorem_11_2_16_c

theorem pc_nonneg (w : PositiveOn α I) (h : PC I f) (e : ∀ x ∈ I, 0 ≤ f x) : 0 ≤ pc α I f := by
  have t := pc_mono w (pcC h.box 0) h e
  rwa [pc_const h.box (f := fun _ => 0) (c := 0) (fun _ _ => rfl),zero_mul] at t

theorem theorem_11_2_16_d (h : PC I f) (e : ∀ x ∈ I, 0 ≤ f x) : 0 ≤ pc id I f :=
  pc_nonneg (positiveId I) h e
abbrev NonnegativeStepIntegral := @theorem_11_2_16_d

theorem theorem_11_2_16_e (h : PC I f) (k : PC I g) (e : ∀ x ∈ I, g x ≤ f x) :
    pc id I g ≤ pc id I f := by
  have t := theorem_11_2_16_d (h.op k (·-·)) (fun x m => sub_nonneg.mpr (e x m))
  change 0 ≤ pc id I (f-g) at t
  rwa [theorem_11_2_16_c h k,sub_nonneg] at t
abbrev CompareStepIntegrals := @theorem_11_2_16_e
theorem theorem_11_2_16_f (i : Box I) (c : ℝ) (e : ∀ x ∈ I, f x = c) :
    pc id I f = c * width I := pc_const i e id
abbrev ConstantStepIntegral := @theorem_11_2_16_f
theorem theorem_11_2_16_g (h : PC I f) (j : Box J) (s : I ⊆ J) :
    PC J (I.indicator f) ∧ pc id J (I.indicator f) = pc id I f := pc_extend h j s id
abbrev ExtendStepByZero := @theorem_11_2_16_g
theorem theorem_11_2_16_h (h : PC I f) (p : Part I {J,K}) (d : Disjoint J K) :
    PC J f ∧ PC K f ∧ pc id I f = pc id J f + pc id K f :=
  ⟨h.restrict (p.cell J (by simp)) (p.sub J (by simp)),
   h.restrict (p.cell K (by simp)) (p.sub K (by simp)),pc_pair p d h id⟩
abbrev SplitStepIntegral := @theorem_11_2_16_h

theorem exercise_11_8_3 (w : PositiveOn α I) (h : PC I f) (k : PC I g) :
    pc α I (f+g) = pc α I f + pc α I g ∧
    (∀ c : ℝ, pc α I (fun x => c*f x) = c * pc α I f) ∧
    pc α I (f-g) = pc α I f - pc α I g ∧
    ((∀ x ∈ I, 0 ≤ f x) → 0 ≤ pc α I f) ∧
    ((∀ x ∈ I, g x ≤ f x) → pc α I g ≤ pc α I f) ∧
    (∀ c, (∀ x ∈ I, f x = c) → pc α I f = c * inc α I) ∧
    (∀ J, Box J → I ⊆ J → PC J (I.indicator f) ∧ pc α J (I.indicator f) = pc α I f) ∧
    (∀ J K, Part I {J,K} → Disjoint J K → PC J f ∧ PC K f ∧ pc α I f = pc α J f + pc α K f) :=
  ⟨pc_add h k α,pc_scale h α,pc_sub h k α,pc_nonneg w h,pc_mono w k h,
    fun _ e => pc_const h.box e α,fun _ j s => pc_extend h j s α,
    fun J K p d => ⟨h.restrict (p.cell J (by simp)) (p.sub J (by simp)),
      h.restrict (p.cell K (by simp)) (p.sub K (by simp)),pc_pair p d h α⟩⟩
abbrev StieltjesStepLaws := @exercise_11_8_3

abbrev exercise_11_2_4 (h : PC I f) (k : PC I g) :=
  exercise_11_8_3 (positiveId I) h k
abbrev AllStepLaws := @exercise_11_2_4
abbrev exercise_11_2_4_hint := @theorem_11_2_16_e
abbrev StepComparisonByDifference := @exercise_11_2_4_hint

end Tao.Analysis1.Chapter11

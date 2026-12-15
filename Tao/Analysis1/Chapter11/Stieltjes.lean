import Tao.Analysis1.Chapter11.Oscillation
import Mathlib.Data.Real.Sign

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set
open scoped Classical
variable {I J X : Set ℝ} {P : Finset (Set ℝ)} {α β f : ℝ → ℝ} {a b t : ℝ}

theorem definition_11_8_1_counterexample :
    EqOn jump (fun _ => 1) (Ioc 0 1) ∧ Monotone jump ∧ Monotone (fun _ : ℝ => (1:ℝ)) ∧
    inc jump (Ioc 0 1) ≠ inc (fun _ => 1) (Ioc 0 1) := by
  refine ⟨fun x m => if_pos m.1,jumpMono,monotone_const,?_⟩
  rw [(edgeOC zero_le_one).value,(edgeOC zero_le_one).value]
  norm_num [jump]
abbrev MissingEndpointChangesIncrement := definition_11_8_1_counterexample

theorem definition_11_8_1_corrected (e : Edges I a b) (s : Icc a b ⊆ X) (v : EqOn α β X) :
    inc α I = α b - α a ∧ inc α I = inc β I := by
  rw [e.value,e.value]
  exact ⟨rfl,by rw [v (s (left_mem_Icc.mpr e.1)),v (s (right_mem_Icc.mpr e.1))]⟩
abbrev IncrementOnEndpointHull := @definition_11_8_1_corrected

theorem example_11_8_2 :
    let q : ℝ → ℝ := fun x => x^2
    inc q (Icc 2 3) = 5 ∧ inc q (Ioo (-3) (-2)) = -5 ∧ inc q {2} = 0 ∧ inc q ∅ = 0 := by
  intro q
  rw [(edgeCC (show (2:ℝ) ≤ 3 by norm_num)).value,
    (edgeOO (show (-3:ℝ) ≤ -2 by norm_num)).value]
  norm_num [q]
abbrev SignedSquareIncrements := example_11_8_2

theorem example_11_8_3 (I : Set ℝ) : inc id I = width I := rfl
abbrev IdentityIncrement := example_11_8_3
abbrev exercise_11_8_1 := @lemma_11_8_4
abbrev IncrementInduction := @exercise_11_8_1
abbrev exercise_11_8_1_hint := @p287_l16
abbrev PeelAnIncrement := @exercise_11_8_1_hint

theorem example_11_8_6 :
    let f : ℝ → ℝ := fun x => if x < 2 then 4 else 2
    let P : Finset (Set ℝ) := {Ico 1 2,Icc 2 3}
    Part (Icc 1 3) P ∧ Flat P f ∧ total (fun x => x^2) P f = 22 := by
  intro f P
  have a : ∀ x ∈ Ico 1 2, f x = 4 := fun x m => if_pos m.2
  have b : ∀ x ∈ Icc 2 3, f x = 2 := fun x m => if_neg m.1.not_gt
  have p : Part (Icc 1 3) P :=
    Part.two boxCC boxCO boxCC (by ext; simp <;> grind) (by rw [disjoint_left]; simp <;> grind)
  have u : Flat P f := by
    simp only [P,Flat,definition_11_2_3,Finset.forall_mem_insert,Finset.mem_singleton, forall_eq]
    exact ⟨⟨_,a⟩,⟨_,b⟩⟩
  refine ⟨p,u,?_⟩
  rw [← pc_eq p u,pc_pair p (by rw [disjoint_left]; simp <;> grind) ⟨P,p,u⟩,
    pc_const boxCO a,pc_const boxCC b,(edgeCO (show (1:ℝ) ≤ 2 by norm_num)).value,
    (edgeCC (show (2:ℝ) ≤ 3 by norm_num)).value]
  norm_num
abbrev TwoStepSquareWeight := example_11_8_6

theorem example_11_8_7 (P : Finset (Set ℝ)) (f : ℝ → ℝ) : total id P f = StepPartitionIntegral P f := rfl
abbrev IdentityStepWeight := example_11_8_7
theorem p311_l73 : StieltjesIntegrable id I f ↔ RiemannIntegrable I f := Iff.rfl
abbrev IdentityWeightRecoversRiemann := @p311_l73

theorem p312_l16_counterexample (h : Has α I f t) (j : Box J) (s : I ⊆ J) (w : PositiveOn α J) :
    Has α J (I.indicator f) t := h.extend j s w
abbrev ZeroExtensionEvenWithJumps := @p312_l16_counterexample

theorem p312_l16_corrected (m : MonotoneOn α (Icc (sInf J) (sSup J))) (j : Box J)
    (s : I ⊆ J) (h : Has α I f t) : Has α J (I.indicator f) t :=
  h.extend j s (p311_l33 m j)
abbrev ZeroExtensionOnLargerHull := @p312_l16_corrected

theorem p312_l18 : ¬ ContinuousAt jump 0 ∧ StieltjesIntegrable jump (Icc (-1) 1) jump := by
  refine ⟨p312_l16_continuous.2.1,_,Has.step (p311_l33 (jumpMono.monotoneOn _) boxCC) ?_⟩
  have a : PC (Icc (-1) 0) jump := pcConst boxCC ⟨0,fun x m => if_neg m.2.not_gt⟩
  have b : PC (Ioc 0 1) jump := pcConst boxOC ⟨1,fun x m => if_pos m.1⟩
  exact a.join b boxCC (by ext; simp <;> grind) (by rw [disjoint_left]; simp <;> grind)
abbrev CommonJumpCanIntegrate := p312_l18

abbrev exercise_11_8_5_sign := Real.sign
abbrev SignIntegrator := exercise_11_8_5_sign

theorem signMono : Monotone Real.sign := by
  intro x y h
  unfold Real.sign; split_ifs <;> linarith

theorem signBand (d : ℝ) (u : 0 < d) (v : d ≤ 1) (c M : ℝ) :
    let g := fill (Icc (-d) d) (fun _ => c) M
    PC (Icc (-1) 1) g ∧ pc Real.sign (Icc (-1) 1) g = 2*c := by
  let J := Icc (-d) d
  have s : J ⊆ Icc (-1) 1 := Icc_subset_Icc (neg_le_neg v) v
  have b : PC J ((fun _ => c) - fun _ => M) := pcC boxCC (c-M)
  obtain ⟨k,t⟩ := pc_extend b boxCC s Real.sign
  intro g
  refine ⟨(pcC boxCC M).op k (·+·),?_⟩
  change pc Real.sign (Icc (-1) 1) ((fun _ => M) + J.indicator ((fun _ => c) - fun _ => M)) = _
  rw [pc_add (pcC boxCC M) k,t,pcC_eq boxCC,pc_const boxCC (c := c-M)
    (f := ((fun _ => c) - fun _ => M)) (by intros; rfl),
    (edgeCC (show (-1:ℝ) ≤ 1 by norm_num)).value,
    (edgeCC (show -d ≤ d by linarith)).value]
  simp [Real.sign_of_pos u,Real.sign_of_neg (neg_lt_zero.mpr u),Real.sign_neg]; ring

theorem exercise_11_8_5_hint (h : ContinuousOn f (Icc (-1) 1)) (ε : ℝ) (p : 0 < ε) :
    ∃ l r, Sandwich (Icc (-1) 1) f l r ∧ 2*f 0-ε < pc Real.sign (Icc (-1) 1) l ∧
      pc Real.sign (Icc (-1) 1) r < 2*f 0+ε := by
  obtain ⟨_,a⟩ := corollary_11_5_2 h
  obtain ⟨M,m⟩ := a.bound
  have z : (0:ℝ) ∈ Icc (-1) 1 := by norm_num
  obtain ⟨δ,q,v⟩ := Chapter09.p260_l43 z (h 0 z) (ε/4) (by linarith)
  let d := min 1 (δ/2)
  have u : 0 < d := lt_min one_pos (half_pos q)
  have y : d ≤ 1 := min_le_left _ _
  have b (x : ℝ) (j : x ∈ Icc (-1) 1) (t : x ∈ Icc (-d) d) :=
    abs_le.mp (v x ⟨j,by linarith [t.1,show d ≤ δ/2 from min_le_right _ _],
      by linarith [t.2,show d ≤ δ/2 from min_le_right _ _]⟩)
  obtain ⟨l,L⟩ := signBand d u y (f 0-ε/4) (-M)
  obtain ⟨r,R⟩ := signBand d u y (f 0+ε/4) M
  refine ⟨_,_,⟨l,r,?_,?_⟩,by linarith,by linarith⟩
  · intro x j
    by_cases k : x ∈ Icc (-d) d
    · simp only [fill,indicator_of_mem k]; linarith [(b x j k).1]
    simpa [fill,k] using (abs_le.mp (m x j)).1
  intro x j
  by_cases k : x ∈ Icc (-d) d
  · simp only [fill,indicator_of_mem k]; linarith [(b x j k).2]
  simpa [fill,k] using (abs_le.mp (m x j)).2
abbrev SignSandwichAtZero := @exercise_11_8_5_hint

theorem exercise_11_8_5 (h : ContinuousOn f (Icc (-1) 1)) : Has Real.sign (Icc (-1) 1) f (2*f 0) :=
  byApprox (p311_l33 (signMono.monotoneOn _) boxCC) (exercise_11_8_5_hint h)
abbrev SignIntegralTwiceCenter := @exercise_11_8_5

end Tao.Analysis1.Chapter11

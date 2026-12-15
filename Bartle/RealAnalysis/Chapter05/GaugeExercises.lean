import Bartle.RealAnalysis.Chapter05.Gauges

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set
variable {a b c t : ℝ} {δ γ : ℝ → ℝ} {P Q : Panels}

abbrev thirds (t : ℝ) : Panels := [⟨0,1/4,0⟩,⟨1/4,1/2,1/2⟩,⟨1/2,1,t⟩]
abbrev quarter := ramp (1/4) (1/2)
abbrev wider := ramp (1/4) (3/4)
abbrev tenth := ramp (1/10) (9/10)
theorem thirdsChain (h : t ∈ Icc (1/2:ℝ) 1) : Chain 0 1 (thirds t) :=
  definition_5_5_1.join (c := 1/4) (P := [⟨0,1/4,0⟩]) (.single (by norm_num) (by norm_num))
    (definition_5_5_1.join (c := 1/2) (P := [⟨1/4,1/2,1/2⟩]) (Q := [⟨1/2,1,t⟩])
      (.single (by norm_num) (by norm_num)) (.single (by norm_num) h))
theorem threeWindows : Fine δ (thirds t) ↔
    (0-δ 0 ≤ 0 ∧ 1/4 ≤ 0+δ 0) ∧
    (1/2-δ (1/2) ≤ 1/4 ∧ 1/2 ≤ 1/2+δ (1/2)) ∧ (t-δ t ≤ 1/2 ∧ 1 ≤ t+δ t) := by
  simp only [Fine,definition_5_5_2_fine,thirds,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,Panel.span]
  rw [(figure_5_5_1 (δ := δ) (t := 0) (by norm_num : (0:ℝ) ≤ 1/4)).1,
    (figure_5_5_1 (δ := δ) (t := 1/2) (by norm_num : (1/4:ℝ) ≤ 1/2)).1,
    (figure_5_5_1 (δ := δ) (t := t) (by norm_num : (1/2:ℝ) ≤ 1)).1]
theorem hint_5_5_1 : window quarter 0 = Icc (-1/4) (1/4) ∧
    window quarter (1/2) = Icc (1/4) (3/4) ∧ window quarter (3/4) = Icc (3/8) (9/8) ∧
    1 ∉ window quarter (3/5) := by norm_num [window,p157_l58,quarter,ramp]
theorem exercise_5_5_1_a : Gauge quarter 0 1 ∧ Chain 0 1 (thirds (3/4)) ∧ Fine quarter (thirds (3/4)) :=
  ⟨rampGauge (by norm_num) (by norm_num),thirdsChain (by norm_num),threeWindows.mpr (by norm_num [quarter,ramp])⟩
theorem exercise_5_5_1_b : Chain 0 1 (thirds (3/5)) ∧ ¬ Fine quarter (thirds (3/5)) :=
  ⟨thirdsChain (by norm_num),fun h => hint_5_5_1.2.2.2
    (h ⟨1/2,1,3/5⟩ (by simp [thirds]) (by norm_num [Panel.span]))⟩
theorem exercise_5_5_2_a : Gauge wider 0 1 ∧ (∀ t ∈ Icc (0:ℝ) 1, quarter t ≤ wider t) ∧
    Fine wider (thirds (3/4)) := by
  have H : ∀ t ∈ Icc (0:ℝ) 1, quarter t ≤ wider t := by
    intro t h
    unfold quarter wider ramp
    split <;> linarith [h.1]
  exact ⟨rampGauge (by norm_num) (by norm_num),H,
    example_5_5_4_a exercise_5_5_1_a.2.1 exercise_5_5_1_a.2.2 H⟩
theorem exercise_5_5_2_b : Fine wider (thirds (3/5)) := threeWindows.mpr (by norm_num [wider,ramp])
theorem exercise_5_5_3 : Gauge tenth 0 1 ∧ window tenth 0 = Icc (-1/10) (1/10) ∧
    1/4 ∉ window tenth 0 ∧ ¬ Fine tenth (thirds (3/4)) ∧ ¬ Fine tenth (thirds (3/5)) := by
  refine ⟨rampGauge (by norm_num) (by norm_num),?_⟩
  norm_num [threeWindows,window,p157_l58,tenth,ramp]
theorem exercise_5_5_5 (p : Chain a c P) (q : Chain c b Q) (u : Fine δ P) (v : Fine δ Q) :
    Chain a b (P ++ Q) ∧ p157_l33 a b c (P ++ Q) ∧ Fine δ (P ++ Q) :=
  ⟨.join p q,⟨P,Q,p,q,rfl⟩,fineAppend.mpr ⟨u,v⟩⟩
def p160_l52 (c : ℝ) (δ γ : ℝ → ℝ) (x : ℝ) :=
  if x < c then δ x else if x = c then min (δ c) (γ c) else γ x
theorem exercise_5_5_6 (d : Gauge δ a c) (g : Gauge γ c b) (p : Chain a c P) (q : Chain c b Q) :
    Gauge (p160_l52 c δ γ) a b ∧ Chain a b (P ++ Q) ∧ p157_l33 a b c (P ++ Q) := by
  refine ⟨fun x hx => ?_,.join p q,⟨P,Q,p,q,rfl⟩⟩
  unfold p160_l52
  split_ifs with h e
  · exact d x ⟨hx.1,h.le⟩
  · exact lt_min (d c (right_mem_Icc.mpr (chainLt p).le)) (g c (left_mem_Icc.mpr (chainLt q).le))
  · exact g x ⟨le_of_not_gt h,hx.2⟩
theorem exercise_5_5_6_counterexample :
    let L : Panels := [⟨0,2,2⟩]
    let R : Panels := [⟨2,3,2⟩]
    let d := fun _ : ℝ => (2:ℝ)
    let g := fun _ : ℝ => (1:ℝ)
    Gauge d 0 2 ∧ Gauge g 2 3 ∧ Chain 0 2 L ∧ Chain 2 3 R ∧ Fine d L ∧ Fine g R ∧
      Gauge (p160_l52 2 d g) 0 3 ∧ ¬ Fine (p160_l52 2 d g) (L ++ R) := by
  have p : Chain 0 2 [⟨0,2,2⟩] := .single (by norm_num) (by norm_num)
  have q : Chain 2 3 [⟨2,3,2⟩] := .single (by norm_num) (by norm_num)
  have d : Gauge (fun _ => 2) 0 2 := fun _ _ => by norm_num
  have g : Gauge (fun _ => 1) 2 3 := fun _ _ => zero_lt_one
  refine ⟨d,g,p,q,oneFine.mpr (Icc_subset_Icc (by norm_num) (by norm_num)),
    oneFine.mpr (Icc_subset_Icc (by norm_num) (by norm_num)),(exercise_5_5_6 d g p q).1,fun h => ?_⟩
  have e := (fineAppend.mp h).1 ⟨0,2,2⟩ (by simp) (show (0:ℝ) ∈ Icc 0 2 by norm_num)
  norm_num [window,p157_l58,p160_l52] at e
def p160_l63 (c : ℝ) (δ γ : ℝ → ℝ) (x : ℝ) :=
  if x < c then min (δ x) ((c-x)/2) else
    if x = c then min (δ c) (γ c) else min (γ x) ((x-c)/2)
theorem exercise_5_5_7 (l : a < c) (r : c < b) (d : Gauge δ a c) (g : Gauge γ c b) :
    Gauge (p160_l63 c δ γ) a b ∧ ∀ P, p157_l33 a b c P → Fine (p160_l63 c δ γ) P →
      ∃ L R, Chain a c L ∧ Fine δ L ∧ Chain c b R ∧ Fine γ R ∧ P = L ++ R := by
  constructor
  · intro x hx
    unfold p160_l63
    split_ifs with h e
    · exact lt_min (d x ⟨hx.1,h.le⟩) (by linarith)
    · exact lt_min (d c (right_mem_Icc.mpr l.le)) (g c (left_mem_Icc.mpr r.le))
    · exact lt_min (g x ⟨le_of_not_gt h,hx.2⟩) (by grind)
  · rintro _ ⟨L,R,p,q,rfl⟩ e
    refine ⟨L,R,p,example_5_5_4_a p (fineAppend.mp e).1 ?_,q,example_5_5_4_a q (fineAppend.mp e).2 ?_,rfl⟩
    · intro t ht; rcases ht.2.eq_or_lt with h|h
      · subst t; simp [p160_l63]
      simp [p160_l63,h]
    · intro t ht; rcases ht.1.eq_or_lt with h|h
      · subst t; simp [p160_l63]
      simp [p160_l63,h.ne',h.not_gt]

abbrev ThreeWindows := @hint_5_5_1
abbrev ThreeQuarterTag := @exercise_5_5_1_a
abbrev ThreeFifthsTag := @exercise_5_5_1_b
abbrev WiderFirstPartition := @exercise_5_5_2_a
abbrev WiderSecondPartition := @exercise_5_5_2_b
abbrev NarrowOrigin := @exercise_5_5_3
abbrev ConcatenateFine := @exercise_5_5_5
abbrev SpliceGauges := @p160_l52
abbrev JoinedPartition := @exercise_5_5_6
abbrev FailedSplice := @exercise_5_5_6_counterexample
abbrev ProtectiveSplice := @p160_l63
abbrev SplitAtCut := @exercise_5_5_7

end
end Bartle.RealAnalysis.Chapter05

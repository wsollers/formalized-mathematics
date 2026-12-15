import Bartle.RealAnalysis.Chapter05.Extension

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set

structure Panel where
  l : ℝ
  r : ℝ
  tag : ℝ
abbrev Panel.span (I : Panel) := Icc I.l I.r
abbrev Panels := List Panel
inductive definition_5_5_1 : ℝ → ℝ → Panels → Prop
  | single {a b t} : a < b → t ∈ Icc a b → definition_5_5_1 a b [⟨a,b,t⟩]
  | join {a b c P Q} : definition_5_5_1 a c P → definition_5_5_1 c b Q →
      definition_5_5_1 a b (P ++ Q)
abbrev Chain := definition_5_5_1
variable {a b c x t : ℝ} {P Q : Panels} {δ γ : ℝ → ℝ}

theorem chainLt (p : Chain a b P) : a < b := by
  induction p with
  | single h _ => exact h
  | join _ _ l r => exact l.trans r
theorem panelIn (p : Chain a b P) : ∀ I ∈ P, I.l < I.r ∧ I.tag ∈ I.span ∧ I.span ⊆ Icc a b := by
  induction p with
  | single h e => simp [Panel.span,h,e,e.1,e.2]
  | join p q l r =>
    intro I hi
    rcases List.mem_append.mp hi with s|s
    · exact ⟨(l I s).1,(l I s).2.1,(l I s).2.2.trans (Icc_subset_Icc le_rfl (chainLt q).le)⟩
    · exact ⟨(r I s).1,(r I s).2.1,(r I s).2.2.trans (Icc_subset_Icc (chainLt p).le le_rfl)⟩
theorem tagIn (p : Chain a b P) {I : Panel} (hi : I ∈ P) : I.tag ∈ Icc a b :=
  (panelIn p I hi).2.2 (panelIn p I hi).2.1
theorem p157_l27 (p : Chain a b P) :
    P.Pairwise (fun I J => I.r ≤ J.l) ∧ (∀ x, x ∈ Icc a b ↔ ∃ I ∈ P, x ∈ I.span) := by
  induction p with
  | single _ _ => simp [Panel.span]
  | join p q l r =>
    refine ⟨List.pairwise_append.mpr ⟨l.1,r.1,fun I hi J hj => ?_⟩,fun x => ?_⟩
    · have u := panelIn p I hi
      have v := panelIn q J hj
      exact (u.2.2 (right_mem_Icc.mpr u.1.le)).2.trans (v.2.2 (left_mem_Icc.mpr v.1.le)).1
    · rw [← Icc_union_Icc_eq_Icc (chainLt p).le (chainLt q).le,mem_union,l.2,r.2]
      simp only [List.mem_append]
      grind
def p157_l33 (a b c : ℝ) (P : Panels) := ∃ L R, Chain a c L ∧ Chain c b R ∧ P = L ++ R
theorem p157_l35 (p : Chain a b P) (h : c < b) : p157_l33 a b c P ↔ ∃ I ∈ P, I.r = c := by
  have last {u v : ℝ} {S : Panels} (q : Chain u v S) : ∃ I ∈ S, I.r = v := by
    induction q with
    | single _ _ => simp
    | join _ _ _ ih =>
      obtain ⟨I,i,t⟩ := ih
      exact ⟨I,List.mem_append_right _ i,t⟩
  constructor
  · rintro ⟨L,R,l,_,e⟩
    obtain ⟨I,i,t⟩ := last l
    rw [e]; exact ⟨I,List.mem_append_left _ i,t⟩
  induction p with
  | single _ _ => simp [h.ne']
  | @join a b u P Q p q l r =>
    rintro ⟨I,i,e⟩
    rcases List.mem_append.mp i with t|t
    · have w := panelIn p I t
      have k : c ≤ u := e ▸ (w.2.2 (right_mem_Icc.mpr w.1.le)).2
      rcases k.eq_or_lt with k|k
      · rw [k]; exact ⟨P,Q,p,q,rfl⟩
      obtain ⟨L,R,v,w,E⟩ := l k ⟨I,t,e⟩
      exact ⟨L,R ++ Q,v,.join w q,by rw [E,List.append_assoc]⟩
    obtain ⟨L,R,v,w,E⟩ := r h ⟨I,t,e⟩
    exact ⟨P ++ L,R,.join p v,w,by rw [E,List.append_assoc]⟩
abbrev definition_5_5_2_gauge (δ : ℝ → ℝ) (a b : ℝ) := ∀ t ∈ Icc a b, 0 < δ t
abbrev Gauge := definition_5_5_2_gauge
abbrev p157_l58 (δ : ℝ → ℝ) (t : ℝ) := Icc (t-δ t) (t+δ t)
abbrev window := p157_l58
def definition_5_5_2_fine (δ : ℝ → ℝ) (P : Panels) := ∀ I ∈ P, I.span ⊆ window δ I.tag
abbrev Fine := definition_5_5_2_fine
abbrev Admits (δ : ℝ → ℝ) (a b : ℝ) := ∃ P, Chain a b P ∧ Fine δ P
theorem fineAppend : Fine δ (P ++ Q) ↔ Fine δ P ∧ Fine δ Q := by
  simp [Fine,definition_5_5_2_fine,or_imp,forall_and]
theorem oneFine {I : Panel} : Fine δ [I] ↔ I.span ⊆ window δ I.tag := by
  simp [Fine,definition_5_5_2_fine]
theorem singleAdmits (l : a < b) (h : t ∈ Icc a b) (s : Icc a b ⊆ window δ t) : Admits δ a b :=
  ⟨_,.single l h,oneFine.mpr s⟩
theorem glueAdmits (p : Admits δ a c) (q : Admits δ c b) : Admits δ a b := by
  obtain ⟨P,h,f⟩ := p
  obtain ⟨Q,k,g⟩ := q
  exact ⟨_,.join h k,fineAppend.mpr ⟨f,g⟩⟩
theorem figure_5_5_1 (l : a ≤ b) :
    (Icc a b ⊆ window δ t ↔ t-δ t ≤ a ∧ b ≤ t+δ t) ∧
    (Icc a b ⊆ window δ t → b-a ≤ 2*δ t) := by
  have H : Icc a b ⊆ window δ t ↔ t-δ t ≤ a ∧ b ≤ t+δ t :=
    ⟨fun e => ⟨(e (left_mem_Icc.mpr l)).1,(e (right_mem_Icc.mpr l)).2⟩,
      fun e => Icc_subset_Icc e.1 e.2⟩
  exact ⟨H,fun e => by linarith [H.mp e]⟩
theorem inWindow : x ∈ window δ t ↔ |x-t| ≤ δ t := by
  simp only [window,p157_l58,mem_Icc,abs_le]; constructor <;> intro e <;> constructor <;> linarith
theorem lemma_5_5_3 (p : Chain a b P) (s : Fine δ P) (h : x ∈ Icc a b) :
    ∃ I ∈ P, x ∈ I.span ∧ |x-I.tag| ≤ δ I.tag := by
  obtain ⟨I,i,e⟩ := ((p157_l27 p).2 x).mp h
  exact ⟨I,i,e,inWindow.mp (s I i e)⟩
theorem p158_l16 {f e : ℝ → ℝ} (p : ContinuousOn f (Icc a b)) (h : Gauge e a b) :
    ∃ δ, Gauge δ a b ∧ ∀ t ∈ Icc a b, ∀ x ∈ Icc a b, |x-t| ≤ 2*δ t → |f x-f t| < e t := by
  choose! d hd D using fun t ht => (definition_5_1_1 ht).mp (p t ht) _ (h t ht)
  exact ⟨fun t => d t/3,fun t ht => by dsimp; exact div_pos (hd t ht) (by norm_num),
    fun t ht x hx k => D t ht x hx (by dsimp at k; linarith [hd t ht])⟩
theorem example_5_5_4_a (p : Chain a b P) (s : Fine δ P)
    (h : ∀ t ∈ Icc a b, δ t ≤ γ t) : Fine γ P :=
  fun I hi _ hx => inWindow.mpr ((inWindow.mp (s I hi hx)).trans (h I.tag (tagIn p hi)))
theorem example_5_5_4_b (d : Gauge δ a b) (g : Gauge γ a b) :
    Gauge (fun x => min (δ x) (γ x)) a b ∧
    ∀ P, Chain a b P → Fine (fun x => min (δ x) (γ x)) P → Fine δ P ∧ Fine γ P :=
  ⟨fun t ht => lt_min (d t ht) (g t ht),fun _ p s =>
    ⟨example_5_5_4_a p s (fun _ _ => min_le_left _ _),example_5_5_4_a p s (fun _ _ => min_le_right _ _)⟩⟩

abbrev ramp (u k t : ℝ) := if t = 0 then u else k*t
theorem rampGauge {u k : ℝ} (hu : 0 < u) (hk : 0 < k) : Gauge (ramp u k) 0 1 := by
  intro t h
  unfold ramp; split
  · exact hu
  · exact mul_pos hk (lt_of_le_of_ne h.1 (Ne.symm ‹t ≠ 0›))
theorem example_5_5_4_c :
    let δ := ramp (1/10) (1/2)
    Gauge δ 0 1 ∧ (∀ t ∈ Ioc (0:ℝ) 1, window δ t = Icc (t/2) (3*t/2) ∧ 0 ∉ window δ t) ∧
    ∀ P, Chain 0 1 P → Fine δ P → ∀ I ∈ P, 0 ∈ I.span → I.tag = 0 := by
  refine ⟨rampGauge (by norm_num) (by norm_num),fun t h => ?_,fun P p s I hi hx => ?_⟩
  · simp only [window,p157_l58,ramp,if_neg h.1.ne',mem_Icc]
    exact ⟨by congr 1 <;> ring,fun e => by linarith [h.1,e.1]⟩
  · by_contra e
    have l := (s I hi hx).1
    simp only [ramp,if_neg e] at l
    linarith [lt_of_le_of_ne (tagIn p hi).1 (Ne.symm e)]
abbrev tent (t : ℝ) := if t = 0 ∨ t = 1 then 1/10 else if t ≤ 1/2 then t/2 else (1-t)/2
theorem exercise_5_5_4_a (h : t ∈ Ioc (0:ℝ) (1/2)) :
    window tent t = Icc (t/2) (3*t/2) ∧ window tent t ⊆ Ioc 0 (3/4) := by
  have e : tent t = t/2 := by unfold tent; rw [if_neg (not_or.mpr ⟨h.1.ne',by linarith [h.2]⟩),if_pos h.2]
  simp only [window,p157_l58,e]
  refine ⟨by congr 1 <;> ring,fun x hx => ?_⟩
  constructor <;> linarith [h.1,h.2,hx.1,hx.2]
theorem exercise_5_5_4_b (h : t ∈ Ioo (1/2:ℝ) 1) :
    window tent t = Icc (-1/2+3*t/2) (1/2+t/2) ∧ window tent t ⊆ Ioo (1/4) 1 := by
  have e : tent t = (1-t)/2 := by unfold tent; rw [if_neg (not_or.mpr ⟨by linarith [h.1],h.2.ne⟩),if_neg (not_le.mpr h.1)]
  simp only [window,p157_l58,e]
  refine ⟨by congr 1 <;> ring,fun x hx => ?_⟩
  constructor <;> linarith [h.1,h.2,hx.1,hx.2]
theorem example_5_5_4_d : Gauge tent 0 1 ∧ ∀ P, Chain 0 1 P → Fine tent P →
    ∀ I ∈ P, (0 ∈ I.span → I.tag = 0) ∧ (1 ∈ I.span → I.tag = 1) := by
  constructor
  · intro t h; unfold tent; simp only [mem_Icc] at h; split_ifs <;> grind
  · intro P p s I hi
    have e := tagIn p hi
    have H (x : ℝ) (h : x ∈ I.span) := inWindow.mp (s I hi h)
    constructor <;> intro h <;> specialize H _ h <;> simp only [mem_Icc] at e <;>
      rw [abs_le] at H <;> unfold tent at H <;> split_ifs at H <;> grind

abbrev CutCharacterization := @p157_l35
abbrev TaggedPartition := @definition_5_5_1
abbrev UntaggedCells := @p157_l27
abbrev InteriorCut := @p157_l33
abbrev PositiveGauge := @definition_5_5_2_gauge
abbrev GaugeWindow := @p157_l58
abbrev GaugeFine := @definition_5_5_2_fine
abbrev WindowEndpoints := @figure_5_5_1
abbrev NearbyTag := @lemma_5_5_3
abbrev ContinuityGauge := @p158_l16
abbrev LargerGauge := @example_5_5_4_a
abbrev MinimumGauge := @example_5_5_4_b
abbrev ForcedLeftTag := @example_5_5_4_c
abbrev LeftTentWindow := @exercise_5_5_4_a
abbrev RightTentWindow := @exercise_5_5_4_b
abbrev BothTagsForced := @example_5_5_4_d

end
end Bartle.RealAnalysis.Chapter05

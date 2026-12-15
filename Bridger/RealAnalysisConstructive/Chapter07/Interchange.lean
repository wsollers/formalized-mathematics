import Bridger.RealAnalysisConstructive.Chapter07.Peaks
import Bridger.RealAnalysisConstructive.Chapter06.Parameters

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Set Filter Topology Chapter03 Chapter04 Chapter05 Chapter06
variable {u v : FS} {S : Set ℝ} {f g : ℝ → ℝ} {a b p x y e L : ℝ}

theorem proposition_7_2_1_hint (s : OrdConnected S) (c : UC f S) (d : UC g S)
    (i : x ∈ S) (j : y ∈ S) (h : ∀ z ∈ S, |f z-g z| ≤ e) :
    |area f x y-area g x y| ≤ e*|y-x| := by
  have r {x y} (i : x ∈ S) (j : y ∈ S) (o : x ≤ y) :
      |area f x y-area g x y| ≤ e*(y-x) := by
    have A := (p156_l04.mp c).continuousOn.mono (s.out i j)
    have B := (p156_l04.mp d).continuousOn.mono (s.out i j)
    rw [← areaSub o A B]
    exact areaBound o (A.sub B) fun z l => h z (s.out i j l)
  rcases le_total x y with o|o
  · rw [abs_of_nonneg (sub_nonneg.mpr o)]; exact r i j o
  rw [areaFlip _ y x,areaFlip _ y x,neg_sub_neg,abs_sub_comm,abs_sub_comm y,
    abs_of_nonneg (sub_nonneg.mpr o)]; exact r j i o

theorem proposition_7_2_1_2 (s : OrdConnected S) (w : S ⊆ Icc a b)
    (c : ∀ n, UC (u n) S) {N} (t : Rate u f S N) (i : p ∈ S) :
    Rate (fun n => area (u n) p) (area f p) S (fun e => N (e/(b-a))) := by
  intro e q n l x j
  rcases (w i).1.trans (w i).2 |>.eq_or_lt with r|r
  · have z : x = p := by linarith [(w i).1,(w i).2,(w j).1,(w j).2]
    simpa [z,areaSelf] using q.le
  have A := div_pos q (sub_pos.mpr r)
  apply (proposition_7_2_1_hint s (c n) (theorem_7_1_13 (rate_iff.mpr ⟨N,t⟩) c)
    i j (t _ A n l)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr r)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
    constructor <;> linarith [(w i).1,(w i).2,(w j).1,(w j).2])) q.le

lemma primitiveU (s : OrdConnected S) (w : S ⊆ Icc a b) (c : ∀ n, UC (u n) S)
    (h : U u f S) (i : p ∈ S) : U (fun n => area (u n) p) (area f p) S := by
  obtain ⟨N,t⟩ := rate_iff.mp h
  exact rate_iff.mpr ⟨_,proposition_7_2_1_2 s w c t i⟩

theorem proposition_7_2_1_1 (c : ∀ n, UC (u n) (Icc a b)) (h : U u f (Icc a b))
    (i : p ∈ Icc a b) (j : x ∈ Icc a b) :
    Lim (fun n => area (u n) p x) (area f p x) :=
  point (primitiveU ordConnected_Icc Subset.rfl c h i) x j

abbrev exercise_7_2_1_a := @proposition_7_2_1_1
abbrev exercise_7_2_1_b := @proposition_7_2_1_2

def p251_l68 (u : FS) (a : ℝ) := ∀ e > 0, ∃ C ≥ a, ∀ x > C, ∀ y > C, ∀ n,
  |area (u n) x y| ≤ e

theorem proposition_7_2_3 (c : ∀ n, LocalUC (u n) (Ici a))
    (h : ∀ b ≥ a, U u f (Icc a b)) (w : p251_l68 u a) :
    ∃ s L, (∀ n, Upper (u n) a (s n)) ∧ Upper f a L ∧ Lim s L := by
  have t (x : ℝ) (i : a ≤ x) : Lim (fun n => area (u n) a x) (area f a x) :=
    proposition_7_2_1_1 (fun n => c n (mem_Ici.mpr le_rfl) (mem_Ici.mpr i)) (h x i) (left_mem_Icc.mpr i) (right_mem_Icc.mpr i)
  have R (e : ℝ) (p : 0 < e) : ∃ C ≥ a, ∀ x > C, ∀ y > C,
      (∀ n, |area (u n) a x-area (u n) a y| ≤ e) ∧ |area f a x-area f a y| ≤ e := by
    obtain ⟨C,q,r⟩ := w _ p
    refine ⟨C,q,fun x i y j => ?_⟩
    have A := q.trans i.le; have B := q.trans j.le
    have d (n) : |area (u n) a x-area (u n) a y| ≤ e := by
      rw [← localCut ordConnected_Ici (c n) (mem_Ici.mpr le_rfl) (mem_Ici.mpr A) (mem_Ici.mpr B),add_sub_cancel_left]; exact r y j x i n
    exact ⟨d,le_of_tendsto ((t x A).sub (t y B)).abs (Eventually.of_forall d)⟩
  have H (n) : AtRight (u n) a := by
    apply smallIff.mp; intro e p
    obtain ⟨C,_,r⟩ := R _ (half_pos p)
    exact ⟨Ioi C,Ioi_mem_atTop _,fun x i y j => ((r x i y j).1 n).trans_lt (half_lt_self p)⟩
  have G : AtRight f a := by
    apply smallIff.mp; intro e p
    obtain ⟨C,_,r⟩ := R _ (half_pos p)
    exact ⟨Ioi C,Ioi_mem_atTop _,fun x i y j => (r x i y j).2.trans_lt (half_lt_self p)⟩
  choose s k using H
  obtain ⟨L,l⟩ := G
  refine ⟨s,L,k,l,Metric.tendsto_atTop.mpr fun e p => ?_⟩
  obtain ⟨C,q,r⟩ := R (e/4) (by positivity)
  have i := lt_add_one C
  obtain ⟨N,v⟩ := Metric.tendsto_atTop.mp (t _ (q.trans i.le)) (e/4) (by positivity)
  refine ⟨N,fun n j => ?_⟩
  have A := le_of_tendsto ((k n).sub_const (area (u n) a (C+1))).abs
    ((eventually_gt_atTop C).mono fun y m => (r y m _ i).1 n)
  have B := le_of_tendsto (l.sub_const (area f a (C+1))).abs
    ((eventually_gt_atTop C).mono fun y m => (r y m _ i).2)
  have D := v n j
  rw [Real.dist_eq,abs_lt] at D ⊢
  constructor <;> linarith [abs_le.mp A,abs_le.mp B]

theorem corollary_7_2_4_hint (c : ∀ n, LocalUC (u n) (Ici a)) (d : LocalUC g (Ici a))
    (k : ∀ n x, a ≤ x → |u n x| ≤ g x) (l : AtRight g a) : p251_l68 u a := by
  intro e p
  obtain ⟨V,h,r⟩ := smallIff.mpr l e p
  obtain ⟨C,t⟩ := eventually_atTop.mp (show ∀ᶠ x in atTop, x ∈ V from h)
  refine ⟨max C a,le_max_right _ _,fun x i y j n => ?_⟩
  have A := (max_lt_iff.mp i).2.le; have B := (max_lt_iff.mp j).2.le
  have w := p197_l19 ordConnected_Ici (c n) d (mem_Ici.mpr le_rfl) (mem_Ici.mpr B) (mem_Ici.mpr A) (k n)
  rw [← localCut ordConnected_Ici (c n) (mem_Ici.mpr le_rfl) (mem_Ici.mpr B) (mem_Ici.mpr A),add_sub_cancel_left] at w
  exact w.trans (r y (t y (max_lt_iff.mp j).1.le) x (t x (max_lt_iff.mp i).1.le)).le

theorem corollary_7_2_4 (c : ∀ n, LocalUC (u n) (Ici a))
    (h : ∀ b ≥ a, U u f (Icc a b)) (d : LocalUC g (Ici a))
    (k : ∀ n x, a ≤ x → |u n x| ≤ g x) (l : AtRight g a) :
    ∃ s L, (∀ n, Upper (u n) a (s n)) ∧ Upper f a L ∧ Lim s L :=
  proposition_7_2_3 c h (corollary_7_2_4_hint c d k l)

abbrev exercise_7_2_7 := @corollary_7_2_4

theorem p253_l32 : (∀ n : ℕ, UD (fun _ => (n:ℝ)) (fun _ => 0) univ) ∧
    ¬∃ z, Lim (fun n => (n:ℝ)) z := by
  refine ⟨fun n => smoothD ordConnected_univ (fun _ _ => hasDerivAt_const _ _) (constantUC _ _),?_⟩
  rintro ⟨z,l⟩; exact not_tendsto_atTop_of_tendsto_nhds l tendsto_natCast_atTop_atTop

theorem p253_l49 (s : OrdConnected S) (d : UD f g S) (i : p ∈ S) (j : x ∈ S) :
    f x = f p+area g p x := by rw [corollary_6_3_6 s d i j]; ring

theorem theorem_7_2_5 (s : OrdConnected S) (w : S ⊆ Icc a b) (d : ∀ n, UD (u n) (v n) S)
    (h : U v g S) (i : p ∈ S) (l : Lim (fun n => u n p) L) :
    U u (fun x => L+area g p x) S ∧ UD (fun x => L+area g p x) g S := by
  have c := fun n => proposition_6_1_11 (d n)
  constructor
  · intro e q
    obtain ⟨K,t⟩ := primitiveU s w c h i _ (half_pos q)
    obtain ⟨N,r⟩ := Metric.tendsto_atTop.mp l _ (half_pos q)
    refine ⟨max K N,fun n j x k => ?_⟩
    have A := r n (by omega); rw [Real.dist_eq,abs_lt] at A
    rw [p253_l49 s (d n) i k,abs_le]
    constructor <;> linarith [abs_le.mp (t n (by omega) x k)]
  have A := theorem_6_3_1 s (theorem_7_1_13 h c) i
  simpa [UD,definition_6_1_4,proposition_6_1_3_2,DR,definition_6_1_9,dq,definition_6_1_1] using A

theorem corollary_7_2_6 (s : OrdConnected S) (w : S ⊆ Icc a b) (d : ∀ n, UD (u n) (v n) S)
    (k : U u f S) (h : U v g S) : UD f g S := by
  rcases S.eq_empty_or_nonempty with rfl|⟨p,i⟩
  · exact fun _ _ => ⟨1,one_pos,by simp⟩
  obtain ⟨t,r⟩ := theorem_7_2_5 s w d h i (point k p i)
  have E (x) (j : x ∈ S) := tendsto_nhds_unique (point k x j) (point t x j)
  intro e q
  obtain ⟨D,l,A⟩ := r _ q
  refine ⟨D,l,fun x a y b n z => ?_⟩
  unfold dq definition_6_1_1; rw [E _ a,E _ b]; exact A x a y b n z

abbrev exercise_7_2_6 := @corollary_7_2_6

abbrev IntegralErrorHint := @proposition_7_2_1_hint
abbrev PrimitiveRate := @proposition_7_2_1_2
abbrev PrimitivePointwise := @proposition_7_2_1_1
abbrev IntegratedValues := @exercise_7_2_1_a
abbrev IntegratedRate := @exercise_7_2_1_b
abbrev UniformIntegralTail := @p251_l68
abbrev InfiniteInterchange := @proposition_7_2_3
abbrev DominationHint := @corollary_7_2_4_hint
abbrev DominatedIntegralLimit := @corollary_7_2_4
abbrev DominationExercise := @exercise_7_2_7
abbrev EscapingConstants := @p253_l32
abbrev AnchoredPrimitive := @p253_l49
abbrev DerivativeInterchange := @theorem_7_2_5
abbrev BothUniform := @corollary_7_2_6
abbrev DerivativeLimitExercise := @exercise_7_2_6

end
end Bridger.RealAnalysisConstructive.Chapter07

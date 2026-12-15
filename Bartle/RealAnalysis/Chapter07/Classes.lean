import Bartle.RealAnalysis.Chapter07.Criterion
import Bartle.RealAnalysis.Chapter05.Interpolation
import Bartle.RealAnalysis.Chapter05.Jumps
import Mathlib.Order.Interval.Set.OrdConnectedComponent

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Set Filter Topology MeasureTheory
open scoped Classical
variable {a b c d e u v x L K : ℝ} {P Q : Panels} {f g : ℝ → ℝ}

abbrev elementary (I : Set ℝ) := I.indicator (fun _ => (1:ℝ))

theorem lemma_7_2_4 (ac : a ≤ c) (cd : c ≤ d) (db : d ≤ b)
    {I : Set ℝ} (l : Ioo c d ⊆ I) (r : I ⊆ Icc c d) : HasR (elementary I) a b (d-c) := by
  apply exercise_7_1_14 (boxR ac cd db)
  apply (show ({c,d} : Set ℝ).Finite by simp).subset
  rintro x ⟨_,h⟩
  by_contra n
  have w : x ∈ I ↔ x ∈ Icc c d := ⟨fun i => r i,fun i => l (by
    simp at n; exact ⟨lt_of_le_of_ne i.1 (Ne.symm n.1),lt_of_le_of_ne i.2 n.2⟩)⟩
  simp [elementary,indicator,box,w] at h

theorem hint_7_2_5 {D : Set ℝ} {T : Set (Set ℝ)} (t : T.Finite)
    (o : ∀ I ∈ T, OrdConnected I) (w : ⋃₀ T = D) :
    ∃ A : Finset (Set ℝ), (∀ I ∈ A, I.Nonempty ∧ OrdConnected I ∧ I ⊆ D) ∧
      ∀ x ∈ D, ∃! I, I ∈ A ∧ x ∈ I := by
  let C := ordConnectedComponent D
  have h : (C '' D).Finite := by
    let B (I : Set ℝ) := if hi : I.Nonempty then C hi.choose else ∅
    apply (t.image B).subset
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨I,i,j⟩ := (show x ∈ ⋃₀ T by rwa [w])
    have ne : I.Nonempty := ⟨x,j⟩
    have oi := o I i
    refine ⟨I,i,?_⟩
    rw [show B I = C ne.choose by simp [B,ne]]
    apply ordConnectedComponent_eq
    exact (oi.uIcc_subset ne.choose_spec j).trans (by rw [← w]; exact subset_sUnion_of_mem i)
  refine ⟨h.toFinset,?_,fun x hx => ?_⟩
  · intro I i
    obtain ⟨x,hx,rfl⟩ := h.mem_toFinset.mp i
    exact ⟨nonempty_ordConnectedComponent.mpr hx,inferInstance,ordConnectedComponent_subset⟩
  refine ⟨C x,⟨h.mem_toFinset.mpr ⟨x,hx,rfl⟩,self_mem_ordConnectedComponent.mpr hx⟩,?_⟩
  rintro I ⟨i,k⟩
  obtain ⟨y,_,rfl⟩ := h.mem_toFinset.mp i
  exact ordConnectedComponent_eq k

theorem exercise_7_2_5 (h : Steps f (Icc a b)) :
    ∃ (V : Finset ℝ) (A : ℝ → Finset (Set ℝ)),
      (∀ y ∈ V, ∀ I ∈ A y, I.Nonempty ∧ OrdConnected I ∧ I ⊆ Icc a b) ∧
      EqOn (fun x => ∑ y ∈ V, y * ∑ I ∈ A y, elementary I x) f (Icc a b) := by
  obtain ⟨_,v,H⟩ := p153_l05.mp h
  have pieces (y : ℝ) (hy : y ∈ f '' Icc a b) : ∃ A : Finset (Set ℝ),
      (∀ I ∈ A, I.Nonempty ∧ OrdConnected I ∧ I ⊆ {x | x ∈ Icc a b ∧ f x = y}) ∧
      ∀ x ∈ {x | x ∈ Icc a b ∧ f x = y}, ∃! I, I ∈ A ∧ x ∈ I := by
    obtain ⟨T,t,_,o,w⟩ := H y hy
    exact hint_7_2_5 t o w
  choose! A B D using pieces
  refine ⟨v.toFinset,A,fun y hy I i => ?_,fun x hx => ?_⟩
  · obtain ⟨n,o,s⟩ := B y (v.mem_toFinset.mp hy) I i
    exact ⟨n,o,fun _ k => (s k).1⟩
  dsimp only
  have hy := mem_image_of_mem f hx
  rw [Finset.sum_eq_single_of_mem (f x) (v.mem_toFinset.mpr hy)]
  · obtain ⟨I,⟨i,k⟩,z⟩ := D _ hy x ⟨hx,rfl⟩
    rw [Finset.sum_eq_single_of_mem I i,elementary,indicator_of_mem k,mul_one]
    exact fun J j n => indicator_of_notMem (fun s => n (z J ⟨j,s⟩)) _
  intro y i n
  rw [Finset.sum_eq_zero (fun I k => indicator_of_notMem (fun j =>
    n (((B y (v.mem_toFinset.mp i) I k).2.2 j).2.symm)) _),mul_zero]

theorem intervalStep {I : Set ℝ} (n : I.Nonempty) (o : OrdConnected I) (s : I ⊆ Icc a b) :
    HasR (elementary I) a b (sSup I-sInf I) := by
  have L := bddBelow_Icc.mono s
  have U := bddAbove_Icc.mono s
  apply lemma_7_2_4 (le_csInf n fun _ i => (s i).1) (csInf_le_csSup n L U)
    (csSup_le n fun _ i => (s i).2) _ (subset_Icc_csInf_csSup L U)
  rintro x ⟨l,r⟩
  obtain ⟨u,i,h⟩ := exists_lt_of_csInf_lt n l
  obtain ⟨v,j,k⟩ := exists_lt_of_lt_csSup n r
  exact o.out i j ⟨h.le,k.le⟩

theorem p217_l27 (A : Finset (Set ℝ)) (k : Set ℝ → ℝ)
    (h : ∀ I ∈ A, I.Nonempty ∧ OrdConnected I ∧ I ⊆ Icc a b) :
    HasR (fun x => ∑ I ∈ A, k I*elementary I x) a b (∑ I ∈ A, k I*(sSup I-sInf I)) :=
  exercise_7_1_7 A k _ _ (fun I i => intervalStep (h I i).1 (h I i).2.1 (h I i).2.2)

theorem theorem_7_2_5 (h : Steps f (Icc a b)) : R f a b := by
  obtain ⟨V,A,B,E⟩ := exercise_7_2_5 h
  have G (y) (i : y ∈ V) : HasR (fun x => ∑ I ∈ A y, elementary I x) a b
      (∑ I ∈ A y, (sSup I-sInf I)) := by simpa using p217_l27 _ (fun _ => 1) (B y i)
  exact ⟨_,(exercise_7_1_7 V id _ _ G).congr E⟩

theorem theorem_7_2_6 (l : a < b) (h : ContinuousOn f (Icc a b)) : R f a b := by
  apply (theorem_7_2_3 l).2
  intro ε he
  let t := ε/(3*(b-a))
  have ht : 0 < t := div_pos he (by linarith)
  obtain ⟨s,A,D⟩ := theorem_5_4_10 l.le h ht
  obtain ⟨L,H⟩ := theorem_7_2_5 A
  refine ⟨_,_,_,_,H.sub (example_7_1_3_a t a b),theorem_7_1_4_b H (example_7_1_3_a t a b),?_,?_⟩
  · intro x hx; constructor <;> linarith [abs_lt.mp (D x hx)]
  have E : t*(b-a) = ε/3 := by unfold t; field_simp [sub_ne_zero.mpr l.ne']
  linarith

theorem p218_l33 (m : MonotoneOn f (Icc a b)) {Y : Set (Set ℝ)}
    (O : ∀ I ∈ Y, OrdConnected I) (D : Y.PairwiseDisjoint id) (h : f '' Icc a b ⊆ ⋃₀ Y) :
    (∀ I ∈ Y, OrdConnected (Icc a b ∩ f ⁻¹' I)) ∧
    ∀ x ∈ Icc a b, ∃! I, I ∈ Y ∧ f x ∈ I := by
  constructor
  · intro I i
    rw [ordConnected_iff]
    rintro x ⟨hx,u⟩ y ⟨hy,v⟩ l z hz
    have w := ordConnected_Icc.out hx hy hz
    exact ⟨w,(O I i).out u v ⟨m hx w hz.1,m w hy hz.2⟩⟩
  intro x hx
  obtain ⟨I,i,k⟩ := h (mem_image_of_mem _ hx)
  exact ⟨I,⟨i,k⟩,fun J j => by_contra fun n => disjoint_left.mp (D j.1 i n) j.2 k⟩

theorem theorem_7_2_7 (l : a < b) (m : p161_l32 f (Icc a b)) : R f a b := by
  refine ⟨_,regularHasR l ⟨⟨|f a|+|f b|+1,by positivity,?_⟩,?_⟩⟩
  · intro x hx
    have ha := left_mem_Icc.mpr l.le
    have hb := right_mem_Icc.mpr l.le
    rcases m with m|m <;> rw [abs_le] <;> constructor <;>
      linarith [m ha hx hx.1,m hx hb hx.2,le_abs_self (f a),neg_le_abs (f a),
        le_abs_self (f b),neg_le_abs (f b),abs_nonneg (f a),abs_nonneg (f b)]
  have N := (theorem_5_6_4 m).measure_zero volume
  rw [ae_iff]
  apply measure_mono_null _ N
  rintro x h
  simp only [mem_setOf_eq,_root_.not_imp] at h
  exact ⟨Ioo_subset_Icc_self h.1,fun C => h.2 (C.continuousAt (Icc_mem_nhds h.1.1 h.1.2))⟩

theorem corollary_7_2_9 (h : R f a b) (ac : a ≤ c) (cd : c < d) (db : d ≤ b) : R f c d := by
  obtain ⟨⟨M,p,B⟩,A⟩ := regular (by linarith) h
  exact ⟨_,regularHasR cd ⟨⟨M,p,fun x hx => B x (Icc_subset_Icc ac db hx)⟩,
    A.mono fun _ t hx => t (Ioo_subset_Ioo ac db hx)⟩⟩

theorem glue (ac : a < c) (cb : c < b) (h : R f a c) (k : R f c b) : R f a b := by
  obtain ⟨⟨M,p,B⟩,A⟩ := regular ac h
  obtain ⟨⟨N,q,D⟩,C⟩ := regular cb k
  refine ⟨_,regularHasR (ac.trans cb) ⟨⟨max M N,lt_max_of_lt_left p,?_⟩,?_⟩⟩
  · intro x hx
    rcases le_total x c with l|l
    · exact le_max_of_le_left (B _ ⟨hx.1,l⟩)
    exact le_max_of_le_right (D _ ⟨l,hx.2⟩)
  filter_upwards [A,C,volume.ae_ne c] with x u v n hx
  exact n.lt_or_gt.elim (fun r => u ⟨hx.1,r⟩) fun r => v ⟨r,hx.2⟩

theorem theorem_7_2_8 (ac : a < c) (cb : c < b) :
    R f a b ↔ R f a c ∧ R f c b ∧ J f a b = J f a c+J f c b := by
  constructor
  · intro h
    have A := corollary_7_2_9 h le_rfl ac cb.le
    have B := corollary_7_2_9 h ac.le cb le_rfl
    exact ⟨A,B,(intervalIntegral.integral_add_adjacent_intervals (ii ac A) (ii cb B)).symm⟩
  exact fun h => glue ac cb h.1 h.2.1

theorem joined (ac : a < c) (cb : c < b) (h : HasR f a c L) (k : HasR f c b K) :
    HasR f a b (L+K) := by
  have H := glue ac cb ⟨_,h⟩ ⟨_,k⟩
  rw [← HasR.val ac h,← HasR.val cb k,← ((theorem_7_2_8 ac cb).mp H).2.2]
  exact value (ac.trans cb) H

theorem p219_l24 (f : ℝ → ℝ) (ac : a < c) (cb : c < b) (t : x ∈ Icc a b)
    (B : ∀ y ∈ Icc a b, |f y| ≤ K) :
    |S f [⟨a,b,x⟩]-S f [⟨a,c,c⟩]-S f [⟨c,b,c⟩]| ≤ 2*K*(b-a) := by
  simp only [sOne]
  rw [show f x*(b-a)-f c*(c-a)-f c*(b-c) = (f x-f c)*(b-a) by ring,abs_mul,
    abs_of_pos (sub_pos.mpr (ac.trans cb))]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_sub (f x) (f c),B x t,B c ⟨ac.le,cb.le⟩]) (by linarith)

theorem exercise_7_2_14 (p : Chain a b P) (h : ∀ I ∈ P, R f I.l I.r) :
    HasR f a b (P.map (fun I => J f I.l I.r)).sum := by
  induction p with
  | single l _ => simp; exact value l (h _ (.head _))
  | join p q L R =>
    rw [List.map_append,List.sum_append]
    exact joined (chainLt p) (chainLt q) (L fun _ i => h _ (List.mem_append_left _ i))
      (R fun _ i => h _ (List.mem_append_right _ i))

theorem corollary_7_2_10 (p : Chain a b P) (h : R f a b) :
    (∀ I ∈ P, R f I.l I.r) ∧ J f a b = (P.map fun I => J f I.l I.r).sum := by
  have H (I) (i : I ∈ P) : R f I.l I.r := by
    obtain ⟨l,_,s⟩ := panelIn p I i
    exact corollary_7_2_9 h (s (left_mem_Icc.mpr l.le)).1 l (s (right_mem_Icc.mpr l.le)).2
  exact ⟨H,HasR.val (chainLt p) (exercise_7_2_14 p H)⟩

def Oriented (f : ℝ → ℝ) (a b : ℝ) := a = b ∨ R f (min a b) (max a b)

theorem definition_7_2_11 (f : ℝ → ℝ) (a b : ℝ) : J f b a = -J f a b ∧ J f a a = 0 :=
  ⟨intervalIntegral.integral_symm a b,intervalIntegral.integral_same⟩

theorem orientedRegular : Oriented f a b ↔ Regular f (min a b) (max a b) := by
  by_cases e : a = b
  · subst b
    simp only [Oriented,true_or,min_self,max_self,true_iff]
    exact ⟨⟨|f a|+1,by positivity,by simp⟩,by simp⟩
  rw [Oriented,or_iff_right e]
  have h := min_lt_max.mpr e
  exact ⟨regular h,fun H => ⟨_,regularHasR h H⟩⟩

theorem orientedSymm (h : Oriented f a b) : Oriented f b a := by
  simpa [Oriented,min_comm,max_comm,eq_comm] using h

theorem theorem_7_2_12 (h : Oriented f a c) (k : Oriented f c b) :
    Oriented f a b ∧ J f a b = J f a c+J f c b := by
  obtain ⟨⟨M,p,B⟩,A⟩ := orientedRegular.mp h
  obtain ⟨⟨N,q,D⟩,C⟩ := orientedRegular.mp k
  have T {u v : ℝ} (g : Oriented f u v) : IntervalIntegrable f volume u v :=
    (regularII (min_le_max) (orientedRegular.mp g)).mono_set (by simp [uIcc])
  refine ⟨orientedRegular.mpr ⟨⟨max M N,lt_max_of_lt_left p,?_⟩,?_⟩,
    (intervalIntegral.integral_add_adjacent_intervals (T h) (T k)).symm⟩
  · intro x hx
    have t : x ∈ Icc (min a c) (max a c) ∨ x ∈ Icc (min c b) (max c b) := by
      simp only [mem_Icc] at *; grind
    exact t.elim (fun r => le_max_of_le_left (B _ r)) (fun r => le_max_of_le_right (D _ r))
  filter_upwards [A,C,volume.ae_ne c] with x u v n hx
  apply Or.elim (show x ∈ Ioo (min a c) (max a c) ∨ x ∈ Ioo (min c b) (max c b) from
    by simp only [mem_Ioo] at *; grind) u v

theorem p220_l32 (f : ℝ → ℝ) (a b c : ℝ) :
    let D := fun x y z => J f x y + J f y z + J f z x
    D b c a = D a b c ∧ D c a b = D a b c ∧ D b a c = -D a b c ∧
    D a c b = -D a b c ∧ D c b a = -D a b c := by
  dsimp only
  rw [(definition_7_2_11 f a b).1,(definition_7_2_11 f b c).1,(definition_7_2_11 f c a).1]
  split_ands <;> ring

abbrev EndpointIndependentLength := @lemma_7_2_4
abbrev StepIntegrability := @theorem_7_2_5
abbrev ElementaryStep := @elementary
abbrev StepIntegralFormula := @p217_l27
abbrev ContinuousIntegrability := @theorem_7_2_6
abbrev MonotoneIntegrability := @theorem_7_2_7
abbrev MonotoneBands := @p218_l33
abbrev IntegralAdditivity := @theorem_7_2_8
abbrev CrossingCellError := @p219_l24
abbrev RestrictRiemann := @corollary_7_2_9
abbrev FiniteCutAdditivity := @corollary_7_2_10
abbrev OrientedIntegral := @definition_7_2_11
abbrev AnyTwoIntervals := @theorem_7_2_12
abbrev CyclicIntegralSum := @p220_l32
abbrev ElementaryExpansion := @exercise_7_2_5
abbrev GlueAllCells := @exercise_7_2_14
abbrev DisjointFiberPieces := @hint_7_2_5

end
end Bartle.RealAnalysis.Chapter07

import Bartle.RealAnalysis.Chapter10.GaugeIntegral

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Filter Topology
open scoped Classical
variable {a b c t : ℝ} {P Q : Panels} {δ : ℝ → ℝ}

theorem exercise_10_1_1_d {r : ℕ → ℝ} (h : ∀ n, r n ∈ Icc (0:ℝ) 1) (d : Gauge δ 0 1)
    (i : ∀ n : ℕ, 1 ≤ n → δ (r n) = 1/2^(n+2)) : sInf (δ '' Icc 0 1) = 0 := by
  have lo : 0 ∈ lowerBounds (δ '' Icc 0 1) := by rintro _ ⟨x,hx,rfl⟩; exact (d x hx).le
  apply le_antisymm _ (le_csInf (show (δ '' Icc 0 1).Nonempty from ⟨_,_,h 1,rfl⟩) lo)
  have T := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply ge_of_tendsto (T.comp (tendsto_add_atTop_nat 2))
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa [Function.comp_def,one_div,inv_pow,i n hn] using csInf_le ⟨_,lo⟩ (mem_image_of_mem δ (h n))

def hits (P : Panels) (t : ℝ) := (P.filter fun I => decide (t ∈ I.span)).length

theorem incidence (p : Chain a b P) (t : ℝ) :
    hits P t ≤ (if a < t ∧ t ≤ b then 1 else 0)+(if a ≤ t ∧ t < b then 1 else 0) := by
  induction p with
  | single l i => simp [hits,Panel.span]; split_ifs <;> grind
  | @join a b c P Q p q i j =>
    have l := chainLt p; have r := chainLt q
    rw [show hits (P ++ Q) t = hits P t + hits Q t by simp [hits]]
    split_ifs at * <;> grind

theorem exercise_10_1_2_a (p : Chain a b P) (t : ℝ) : hits P t ≤ 2 :=
  (incidence p t).trans (by split_ifs <;> decide)

theorem hint_10_1_2_b :
    let P : Panels := [⟨0,1,1⟩,⟨1,2,1⟩,⟨2,3,3⟩,⟨3,4,3⟩]
    Chain 0 4 P ∧ ∀ I ∈ P, hits P I.tag = 2 := by
  exact ⟨.join (p207_l23 (by norm_num) (by norm_num)) (p207_l23 (by norm_num) (by norm_num)),
    by norm_num [hits,Panel.span]⟩

theorem exercise_10_1_2_b : ∃ P, Chain 0 4 P ∧ ∀ I ∈ P, hits P I.tag = 2 := ⟨_,hint_10_1_2_b⟩

theorem uncons (p : Chain a b P) : ∃ t c Q, a < c ∧ t ∈ Icc a c ∧ Path c b Q ∧ P = ⟨a,c,t⟩ :: Q := by
  induction p with
  | single l t => exact ⟨_,_,[],l,t,.inr ⟨rfl,rfl⟩,rfl⟩
  | join p q i _ => obtain ⟨_,_,_,l,t,u,rfl⟩ := i; exact ⟨_,_,_,l,t,u.join (.inl q),rfl⟩

theorem hint_10_1_3_a (l : a < c) (r : c < b) (d : Fine δ [⟨a,c,c⟩,⟨c,b,c⟩]) :
    Fine δ [⟨a,b,c⟩] ∧ ∀ f, S f [⟨a,b,c⟩] = S f [⟨a,c,c⟩,⟨c,b,c⟩] := by
  refine ⟨oneFine.mpr ?_,fun f => by simp [S]; ring⟩
  change Icc a b ⊆ window δ c; rw [← Icc_union_Icc_eq_Icc l.le r.le]
  exact union_subset (d ⟨a,c,c⟩ (by simp)) (d ⟨c,b,c⟩ (by simp))

theorem exercise_10_1_3_a_corrected (p : Chain a b P) (d : Fine δ P) : ∃ Q, Chain a b Q ∧ Fine δ Q ∧
    (Q.map Panel.tag).Nodup ∧ ∀ f, S f Q = S f P := by
  generalize hn : P.length = n
  induction n using Nat.strong_induction_on generalizing a b P with
  | h n ih =>
    obtain ⟨t,c,U,l,h,q,rfl⟩ := uncons p
    rcases q with q|⟨rfl,rfl⟩
    case inr => exact ⟨_,p,d,by simp,fun _ => rfl⟩
    obtain ⟨i,j⟩ := fineAppend.mp (show Fine δ ([⟨a,c,t⟩] ++ U) from d)
    obtain ⟨V,v,k,w,E⟩ := ih U.length (by simp at hn; omega) q j rfl
    obtain ⟨u,x,T,r,s,z,rfl⟩ := uncons v
    have J : Fine δ [⟨c,x,u⟩] ∧ Fine δ T := fineAppend.mp k
    by_cases e : t = u
    · have o : t = c := le_antisymm h.2 (e.symm ▸ s.1)
      subst u; subst t
      obtain ⟨m,M⟩ := hint_10_1_3_a l r (fineAppend.mpr ⟨i,J.1⟩)
      have n := Path.join (Or.inl (.single (l.trans r) ⟨l.le,r.le⟩) : Path a x [⟨a,x,c⟩]) z
      refine ⟨_,n.resolve_right (fun g => by simp at g),fineAppend.mpr ⟨m,J.2⟩,w,fun f => ?_⟩
      have A := E f; simp [S] at A ⊢; linarith
    refine ⟨_,.join (.single l h) v,fineAppend.mpr ⟨i,k⟩,List.nodup_cons.mpr ⟨?_,w⟩,fun f => ?_⟩
    · rintro H; obtain ⟨I,m,rfl⟩ := List.mem_map.mp H
      rcases List.mem_cons.mp m with rfl|m
      · exact e rfl
      rcases z with z|⟨_,rfl⟩
      · linarith [(tagIn z m).1,h.2]
      simp at m
    rw [sAppend,E,← sAppend]; rfl

def dot (x t : ℝ) : ℝ := if t = x then 1 else 0

theorem dotNonneg (p : Path a b P) (x : ℝ) : 0 ≤ S (dot x) P := by
  rcases p with p|⟨_,rfl⟩
  · simpa [sConst p] using sMono (f := fun _ => 0) (g := dot x) p (fun I _ => by unfold dot; split <;> norm_num)
  simp [S]

theorem exercise_10_1_3_a_counterexample : ∃ P, Chain 0 2 P ∧ Fine (fun _ => 1) P ∧
    ¬ ∃ Q, Chain 0 2 Q ∧ (∀ I ∈ Q, hits Q I.tag = 1) ∧ ∀ f, S f Q = S f P := by
  let P : Panels := [⟨0,1,1⟩,⟨1,2,2⟩]
  refine ⟨P,.join (.single (by norm_num) (by norm_num)) (.single (by norm_num) (by norm_num)),
    by simp [P,Fine,definition_5_5_2_fine,Panel.span,window,p157_l58]; constructor <;> apply Icc_subset_Icc <;> norm_num,?_⟩
  rintro ⟨Q,q,k,H⟩; obtain ⟨t,c,T,l,i,p,rfl⟩ := uncons q
  have E := H (dot t); have U := dotNonneg p t
  change S (dot t) ([⟨0,c,t⟩] ++ T) = _ at E
  rw [sAppend,sOne] at E; simp [dot,P,S] at E U
  have A : t = 1 ∨ t = 2 := by by_contra! n; simp [Ne.symm n.1,Ne.symm n.2,n.1,n.2] at E; linarith
  have B : c ≤ 1 := by rcases A with rfl|rfl <;> norm_num at E <;> linarith
  have C : t = 1 := by rcases A with h|h; exact h; linarith [i.2]
  have D : c = 1 := by linarith [i.2]
  subst t; subst c
  rcases p with p|⟨w,_⟩
  · obtain ⟨u,x,V,r,s,z,rfl⟩ := uncons p; have K := k _ (by simp : (⟨0,1,1⟩ : Panel) ∈ _)
    simp [hits,Panel.span,r.le] at K
  norm_num at w

theorem exercise_10_1_3_b : ∃ P, Chain 0 1 P ∧ Fine (fun _ => 1) P ∧
    ¬ ∃ Q, Chain 0 1 Q ∧ (∀ I ∈ Q, hits Q I.tag = 2) ∧ ∀ f, S f Q = S f P := by
  refine ⟨[⟨0,1,0⟩],.single zero_lt_one (by simp),oneFine.mpr (Icc_subset_Icc (by norm_num) (by norm_num)),?_⟩
  rintro ⟨Q,q,k,H⟩
  have E : S (dot 0) Q = 0 := by
    have W : ∀ I ∈ Q, dot 0 I.tag = 0 := by
      intro I i; apply if_neg; intro h; have T := k I i; rw [h] at T; have u := incidence q 0; norm_num [T] at u
    unfold S; rw [List.map_congr_left (g := fun _ => (0:ℝ)) (fun I i => by rw [W I i,zero_mul])]; simp
  rw [H] at E; norm_num [dot] at E

theorem exercise_10_1_3_c (p : Chain a b P) (d : Fine δ P) : ∃ Q, Chain a b Q ∧ Fine δ Q ∧
    (∀ I ∈ Q, I.tag = I.l ∨ I.tag = I.r) ∧ ∀ f, S f Q = S f P := by
  induction p with
  | @single a b t l i =>
    rcases i.1.eq_or_lt with e|u
    · exact ⟨_,.single l i,d,by simp [e],fun _ => rfl⟩
    rcases i.2.eq_or_lt with e|v
    · exact ⟨_,.single l i,d,by simp [e],fun _ => rfl⟩
    have J := oneFine.mp d
    exact ⟨_,p207_l23 u v,fineAppend.mpr ⟨oneFine.mpr ((Icc_subset_Icc_right v.le).trans J),
      oneFine.mpr ((Icc_subset_Icc_left u.le).trans J)⟩,by simp,fun _ => by simp [S]; ring⟩
  | join p q i j =>
    obtain ⟨U,u,m,x,A⟩ := i (fineAppend.mp d).1; obtain ⟨V,v,n,y,B⟩ := j (fineAppend.mp d).2
    exact ⟨_,.join u v,fineAppend.mpr ⟨m,n⟩,fun I t => (List.mem_append.mp t).elim (x I) (y I),by simp [A,B]⟩

def guard (c r x : ℝ) := if x = c then r else |x-c|/2

theorem guardGauge {r : ℝ} (c : ℝ) (h : 0 < r) : Gauge (guard c r) a b := by
  intro x _; unfold guard; split_ifs with e; exact h; exact half_pos (abs_pos.mpr (sub_ne_zero.mpr e))

theorem hint_10_1_4 {r : ℝ} (i : |c-t| ≤ guard c r t) : t = c := by
  by_contra h; rw [guard,if_neg h,abs_sub_comm] at i; linarith [abs_pos.mpr (sub_ne_zero.mpr h)]

theorem exercise_10_1_4 (p : Chain 0 2 P) (i : Fine (guard 1 0.01) P) :
    (∃ I ∈ P, I.tag = 1) ∧ S (dot 1) P ≤ 0.02 := by
  obtain ⟨I,j,_,k⟩ := lemma_5_5_3 p i (show (1:ℝ) ∈ Icc 0 2 by norm_num)
  refine ⟨⟨I,j,hint_10_1_4 k⟩,?_⟩
  let F (x : ℝ) := min 1.01 (max 0.99 x)
  have W {u v Q} (q : Chain u v Q) (m : Fine (guard 1 0.01) Q) : S (dot 1) Q ≤ F v-F u := by
    induction q with
    | @single a b t l h =>
      rw [sOne]; by_cases e : t = 1
      · subst t; have D := (figure_5_5_1 l.le).1.mp (oneFine.mp m)
        norm_num [guard] at D
        simp only [dot,if_pos rfl,one_mul,F,min_def,max_def]; split_ifs <;> linarith [D.1,D.2]
      simpa only [dot,if_neg e,zero_mul,sub_nonneg] using (min_le_min (le_refl (1.01:ℝ)) (max_le_max (le_refl (0.99:ℝ)) l.le))
    | join _ _ h k => rw [sAppend]; linarith [h (fineAppend.mp m).1,k (fineAppend.mp m).2]
  exact (W p i).trans (by norm_num [F])

def triple (x : ℝ) := if x = 1 ∨ x = 2 ∨ x = 3 then 1/2 else min |x-1| (min |x-2| |x-3|)/2

theorem hint_10_1_5_a_counterexample :
    let δ := fun x => if x = 1 ∨ x = 2 ∨ x = 3 then (1:ℝ) else min |x-1| (min |x-2| |x-3|)/2
    let P : Panels := [⟨0,1,1⟩,⟨1,2,1⟩,⟨2,3,3⟩,⟨3,4,3⟩]
    Gauge δ 0 4 ∧ Chain 0 4 P ∧ Fine δ P ∧ ¬ ∃ I ∈ P, I.tag = 2 := by
  refine ⟨?_,hint_10_1_2_b.1,?_,by norm_num⟩
  · intro t _; dsimp only; split_ifs with h; exact one_pos
    push Not at h; exact half_pos (lt_min (abs_pos.mpr (sub_ne_zero.mpr h.1))
      (lt_min (abs_pos.mpr (sub_ne_zero.mpr h.2.1)) (abs_pos.mpr (sub_ne_zero.mpr h.2.2))))
  intro I i; simp at i; rcases i with rfl|rfl|rfl|rfl <;> apply Icc_subset_Icc <;> norm_num

theorem exercise_10_1_5_a : Gauge triple 0 4 ∧ ∀ P, Chain 0 4 P → Fine triple P →
    ∀ c ∈ ({1,2,3} : Set ℝ), ∃ I ∈ P, I.tag = c := by
  constructor
  · intro t _; unfold triple; split_ifs with h; norm_num
    push Not at h; exact half_pos (lt_min (abs_pos.mpr (sub_ne_zero.mpr h.1))
      (lt_min (abs_pos.mpr (sub_ne_zero.mpr h.2.1)) (abs_pos.mpr (sub_ne_zero.mpr h.2.2))))
  intro P p i c h
  obtain ⟨I,j,_,k⟩ := lemma_5_5_3 p i (show c ∈ Icc (0:ℝ) 4 by simp at h; grind)
  refine ⟨I,j,?_⟩; simp at h; unfold triple at k; split_ifs at k with u
  · rcases u with e|e|e <;> rcases h with rfl|rfl|rfl <;> simp_all <;> norm_num at *
  rw [abs_sub_comm] at k; rcases h with rfl|rfl|rfl <;> grind [abs_nonneg,abs_eq_zero]

theorem exercise_10_1_5_b (d : Gauge δ 0 4) : Gauge (fun x => min (triple x) (δ x)) 0 4 ∧
    ∀ P, Chain 0 4 P → Fine (fun x => min (triple x) (δ x)) P → Fine δ P ∧
      ∀ c ∈ ({1,2,3} : Set ℝ), ∃ I ∈ P, I.tag = c := by
  obtain ⟨u,v⟩ := example_5_5_4_b exercise_10_1_5_a.1 d
  exact ⟨u,fun P p i => ⟨(v _ p i).2,exercise_10_1_5_a.2 P p (v _ p i).1⟩⟩

theorem exercise_10_1_8 : ∃ δ, Gauge δ 0 1 ∧ Fine δ [⟨0,1,0⟩] ∧ ¬ Fine δ [⟨0,1,1⟩] := by
  refine ⟨(fun x => if x = 0 then 1 else 1/4),by intro x _; dsimp only; split <;> norm_num,?_,?_⟩
  · exact oneFine.mpr (Icc_subset_Icc (by norm_num) (by norm_num))
  intro i; have k := inWindow.mp (oneFine.mp i (show (0:ℝ) ∈ Icc 0 1 by norm_num)); norm_num at k

abbrev RationalGaugeInfimum := @exercise_10_1_1_d
abbrev AtMostTwoPanels := @exercise_10_1_2_a
abbrev AllPairedTags := @exercise_10_1_2_b
abbrev IncidenceVersusReuse := @exercise_10_1_3_a_counterexample
abbrev MergeRepeatedTags := @exercise_10_1_3_a_corrected
abbrev NoUniversalPairing := @exercise_10_1_3_b
abbrev EndpointTagRefinement := @exercise_10_1_3_c
abbrev ForceOneAndLimitMass := @exercise_10_1_4
abbrev ThreeForcedTags := @exercise_10_1_5_a
abbrev ThreeForcedTagsWithRefinement := @exercise_10_1_5_b
abbrev RetaggingCanLoseFineness := @exercise_10_1_8
abbrev PairedFourPanelWitness := @hint_10_1_2_b
abbrev CoalesceEqualTags := @hint_10_1_3_a
abbrev ForcedByHalfDistance := @hint_10_1_4
abbrev UnitRadiusMissesTwo := @hint_10_1_5_a_counterexample

end
end Bartle.RealAnalysis.Chapter10

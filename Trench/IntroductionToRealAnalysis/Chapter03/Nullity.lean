import Trench.IntroductionToRealAnalysis.Chapter03.Algebra
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannLebesgue
import Bruckner.ElementaryRealAnalysis.Chapter06.OscillationExamples
import Bruckner.ElementaryRealAnalysis.Chapter06.CantorArithmetic
import Bruckner.ElementaryRealAnalysis.Chapter06.NullExamples

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter MeasureTheory
open Bruckner.ElementaryRealAnalysis.Chapter06
open Bruckner.ElementaryRealAnalysis.Chapter08 (HasRiemannIntegral TagsOn TaggedSum MeshBelow
  RiemannExceptionalSet theorem_8_17 theorem_8_17_value p541_l26 p541_l22)
open scoped Topology ENNReal
variable {a b x y ρ δ v : ℝ} {f g : ℝ → ℝ} {s t : Set ℝ}

-- An arbitrary increasing array has the same set of sample values as its
-- left-associated tree, including unrestricted labels on the last cell.
private theorem array_tree (n : ℕ) (x : ℕ → ℝ) (k : ∀ i < n, x i < x (i+1))
    (h : MeshBelow n x δ) :
    ∃ p : Part (x 0) (x n), p.fine δ ∧ ∀ v,
      p.tag f v ↔ ∃ t, TagsOn n x t ∧ v = TaggedSum f n x t := by
  induction n with
  | zero =>
    refine ⟨.point _,trivial,fun v => ?_⟩
    simp [Part.tag,TagsOn,Bruckner.ElementaryRealAnalysis.Chapter08.p510_l25,
      TaggedSum,Bruckner.ElementaryRealAnalysis.Chapter08.p510_l19]
  | succ n ih =>
    obtain ⟨p,l,r⟩ := ih (fun i hi => k i (by omega)) (fun i hi => h i (by omega))
    refine ⟨p.join (.cell (k n (by omega))),by simp only [Part.fine,Part.all]; exact ⟨l,h n (by omega)⟩,fun v => ⟨?_,?_⟩⟩
    · rintro ⟨u,w,hu,⟨z,hz,rfl⟩,rfl⟩
      obtain ⟨t,ht,rfl⟩ := (r u).mp hu
      let T := Function.update t n z
      refine ⟨T,fun i hi => ?_,?_⟩
      · by_cases e : i = n
        · subst i; simpa [T] using hz
        simpa [T,e] using ht i (by omega)
      unfold TaggedSum Bruckner.ElementaryRealAnalysis.Chapter08.p510_l19
      rw [Finset.sum_range_succ,show T n = z by simp [T],mul_comm (f z)]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by
        simp [T,(Finset.mem_range.mp hi).ne]
    rintro ⟨t,ht,rfl⟩
    refine ⟨_,_,(r _).mpr ⟨t,fun i hi => ht i (by omega),rfl⟩,⟨_,ht n (by omega),rfl⟩,?_⟩
    unfold TaggedSum Bruckner.ElementaryRealAnalysis.Chapter08.p510_l19
    rw [Finset.sum_range_succ,mul_comm (f (t n))]

theorem array_bridge (e : a < b) : Has f a b v ↔ HasRiemannIntegral f a b v := by
  constructor
  · intro k
    refine ⟨e,fun ε h => ?_⟩
    obtain ⟨δ,u,H⟩ := (exercise_5_1_13 e.le _).mp k ε h
    refine ⟨δ,u,fun n x t i w z => ?_⟩
    obtain ⟨_,rfl,rfl,K⟩ := i
    obtain ⟨p,m,P⟩ := array_tree (f := f) n x K w
    exact H p m _ ((P _).mpr ⟨t,z,rfl⟩)
  intro k
  obtain ⟨M,m⟩ := Bruckner.ElementaryRealAnalysis.Chapter08.p534_l04 k
  have B : Bd f a b := ⟨-M,M,fun z hz => abs_le.mp (m _ hz)⟩
  apply squeezeArea e.le B
  intro ε t
  obtain ⟨d,h,H⟩ := k.2 ε t
  obtain ⟨n,x,i,w⟩ := Bruckner.ElementaryRealAnalysis.Chapter05.p344_l24 e h
  obtain ⟨l,rfl,rfl,K⟩ := i
  obtain ⟨p,_,P⟩ := array_tree (f := f) n x K w
  have Q (z) (hz : p.tag f z) : |z-v| < ε := by
    obtain ⟨t,ht,rfl⟩ := (P z).mp hz
    exact H n x t ⟨l,rfl,rfl,K⟩ w ht
  exact ⟨p,(theorem_3_1_4_b B p).2 (fun z hz => by linarith [(abs_lt.mp (Q z hz)).1]),
    (theorem_3_1_4_a B p).2 (fun z hz => by linarith [(abs_lt.mp (Q z hz)).2])⟩

def definition_3_5_1 (f : ℝ → ℝ) (a b : ℝ) :=
  (OscillationOn f (Icc a b),OscillationWithin f (Icc a b))
abbrev SegmentAndPointOscillation := definition_3_5_1 -- 181:51-182:10

theorem exercise_3_5_1 (e : a ≤ b) (h : Bd f a b) :
    IsLUB {r | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, r = |f x-f y|} (hi f a b-lo f a b) ∧
    OscillationOn f (Icc a b) = ENNReal.ofReal (hi f a b-lo f a b) := by
  obtain ⟨M,_,H⟩ := absoluteBound h
  refine ⟨⟨?_,fun t ht => oscillation e h (fun x hx y hy => (le_abs_self _).trans
    (ht ⟨x,hx,y,hy,rfl⟩))⟩,exercise_6_7_1 ⟨M,H⟩⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨p,q⟩ := h.localBounds x hx; obtain ⟨r,s⟩ := h.localBounds y hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩
abbrev DiameterIsExtremeDifference := @exercise_3_5_1 -- 187:15-23

theorem p182_l11 (f : ℝ → ℝ) (a b x : ℝ) :
    Tendsto (fun d => OscillationOn f (Icc a b ∩ Icc (x-d) (x+d))) (𝓝[>] 0)
      (𝓝 (OscillationWithin f (Icc a b) x)) := by
  have H := exercise_6_7_3 f (Icc a b) x
  have T : Tendsto (fun d : ℝ => 2*d) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).const_mul 2)),?_⟩
    filter_upwards [self_mem_nhdsWithin] with d hd using mem_Ioi.mpr (mul_pos (by norm_num : (0:ℝ) < 2) (mem_Ioi.mp hd))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H (H.comp T)
  · exact Eventually.of_forall fun _ => Metric.ediam_mono
      (image_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))
  filter_upwards [self_mem_nhdsWithin] with d hd
  apply Metric.ediam_mono; apply image_mono
  rintro y ⟨hy,l,r⟩
  exact ⟨hy,by linarith [show 0 < d from hd],by linarith [show 0 < d from hd]⟩
abbrev CenteredClosedWindowsIncludingEndpoints := p182_l11 -- 182:3-14

abbrev theorem_3_5_2 := @theorem_6_25
abbrev ZeroOscillationExactlyRelativeContinuity := @theorem_3_5_2 -- 182:15-42

theorem lemma_3_5_3 (h : ∀ x ∈ Icc a b, OscillationWithin f (Icc a b) x < ENNReal.ofReal ρ) :
    ∃ δ > 0, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → v-u < δ →
      OscillationOn f (Icc u v) ≤ ENNReal.ofReal ρ := by
  have E : RiemannExceptionalSet f a b ρ ⊆ ∅ :=
    fun x hx => ((h x hx.1).not_ge hx.2).elim
  obtain ⟨δ,p,Q⟩ := p541_l26 isOpen_empty E
  exact ⟨δ,p,fun u hu v hv e t => (Q u hu v hv t (fun W =>
    W (left_mem_Icc.mpr e))).2.le⟩
abbrev UniformSmallIntervalOscillation := @lemma_3_5_3 -- 182:43-183:30

theorem p184_l26_counterexample :
    ∃ g : ℝ → ℝ, Bd g (-1) 1 ∧ (0:ℝ) ∈ Icc (-1:ℝ) 0 ∩ RiemannExceptionalSet g (-1) 1 1 ∧
      OscillationOn g (Icc (-1) 0) = 0 := by
  let g := fun x : ℝ => if 0 < x then (1:ℝ) else 0
  refine ⟨g,⟨0,1,fun x _ => by unfold g; split <;> norm_num⟩,⟨by norm_num,by norm_num,?_⟩,?_⟩
  · change ENNReal.ofReal 1 ≤ OscillationWithin g (Icc (-1) 1) 0
    unfold OscillationWithin definition_6_26
    refine le_iInf₂ fun r hr => ?_
    obtain ⟨y,hy,t⟩ := exists_between (lt_min hr zero_lt_one)
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp t
    have H : (0:ℝ) ∈ Icc (-1:ℝ) 1 ∩ Ioo (0-r) (0+r) :=
      ⟨by norm_num,OscillationBounds.center_mem _ hr⟩
    have K : y ∈ Icc (-1:ℝ) 1 ∩ Ioo (0-r) (0+r) :=
      ⟨⟨by linarith,h₂.le⟩,by linarith,by linarith⟩
    simpa [g,hy,edist_dist,Real.dist_eq] using OscillationBounds.pair_le g K H
  apply le_antisymm _ bot_le
  exact Metric.ediam_image_le_iff.mpr fun x hx y hy =>
    by simp [g,not_lt.mpr hx.2,not_lt.mpr hy.2]
abbrev KnotJumpCanLeaveOneCellConstant := p184_l26_counterexample -- 184:26-28

theorem p184_l26_corrected {u v : ℝ} (h : x ∈ RiemannExceptionalSet f a b ρ)
    (k : x ∈ Ioo u v) : ENNReal.ofReal ρ ≤ OscillationOn f (Icc u v) := by
  have p := lt_min (sub_pos.mpr k.1) (sub_pos.mpr k.2)
  apply h.2.trans ((OscillationBounds.le_interval f (Icc a b) x p).trans ?_)
  apply Metric.ediam_mono; apply image_mono
  rintro t ⟨_,l,r⟩
  exact ⟨by linarith [min_le_left (x-u) (v-x)],by linarith [min_le_right (x-u) (v-x)]⟩
abbrev InteriorHitForcesCellOscillation := @p184_l26_corrected -- 184:19-32

private def spanLength (p : ℝ × ℝ) := p.2-p.1

private theorem consolidate (n : ℕ) (S : Finset (ℝ × ℝ)) (k : S.card ≤ n)
    (h : ∀ p ∈ S, p.1 < p.2) :
    ∃ T : Finset (ℝ × ℝ), T.card ≤ S.card ∧
      (∀ p ∈ T, p.1 < p.2) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p.2 < q.1 ∨ q.2 < p.1) ∧
      (∀ p ∈ S, ∃ q ∈ T, q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∧
      ∑ p ∈ T, spanLength p ≤ ∑ p ∈ S, spanLength p := by
  classical
  induction n generalizing S with
  | zero =>
    have H := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero k)
    subst S; exact ⟨∅,by simp⟩
  | succ n ih =>
    by_cases d : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2 < q.1 ∨ q.2 < p.1
    · exact ⟨S,le_rfl,h,d,fun p hp => ⟨p,hp,le_rfl,le_rfl⟩,le_rfl⟩
    push_neg at d
    obtain ⟨p,hp,q,hq,ne,l,r⟩ := d
    let z := (min p.1 q.1,max p.2 q.2)
    let R := (S.erase p).erase q
    have hr : q ∈ S.erase p := Finset.mem_erase.mpr ⟨ne.symm,hq⟩
    have Rsub : R ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have L : z.1 < z.2 := (min_le_left _ _).trans_lt ((h p hp).trans_le (le_max_left _ _))
    have C : (insert z R).card < S.card := by
      have w := Finset.card_insert_le z R
      unfold R at w ⊢
      have u := Finset.card_erase_add_one hp
      have v := Finset.card_erase_add_one hr
      omega
    have H : ∑ t ∈ insert z R, spanLength t ≤ ∑ t ∈ S, spanLength t := by
      have w : spanLength z ≤ spanLength p + spanLength q := by
        change max p.2 q.2-min p.1 q.1 ≤ p.2-p.1+(q.2-q.1)
        rcases le_total p.1 q.1 with a|a
        · rw [min_eq_left a]
          rcases le_total p.2 q.2 with b|b
          · rw [max_eq_right b]; linarith
          rw [max_eq_left b]; linarith [h q hq]
        rw [min_eq_right a]
        rcases le_total p.2 q.2 with b|b
        · rw [max_eq_right b]; linarith [h p hp]
        rw [max_eq_left b]; linarith
      have J : ∑ t ∈ insert z R, spanLength t ≤ spanLength z + ∑ t ∈ R, spanLength t := by
        by_cases i : z ∈ R
        · rw [Finset.insert_eq_of_mem i]; exact le_add_of_nonneg_left (sub_nonneg.mpr L.le)
        exact (Finset.sum_insert i).le
      refine J.trans ?_
      rw [← Finset.add_sum_erase S spanLength hp,← Finset.add_sum_erase _ spanLength hr,← add_assoc]
      exact add_le_add w le_rfl
    obtain ⟨T,i,j,m,u,v⟩ := ih (insert z R) (by omega) (by
      intro t ht; rcases Finset.mem_insert.mp ht with rfl|ht
      · exact L
      exact h _ (Rsub ht))
    refine ⟨T,i.trans C.le,j,m,?_,v.trans H⟩
    intro t ht
    obtain ⟨y,hy,i,j⟩ := u z (Finset.mem_insert_self _ _)
    by_cases e : t = p
    · subst t; exact ⟨y,hy,i.trans (min_le_left _ _),(le_max_left _ _).trans j⟩
    by_cases f : t = q
    · subst t; exact ⟨y,hy,i.trans (min_le_right _ _),(le_max_right _ _).trans j⟩
    exact u t (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨f,Finset.mem_erase.mpr ⟨e,ht⟩⟩))

theorem p184_l36 (e : a < b) (S : Finset (ℝ × ℝ)) (h : ∀ p ∈ S, p.1 < p.2)
    (k : ∀ x ∈ RiemannExceptionalSet f a b ρ, ∃ p ∈ S, x ∈ Ioo p.1 p.2)
    (w : ∑ p ∈ S, (p.2-p.1) < δ) :
    ∃ T : Finset (ℝ × ℝ), T.card ≤ S.card ∧
      (∀ p ∈ T, max a p.1 < min b p.2) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → min b p.2 < max a q.1 ∨ min b q.2 < max a p.1) ∧
      (∀ x ∈ RiemannExceptionalSet f a b ρ, ∃ p ∈ T, x ∈ Ioo p.1 p.2) ∧
      ∑ p ∈ T, (min b p.2-max a p.1) < δ := by
  obtain ⟨U,i,j,m,u,v⟩ := consolidate S.card S le_rfl h
  let T := U.filter (fun p => max a p.1 < min b p.2)
  have sub : T ⊆ U := Finset.filter_subset _ _
  refine ⟨T,(Finset.card_le_card sub).trans i,fun _ ht => (Finset.mem_filter.mp ht).2,
    fun p hp q hq ne => ?_,fun x hx => ?_,?_⟩
  · rcases m p (sub hp) q (sub hq) ne with l|l
    · exact .inl ((min_le_right _ _).trans_lt (l.trans_le (le_max_right _ _)))
    exact .inr ((min_le_right _ _).trans_lt (l.trans_le (le_max_right _ _)))
  · obtain ⟨p,hp,l,r⟩ := k x hx
    obtain ⟨q,hq,L,R⟩ := u p hp
    have A := L.trans_lt l
    have B := r.trans_le R
    exact ⟨q,Finset.mem_filter.mpr ⟨hq,max_lt (lt_min e (hx.1.1.trans_lt B))
      (lt_min (A.trans_le hx.1.2) (A.trans B))⟩,A,B⟩
  refine lt_of_le_of_lt ?_ (v.trans_lt w)
  exact (Finset.sum_le_sum (s := T) (g := spanLength) fun p _ =>
    sub_le_sub (min_le_right _ _) (le_max_right _ _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg sub fun p hp _ => sub_nonneg.mpr (j p hp).le)
abbrev MergeAndClipShortCoversWithoutIncreasingLength := @p184_l36 -- 184:35-54

def definition_3_5_5 (S : Set ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ l r : ℕ → ℝ, (∀ n, l n < r n) ∧ S ⊆ ⋃ n, Ioo (l n) (r n) ∧
    ∀ n : ℕ, ∑ i ∈ Finset.range n, (r i-l i) < ε
abbrev NullByPrefixes := definition_3_5_5 -- 185:46-59

theorem prefix_iff : NullByPrefixes s ↔ IsNullSet s := by
  constructor
  · intro k ε h
    obtain ⟨l,r,i,j,w⟩ := k _ (half_pos h)
    have u : Summable (fun n => r n-l n) :=
      summable_of_sum_range_le (fun n => sub_nonneg.mpr (i n).le) (fun n => (w n).le)
    exact ⟨l,r,i,j,_,u.hasSum,(le_of_tendsto' u.hasSum.tendsto_sum_nat
      (fun n => (w n).le)).trans_lt (half_lt_self h)⟩
  intro k ε h
  obtain ⟨l,r,i,j,s,H,S⟩ := k ε h
  exact ⟨l,r,i,j,fun n => (sum_le_hasSum _ (fun i' _ => sub_nonneg.mpr (i i').le) H).trans_lt S⟩

theorem p186_l03 (k : s ⊆ t) (h : NullByPrefixes t) : NullByPrefixes s := by
  intro ε p; obtain ⟨l,r,i,j,w⟩ := h ε p
  exact ⟨l,r,i,k.trans j,w⟩
abbrev NullityPassesToSubsets := @p186_l03 -- 186:3-4
theorem example_3_5_1 : NullByPrefixes ∅ := prefix_iff.mpr (example_6_31 finite_empty)
abbrev EmptyNullSet := example_3_5_1 -- 186:5-6
theorem example_3_5_2 (h : s.Finite) : NullByPrefixes s := prefix_iff.mpr (example_6_31 h)
abbrev FiniteNullSet := @example_3_5_2 -- 186:7-9
def p186_l10 (S : Set ℝ) := ∃ u : ℕ → ℝ, Function.Injective u ∧ range u = S
abbrev Denumerable := p186_l10 -- 186:10-14
theorem example_3_5_3 (h : Denumerable s) : NullByPrefixes s := by
  obtain ⟨u,_,rfl⟩ := h
  exact prefix_iff.mpr (example_6_32 (countable_range _))
abbrev EnumeratedNullSet := @example_3_5_3 -- 186:10-23
theorem p186_l24 : ∃ S : Set ℝ, ¬ S.Countable ∧ NullByPrefixes S :=
  ⟨_,p389_l38,prefix_iff.mpr example_6_33⟩
abbrev UncountableNullCantorWitness := p186_l24 -- 186:24-25
theorem p186_l18 (n : ℕ) :
    ∑ i ∈ Finset.range n, (1/2:ℝ)^(i+1) = 1-(1/2:ℝ)^n ∧ 1-(1/2:ℝ)^n < 1 := by
  refine ⟨?_,sub_lt_self _ (by positivity)⟩
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
abbrev GeometricCoverBudget := p186_l18 -- 186:18-23

theorem exercise_3_5_3 (u : NullByPrefixes s) (v : NullByPrefixes t) : NullByPrefixes (s ∪ t) := by
  rw [prefix_iff,definition_6_30_iff] at *
  exact measure_union_null u v
abbrev UnionOfTwoNullSets := @exercise_3_5_3 -- 187:27-29

def disc (f : ℝ → ℝ) (a b : ℝ) := {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}
theorem theorem_3_5_6 (e : a < b) (h : Bd f a b) :
    RI f a b ↔ NullByPrefixes (disc f a b) := by
  obtain ⟨M,_,H⟩ := absoluteBound h
  rw [prefix_iff]
  exact ⟨fun i => ((theorem_8_17 e).mp ⟨_,(array_bridge e).mp ⟨i,rfl⟩⟩).2,by
    intro k
    obtain ⟨v,hv⟩ := (theorem_8_17 e).mpr ⟨⟨M,H⟩,k⟩
    exact ((array_bridge e).mpr hv).1⟩
abbrev LebesgueCriterionForDarbouxAndMesh := @theorem_3_5_6 -- 186:27-187:13

theorem p186_l34 (f : ℝ → ℝ) (a b : ℝ) :
    disc f a b = ⋃ n : ℕ, RiemannExceptionalSet f a b (1/(n+1:ℝ)) := by
  ext x
  constructor
  · rintro ⟨hx,z⟩
    have u := pos_iff_ne_zero.mpr (mt (theorem_3_5_2 hx).mpr z)
    obtain ⟨r,_,i,j⟩ := ENNReal.lt_iff_exists_real_btwn.mp u
    obtain ⟨n,l⟩ := exists_nat_one_div_lt (ENNReal.ofReal_pos.mp i)
    exact mem_iUnion.mpr ⟨n,hx,(ENNReal.ofReal_le_ofReal l.le).trans j.le⟩
  intro k
  obtain ⟨n,hx,t⟩ := mem_iUnion.mp k
  exact ⟨hx,fun w => (ENNReal.ofReal_pos.mpr (by positivity : (0:ℝ) < 1/(n+1:ℝ))).not_ge
    (t.trans (p400_l20 w).le)⟩
abbrev ReciprocalLevelsExhaustDiscontinuities := p186_l34 -- 186:30-46

theorem lemma_3_5_4 (e : a < b) (h : Bd f a b) :
    (∀ ρ, IsClosed (RiemannExceptionalSet f a b ρ)) ∧
    (RI f a b ↔ ∀ ρ : ℝ, 0 < ρ → HasSmallFiniteCovers (RiemannExceptionalSet f a b ρ)) := by
  refine ⟨fun ρ => (theorem_6_27_relative f isClosed_Icc (ENNReal.ofReal ρ)).2.2,?_⟩
  rw [theorem_3_5_6 e h,prefix_iff]
  constructor
  · intro k ρ t
    obtain ⟨i,_,j⟩ := p541_l22 t k
    exact smallFiniteCovers_of_compact (isCompact_Icc.of_isClosed_subset i inter_subset_left) j
  intro k
  rw [p186_l34]
  exact theorem_6_34 _ fun _ => smallFiniteCovers_null (k _ (by positivity))
abbrev CompactSuperlevelsAndFiniteCoverCriterion := @lemma_3_5_4 -- 183:31-185:44

theorem p185_l11_counterexample :
    let E := RiemannExceptionalSet (fun _ => 0) 0 1 1
    E ⊆ Ioo (1/4:ℝ) (3/4) ∧
      (∀ x y : ℝ, Icc x y ∩ E = ∅) ∧ (0:ℝ) < 3/4-1/4 := by
  intro E
  have Z : E = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have h := hx.2
    have C : ContinuousWithinAt (fun _ : ℝ => (0:ℝ)) (Icc 0 1) x := continuousWithinAt_const
    change ENNReal.ofReal 1 ≤ OscillationWithin (fun _ => 0) (Icc 0 1) x at h
    rw [(theorem_3_5_2 hx.1).mp C] at h
    norm_num at h
  simp [Z] <;> norm_num
abbrev APositiveCoverMayMeetNoExceptionalPoints := p185_l11_counterexample -- 185:7-18

theorem p185_l11_corrected (J A : Finset ℕ) (x : ℕ → ℝ) (m : Monotone x) (h : A ⊆ J) :
    ∑ j ∈ A, (x (j+1)-x j) ≤ ∑ j ∈ J, (x (j+1)-x j) :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun j _ _ => sub_nonneg.mpr (m (Nat.le_succ j)))
abbrev ChargeOnlyASubsetOfTheCoveredCells := p185_l11_corrected -- 185:7-18

theorem p185_l30 (e : a < b) (h : Bd f a b)
    (C : ∀ r : ℝ, 0 < r → HasSmallFiniteCovers (RiemannExceptionalSet f a b r))
    {K : ℝ} (p : 0 ≤ K) (q : 0 < δ) (t : 0 < ρ) :
    ∃ P : Part a b, P.U f-P.L f < 2*K*δ+ρ*(b-a) := by
  have w := (lemma_3_5_4 e h).2.mpr C
  exact (proposition_5_1_13 h).mp w _
    (add_pos_of_nonneg_of_pos (by positivity) (mul_pos t (sub_pos.mpr e)))
abbrev SmallCoversYieldQuantitativeDarbouxGaps := @p185_l30 -- 185:19-44

theorem exercise_3_5_2 (e : a < b) (h : RI f a b) :
    RI (fun t => |f t|) a b ∧ (∀ ρ : ℝ, 0 < ρ → (∀ t ∈ Icc a b, ρ ≤ f t) →
      RI (fun t => 1/f t) a b) := by
  have k := (theorem_3_5_6 e h.2.1).mp h
  obtain ⟨M,_,B⟩ := absoluteBound h.2.1
  refine ⟨(theorem_3_5_6 e ⟨0,M,fun t ht => ⟨abs_nonneg _,B t ht⟩⟩).mpr
    (p186_l03 (t := disc f a b) (fun t ht => ⟨ht.1,fun z => ht.2 z.abs⟩) k),fun ρ p w => ?_⟩
  refine (theorem_3_5_6 e ⟨0,1/ρ,fun t ht => ⟨one_div_nonneg.mpr (p.le.trans (w t ht)),
    one_div_le_one_div_of_le p (w t ht)⟩⟩).mpr (p186_l03 ?_ k)
  exact fun t ht => ⟨ht.1,fun z => ht.2 (continuousWithinAt_const.div z (p.trans_le (w _ ht.1)).ne')⟩
abbrev ModulusAndReciprocalByNullSets := @exercise_3_5_2 -- 187:24-26

theorem exercise_3_5_4 (e : a < b) (i : RI f a b) (j : RI g a b) :
    RI (fun x => f x+g x) a b ∧ RI (fun x => f x*g x) a b := by
  have k := exercise_3_5_3 ((theorem_3_5_6 e i.2.1).mp i) ((theorem_3_5_6 e j.2.1).mp j)
  obtain ⟨M,p,B⟩ := absoluteBound i.2.1
  obtain ⟨K,q,C⟩ := absoluteBound j.2.1
  have D : Bd (fun x => f x*g x) a b := by
    refine ⟨-(M*K),M*K,fun x hx => abs_le.mp ?_⟩
    rw [abs_mul]; exact mul_le_mul (B _ hx) (C _ hx) (abs_nonneg _) p.le
  refine ⟨(theorem_3_5_6 e (i.2.1.add j.2.1)).mpr (p186_l03 ?_ k),
    (theorem_3_5_6 e D).mpr (p186_l03 ?_ k)⟩
  · exact fun x hx => or_iff_not_imp_left.mpr fun n => ⟨hx.1,fun z =>
      n ⟨hx.1,fun y => hx.2 (y.add z)⟩⟩
  exact fun x hx => or_iff_not_imp_left.mpr fun n => ⟨hx.1,fun z =>
    n ⟨hx.1,fun y => hx.2 (y.mul z)⟩⟩
abbrev AdditionAndMultiplicationByNullUnion := @exercise_3_5_4 -- 187:30-32

theorem exercise_3_5_5 (e : a < b) (h : RI f a b) (c : ContinuousOn g (Icc (lo f a b) (hi f a b))) :
    RI (g ∘ f) a b := by
  have m : MapsTo f (Icc a b) (Icc (lo f a b) (hi f a b)) := fun _ hx => h.2.1.localBounds _ hx
  have z := m (left_mem_Icc.mpr e.le)
  obtain ⟨L,U,W⟩ := compactBounds (z.1.trans z.2) c
  exact (theorem_3_5_6 e ⟨L,U,fun _ hx => W _ (m hx)⟩).mpr
    (p186_l03 (t := disc f a b) (fun x hx => ⟨hx.1,fun p => hx.2 ((c _ (m hx.1)).comp p m)⟩)
      ((theorem_3_5_6 e h.2.1).mp h))
abbrev ContinuousPostcomposition := @exercise_3_5_5 -- 187:33-36

theorem exercise_3_5_6 (e : a < b) (h : RI f a b) (c : ContinuousOn g (Icc (lo f a b) (hi f a b)))
    (u v : ℕ → ℕ → ℝ)
    (k : ∀ n : ℕ, 0 < n → ∀ i < n, let d := (b-a)/n
      u n i ∈ Icc (a+i*d) (a+(i+1:ℝ)*d) ∧ v n i ∈ Icc (a+i*d) (a+(i+1:ℝ)*d)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, |g (f (u n i))-g (f (v n i))|)/n)
      atTop (𝓝 0) := by
  have H := exercise_3_5_5 e h c
  have B := sub_pos.mpr e
  apply Metric.tendsto_nhds.mpr
  intro ε t
  obtain ⟨δ,m,W⟩ := exercise_3_2_4 e.le (remark_5_1_15 H) (mul_pos t B)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (b-a)).eventually (gt_mem_nhds m)] with n hn l
  have N : (0:ℝ) < n := by exact_mod_cast hn
  let d := (b-a)/n
  obtain ⟨p,i,j⟩ := grid e n hn
  have R := W p (p.imp i fun _ _ _ _ _ r => r.trans_lt l)
  rw [(p182_l03 p).2,j] at R
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),← mul_lt_mul_iff_left₀ B,
    div_mul_eq_mul_div,mul_div_assoc,Finset.sum_mul]
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) R
  intro r hr
  have s := Finset.mem_range.mp hr
  obtain ⟨U,V⟩ := k n hn r s
  have L : a ≤ a+r*d := le_add_of_nonneg_right (by unfold d; positivity)
  have Q : a+(r+1:ℝ)*d ≤ b := by
    have z : (r:ℝ)+1 ≤ n := by exact_mod_cast s
    have J := mul_le_mul_of_nonneg_right z (show 0 ≤ d by unfold d; positivity)
    unfold d at J; rw [mul_div_cancel₀ _ N.ne'] at J; linarith
  have D := (H.2.1.sub L Q).localBounds
  have A := D _ U
  have B' := D _ V
  simp only [Function.comp_apply,d] at A B'
  exact mul_le_mul_of_nonneg_right (abs_le.mpr
    ⟨by linarith [A.1,B'.2],by linarith [A.2,B'.1]⟩) (by positivity)
abbrev MeanAbsoluteDisagreementOfTwoTagArrays := @exercise_3_5_6 -- 187:37-54

theorem exercise_3_5_7 (h : RI f a b) (k : NullByPrefixes s)
    (w : ∀ x ∈ Icc a b, x ∉ s → f x = 0) : area f a b = 0 := by
  apply h.determine
  intro p
  have t : p.tag f 0 := by
    induction p with
    | point => rfl
    | @cell x y e =>
      have N : ¬ Ioo x y ⊆ s := by
        intro u
        have z := (definition_6_30_iff _).mp (prefix_iff.mp (p186_l03 u k))
        rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at z; linarith
      obtain ⟨r,hr,l⟩ := not_subset.mp N
      exact ⟨r,Ioo_subset_Icc_self hr,by rw [w r (Ioo_subset_Icc_self hr) l,zero_mul]⟩
    | join p q l r =>
      obtain ⟨i,j⟩ := (proposition_5_2_2 p.le q.le).1.mp h
      exact ⟨0,0,l i (fun x hx => w x (Icc_subset_Icc le_rfl q.le hx)),
        r j (fun x hx => w x (Icc_subset_Icc p.le le_rfl hx)),by ring⟩
  exact p.sandwich h.2.1 t
abbrev NullSupportForcesZeroArea := @exercise_3_5_7 -- 187:55-60

theorem exercise_3_5_8 (i : RI f a b) (j : RI g a b) (k : NullByPrefixes s)
    (w : EqOn f g (Icc a b \ s)) : area f a b = area g a b := by
  have z := exercise_3_5_7 (i.sub j).1 k (fun _ hx u => sub_eq_zero.mpr (w ⟨hx,u⟩))
  exact sub_eq_zero.mp ((i.sub j).2.symm.trans z)
abbrev NullChangesBetweenIntegrableFunctions := @exercise_3_5_8 -- 187:61-69

end Trench.IntroductionToRealAnalysis.Chapter03

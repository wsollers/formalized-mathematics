import Zoerich.MathematicalAnalysis1.Chapter04.Local
import Zoerich.MathematicalAnalysis1.Chapter02.Intervals
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

namespace Zoerich.MathematicalAnalysis1.Chapter04
noncomputable section
open Filter Topology Set
variable {a b c : ℝ} {f : ℝ → ℝ}

-- 179:49-50 definition GlobalProperty | A predicate on the full restriction depends only on the values throughout E.
theorem p179_l49 (E : Set ℝ) (P : (ℝ → ℝ) → Prop) :
    (∀ f g, EqOn f g E → (P f ↔ P g)) ↔
      ∃ Q : (E → ℝ) → Prop, ∀ f, P f ↔ Q (fun x => f x) := by
  constructor
  · intro h
    refine ⟨fun u => ∃ g : ℝ → ℝ, (fun x : E => g x) = u ∧ P g,fun f =>
      ⟨fun i => ⟨f,rfl,i⟩,fun ⟨g,e,j⟩ => (h g f ?_).mp j⟩⟩
    exact fun x hx => congrFun e ⟨x,hx⟩
  rintro ⟨Q,h⟩ f g e
  rw [h f,h g,show (fun x : E => f x) = fun x : E => g x from funext fun x => e x.2]

-- 179:51-180:12 theorem BolzanoCauchy | A strict change of sign on a closed interval yields a zero.
theorem theorem_4_2_2 (h : a ≤ b) (t : ContinuousOn f (Icc a b)) (p : f a * f b < 0) :
    ∃ c ∈ Icc a b, f c = 0 := by
  rcases mul_neg_iff.mp p with ⟨u,v⟩|⟨u,v⟩
  · exact intermediate_value_Icc' h t ⟨v.le,u.le⟩
  exact intermediate_value_Icc h t ⟨u.le,v.le⟩

def halve (f : ℝ → ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let m := (s.1+s.2)/2
  if f m = 0 then (m,m) else if f s.1 * f m ≤ 0 then (s.1,m) else (m,s.2)

abbrev bracket (s : ℝ × ℝ) := Icc s.1 s.2

-- 180:13-16 claim HalvingStep | Keep a sign bracket or stop at an exact midpoint zero.
theorem p180_l13 (s : ℝ × ℝ) (h : s.1 ≤ s.2) (p : f s.1 * f s.2 ≤ 0) :
    let t := halve f s
    t.1 ≤ t.2 ∧ bracket t ⊆ bracket s ∧ t.2-t.1 ≤ (s.2-s.1)/2 ∧ f t.1*f t.2 ≤ 0 := by
  dsimp [halve,bracket]
  split_ifs with e k
  · exact ⟨le_rfl,Icc_subset_Icc (by linarith) (by linarith),by linarith,by simp [e]⟩
  · exact ⟨by linarith,Icc_subset_Icc le_rfl (by linarith),by linarith,k⟩
  refine ⟨by linarith,Icc_subset_Icc (by linarith) le_rfl,by linarith,?_⟩
  rcases mul_pos_iff.mp (lt_of_not_ge k) with ⟨u,v⟩|⟨u,v⟩
  · exact mul_nonpos_of_nonneg_of_nonpos v.le (le_of_not_gt fun j => p.not_gt (mul_pos u j))
  exact mul_nonpos_of_nonpos_of_nonneg v.le
    (le_of_not_gt fun j => p.not_gt (mul_pos_of_neg_of_neg u j))

-- 180:17-36 remark BisectionAlgorithm | Both endpoint sequences converge to the unique common point, a root.
theorem p180_l17 (h : a ≤ b) (t : ContinuousOn f (Icc a b)) (p : f a*f b < 0) :
    let s := fun n : ℕ => (halve f)^[n] (a,b)
    Antitone (fun n => bracket (s n)) ∧
    (∀ n, (s n).2-(s n).1 ≤ (b-a)*(1/2:ℝ)^n) ∧
    ∃ c, (∀ n, c ∈ bracket (s n)) ∧ (∀ d, (∀ n, d ∈ bracket (s n)) → d = c) ∧
      Tendsto (fun n => (s n).1) atTop (𝓝 c) ∧ Tendsto (fun n => (s n).2) atTop (𝓝 c) ∧
      f c = 0 := by
  intro s
  have recu (n : ℕ) : s (n+1) = halve f (s n) := Function.iterate_succ_apply' _ _ _
  have inv (n : ℕ) : (s n).1 ≤ (s n).2 ∧ f (s n).1*f (s n).2 ≤ 0 := by
    induction n with
    | zero => exact ⟨h,p.le⟩
    | succ n ih =>
      rw [recu]
      have k := p180_l13 _ ih.1 ih.2
      exact ⟨k.1,k.2.2.2⟩
  have step (n : ℕ) := p180_l13 _ (inv n).1 (inv n).2
  have nest : Antitone (fun n => bracket (s n)) := antitone_nat_of_succ_le fun n => by
    dsimp only; rw [recu]; exact (step n).2.1
  have bound (n : ℕ) : (s n).2-(s n).1 ≤ (b-a)*(1/2:ℝ)^n := by
    induction n with
    | zero => simp [s]
    | succ n ih => rw [recu,pow_succ]; exact (step n).2.2.1.trans (by linarith)
  have lim : Tendsto (fun n : ℕ => (b-a)*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (b-a)
  obtain ⟨c,mem,uniq⟩ := Chapter02.lemma_2_3_1 _ _ (fun n => (inv n).1) nest
  have close (ε : ℝ) (q : 0 < ε) : ∀ᶠ n in atTop, (s n).2-(s n).1 < ε :=
    (lim.eventually (gt_mem_nhds q)).mono fun n hn => (bound n).trans_lt hn
  have ends (u : ℕ → ℝ) (hu : ∀ n, u n ∈ bracket (s n)) :
      Tendsto u atTop (𝓝[Icc a b] c) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_,
      Eventually.of_forall fun n => nest (Nat.zero_le n) (hu n)⟩
    intro ε q
    filter_upwards [close ε q] with n hn
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [(hu n).1,(hu n).2,(mem n).1,(mem n).2]
  have l := ends (fun n => (s n).1) fun n => left_mem_Icc.mpr (inv n).1
  have r := ends (fun n => (s n).2) fun n => right_mem_Icc.mpr (inv n).1
  have tc := (t c (mem 0)).tendsto
  have k : f c * f c ≤ 0 := le_of_tendsto ((tc.comp l).mul (tc.comp r))
    (Eventually.of_forall fun n => (inv n).2)
  exact ⟨nest,bound,c,mem,uniq (fun ε q => (close ε q).exists),
    l.mono_right nhdsWithin_le_nhds,r.mono_right nhdsWithin_le_nhds,by nlinarith⟩

-- 180:37-46 remark ConnectedCrossing | Preconnectedness is sufficient for a continuous sign change to pass through zero.
theorem p180_l37 {E : Set ℝ} (h : IsPreconnected E) (t : ContinuousOn f E)
    (u : a ∈ E) (v : b ∈ E) (p : 0 < f a) (q : f b < 0) : 0 ∈ f '' E :=
  h.intermediate_value v u t ⟨q.le,p.le⟩

-- 180:39-46 counterexample SeparatedPieces | The values on the two disjoint closed segments are minus one and one.
theorem p180_l39 :
    let E := Icc (0:ℝ) 1 ∪ Icc 2 3
    let g := fun x : ℝ => if x ≤ 1 then (-1:ℝ) else 1
    ContinuousOn g E ∧ g 0 = -1 ∧ g 3 = 1 ∧ 0 ∉ g '' E := by
  refine ⟨(continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr
    ⟨(continuousOn_const (c := (-1:ℝ))).congr fun x hx => if_pos hx.2,
      (continuousOn_const (c := (1:ℝ))).congr fun x hx => if_neg (by linarith [hx.1])⟩,
    by norm_num,by norm_num,?_⟩
  rintro ⟨x,_,e⟩; split at e <;> norm_num at e

-- 180:47-53 corollary IntermediateLevel | Take either order of the values, and work on the subinterval between the arguments.
theorem corollary_4_2_theorem_2 {l r : ℝ} (t : ContinuousOn f (Ioo l r))
    (u : a ∈ Ioo l r) (v : b ∈ Ioo l r) (w : c ∈ uIcc (f a) (f b)) :
    c ∈ f '' uIcc a b :=
  intermediate_value_uIcc (t.mono (ordConnected_Ioo.uIcc_subset u v)) w

-- 180:57-58 notation IntervalMaps | C[a,b] uses the interval as its source type.
abbrev p180_l57 (a b : ℝ) := p173_l25 (Icc a b)

-- 180:55-181:5 theorem WeierstrassExtrema | Both bounds exist and both are attained, even on a singleton.
theorem theorem_4_2_3 (h : a ≤ b) (t : ContinuousOn f (Icc a b)) :
    Bornology.IsBounded (f '' Icc a b) ∧
    (∃ x ∈ Icc a b, IsMaxOn f (Icc a b) x) ∧ (∃ y ∈ Icc a b, IsMinOn f (Icc a b) y) :=
  ⟨(isCompact_Icc.image_of_continuousOn t).isBounded,
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h) t,
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h) t⟩

-- 181:6-16 claim FiniteLocalBounds | Extract finitely many open local bounds with a common maximum.
theorem p181_l06 (h : a ≤ b) (t : ContinuousOn f (Icc a b)) :
    ∃ (r : Icc a b → ℝ) (s : Finset (Icc a b)) (m : Icc a b),
      m ∈ s ∧ (∀ x ∈ s, 0 < r x ∧ |f x| ≤ |f m|) ∧
      ∀ y ∈ Icc a b, ∃ x ∈ s, y ∈ Metric.ball (x:ℝ) (r x) ∧ |f y| ≤ |f x|+1 := by
  have k (x : Icc a b) : ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Metric.ball (x:ℝ) r ∩ Icc a b, |f y| ≤ |f x|+1 := by
    obtain ⟨U,u,z⟩ := theorem_4_2_1_1 x.2 (t _ x.2)
    obtain ⟨r,p,v⟩ := Metric.mem_nhds_iff.mp u
    exact ⟨r,p,fun y i => z y ⟨v i.1,i.2⟩⟩
  choose r hr using k
  obtain ⟨s,u⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Icc a b => Metric.ball (x:ℝ) (r x)) (fun _ => Metric.isOpen_ball)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,Metric.mem_ball_self (hr ⟨y,hy⟩).1⟩)
  obtain ⟨j,i,_⟩ := mem_iUnion₂.mp (u (left_mem_Icc.mpr h))
  obtain ⟨m,p,q⟩ := s.exists_max_image (fun x => |f x|) ⟨j,i⟩
  refine ⟨r,s,m,p,fun x hx => ⟨(hr x).1,q x hx⟩,fun y hy => ?_⟩
  obtain ⟨x,i,v⟩ := mem_iUnion₂.mp (u hy)
  exact ⟨x,i,v,(hr x).2 _ ⟨v,hy⟩⟩

lemma reciprocalGap {E : Set ℝ} (ne : E.Nonempty) (t : ContinuousOn f E)
    (p : ∀ x ∈ E, 0 < f x) (q : ∀ ε : ℝ, 0 < ε → ∃ x ∈ E, f x < ε) :
    ContinuousOn (fun x => 1 / f x) E ∧ ¬ BddAbove ((fun x => 1 / f x) '' E) := by
  refine ⟨continuousOn_const.div t (fun x i => (p x i).ne'),?_⟩
  rintro ⟨M,h⟩
  obtain ⟨x,i,k⟩ := q (1/(|M|+1)) (by positivity)
  have z := h (mem_image_of_mem (fun x => 1 / f x) i)
  have e := one_div_lt_one_div_of_lt (p x i) k
  rw [one_div_one_div] at e
  change 1/f x ≤ M at z
  linarith [le_abs_self M]

-- 181:17-28 claim UnattainedBounds | An unattained supremum or infimum makes the corresponding reciprocal gap unbounded.
theorem p181_l17 {E : Set ℝ} (ne : E.Nonempty) (t : ContinuousOn f E)
    (h : Bornology.IsBounded (f '' E)) :
    let M := sSup (f '' E)
    let m := sInf (f '' E)
    (M ∉ f '' E → ContinuousOn (fun x => 1/(M-f x)) E ∧
      ¬ BddAbove ((fun x => 1/(M-f x)) '' E)) ∧
    (m ∉ f '' E → ContinuousOn (fun x => 1/(f x-m)) E ∧
      ¬ BddAbove ((fun x => 1/(f x-m)) '' E)) := by
  intro M m
  constructor
  · intro n
    refine reciprocalGap ne (continuousOn_const.sub t) (fun x hx =>
      sub_pos.mpr ((le_csSup h.bddAbove (mem_image_of_mem f hx)).lt_of_ne
        (fun e => n ⟨x,hx,e⟩))) ?_
    intro ε p
    obtain ⟨_,⟨x,i,rfl⟩,j⟩ := exists_lt_of_lt_csSup (ne.image f) (sub_lt_self M p)
    exact ⟨x,i,by dsimp; linarith⟩
  intro n
  refine reciprocalGap ne (t.sub continuousOn_const) (fun x hx =>
    sub_pos.mpr ((csInf_le h.bddBelow (mem_image_of_mem f hx)).lt_of_ne
      (fun e => n ⟨x,hx,e.symm⟩))) ?_
  intro ε p
  obtain ⟨_,⟨x,i,rfl⟩,j⟩ := exists_lt_of_csInf_lt (ne.image f) (lt_add_of_pos_right m p)
  exact ⟨x,i,by dsimp; linarith⟩

-- 181:30-33 counterexample MissingEndpoints | Identity has neither extremum on the unit open interval; reciprocal is unbounded there.
theorem p181_l30 :
    let E := Ioo (0:ℝ) 1
    ContinuousOn id E ∧ (∀ x ∈ E, ¬ IsMaxOn id E x ∧ ¬ IsMinOn id E x) ∧
    ContinuousOn (fun x => 1/x) E ∧ ¬ BddAbove ((fun x => 1/x) '' E) := by
  intro E
  refine ⟨continuousOn_id,fun x hx => ?_,reciprocalGap (nonempty_Ioo.mpr zero_lt_one)
    continuousOn_id (fun _ i => i.1) ?_⟩
  · obtain ⟨l,u,v⟩ := exists_between hx.1
    obtain ⟨r,p,q⟩ := exists_between hx.2
    exact ⟨fun k => p.not_ge (k (show r ∈ E from ⟨hx.1.trans p,q⟩)),
      fun k => v.not_ge (k (show l ∈ E from ⟨u,v.trans hx.2⟩))⟩
  intro ε p
  obtain ⟨x,i,j⟩ := exists_between (lt_min zero_lt_one p)
  exact ⟨x,⟨i,(lt_min_iff.mp j).1⟩,(lt_min_iff.mp j).2⟩

-- 181:34-36 definition IntervalCompactness | Interval covers characterize compactness on the real line.
theorem p181_l34 (E : Set ℝ) : IsCompact E ↔
    ∀ (ι : Type) (l r : ι → ℝ), E ⊆ ⋃ i, Ioo (l i) (r i) →
      ∃ s : Finset ι, E ⊆ ⋃ i ∈ s, Ioo (l i) (r i) := by
  refine ⟨fun h _ _ _ => h.elim_finite_subcover _ (fun _ => isOpen_Ioo),fun h => ?_⟩
  apply isCompact_of_finite_subcover
  intro ι U op cover
  have k (x : E) : ∃ i l r, (x:ℝ) ∈ Ioo l r ∧ Ioo l r ⊆ U i := by
    obtain ⟨i,t⟩ := mem_iUnion.mp (cover x.2)
    obtain ⟨l,r,u,v⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((op i).mem_nhds t)
    exact ⟨i,l,r,u,v⟩
  choose j l r hj using k
  obtain ⟨s,p⟩ := h E l r fun x i => mem_iUnion.mpr ⟨⟨x,i⟩,(hj ⟨x,i⟩).1⟩
  classical
  refine ⟨s.image j,fun x i => ?_⟩
  obtain ⟨y,u,v⟩ := mem_iUnion₂.mp (p i)
  exact mem_biUnion (Finset.mem_image_of_mem _ u) ((hj y).2 v)

abbrev GlobalProperty := @p179_l49
abbrev BolzanoCauchy := @theorem_4_2_2
abbrev HalvingStep := @p180_l13
abbrev BisectionAlgorithm := @p180_l17
abbrev ConnectedCrossing := @p180_l37
abbrev SeparatedPieces := @p180_l39
abbrev IntermediateLevel := @corollary_4_2_theorem_2
abbrev IntervalMaps := @p180_l57
abbrev WeierstrassExtrema := @theorem_4_2_3
abbrev FiniteLocalBounds := @p181_l06
abbrev UnattainedBounds := @p181_l17
abbrev MissingEndpoints := @p181_l30
abbrev IntervalCompactness := @p181_l34

end
end Zoerich.MathematicalAnalysis1.Chapter04

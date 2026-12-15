import Tao.Analysis1.Chapter11.Products
import Tao.Analysis1.Chapter09.HeineCantor
import Mathlib.Tactic.Positivity

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set Chapter09
open scoped Classical
variable {I J : Set ℝ} {P : Finset (Set ℝ)} {α f : ℝ → ℝ} {a b d ε : ℝ}

theorem Edges.box (e : Edges I a b) : Box I := by
  rcases e.forms with rfl|rfl|rfl|rfl
  · exact boxCC
  · exact boxCO
  · exact boxOC
  exact boxOO

theorem Box.cases (i : Box I) : I.Subsingleton ∨ ∃ a b, a < b ∧ Edges I a b := by
  rcases I.eq_empty_or_nonempty with rfl|n
  · exact .inl subsingleton_empty
  have e := exercise_11_1_1_hint i n
  rcases e.1.eq_or_lt with h|h
  · left
    apply Set.Subsingleton.anti _ e.2.2
    rw [h,Icc_self]
    exact subsingleton_singleton
  exact .inr ⟨_,_,h,e⟩

theorem p303_l08 (n : ℕ) (h : Edges I a b) (k : 0 < d) (v : b-a = (n+1:ℝ)*d) :
    ∃ P, Part I P ∧ P.card = n+1 ∧ ∀ J ∈ P, width J = d := by
  induction n generalizing I a with
  | zero =>
    have e : width I = b-a := h.value id
    exact ⟨_,Part.one h.box,by simp,by simpa [e] using (show b-a=d by simpa using v)⟩
  | succ n ih =>
    push_cast at v
    have t : a+d < b := by nlinarith [show 0 ≤ (n:ℝ)*d by positivity]
    let L := I ∩ Iio (a+d)
    let R := I ∩ Ici (a+d)
    have l : Edges L a (a+d) := ⟨by linarith,
      fun _ m => ⟨h.2.1 ⟨m.1,m.2.trans t⟩,m.2⟩,fun _ m => ⟨(h.2.2 m.1).1,le_of_lt m.2⟩⟩
    have r : Edges R (a+d) b := ⟨t.le,fun _ m => ⟨h.2.1 ⟨by linarith [m.1],m.2⟩,m.1.le⟩,
      fun _ m => ⟨m.2,(h.2.2 m.1).2⟩⟩
    obtain ⟨Q,q,c,y⟩ := ih r (by linarith)
    have z : Disjoint L R := disjoint_left.mpr fun _ u w => (show _ < a+d from u.2).not_ge w.2
    have u : L ∪ R = I := by ext; simp [L,R]; grind
    have m : L ∉ Q := by
      intro j
      obtain ⟨x,xh⟩ := (nonempty_Ioo.mpr (show a < a+d by linarith)).mono l.2.1
      exact disjoint_left.mp z xh (q.sub L j xh)
    refine ⟨insert L Q,by simpa using (Part.one l.box).union q h.box u z,
      by rw [Finset.card_insert_of_notMem m,c],?_⟩
    intro J j
    rcases Finset.mem_insert.mp j with rfl|j
    · exact (l.value id).trans (show a+d-a=d by ring)
    exact y J j
abbrev EqualCellsAllEndpointConventions := @p303_l08

theorem p303_l06 (h : Edges I a b) (k : a < b) (t : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ (b-a)/n < ε ∧ ∃ P, Part I P ∧ P.card = n ∧
      ∀ J ∈ P, width J = (b-a)/n := by
  obtain ⟨n,l⟩ := exists_nat_gt ((b-a)/ε)
  have u : 0 < (n:ℝ)+1 := by positivity
  have e := (div_lt_iff₀ t).mp l
  refine ⟨n+1,Nat.succ_pos _,?_,?_⟩
  · push_cast; apply (div_lt_iff₀ u).mpr; linarith
  push_cast
  exact p303_l08 n h (div_pos (sub_pos.mpr k) u) (mul_div_cancel₀ _ u.ne').symm
abbrev ArbitrarilyFineUniformGrid := @p303_l06

theorem Box.dist (j : Box J) {x y : ℝ} (m : x ∈ J) (n : y ∈ J) : |x-y| ≤ width J := by
  change |x-y| ≤ sSup J - sInf J
  rw [abs_le]
  constructor <;> linarith [(j.bounds m).1,(j.bounds m).2,(j.bounds n).1,(j.bounds n).2]

theorem p303_l43 (n : J.Nonempty) (b : Bound J f)
    (h : ∀ x ∈ J, ∀ y ∈ J, |f x - f y| ≤ ε) : highCell f J - lowCell f J ≤ ε := by
  have k : highCell f J - ε ≤ lowCell f J := by
    apply le_csInf (n.image f)
    rintro _ ⟨y,v,rfl⟩
    apply sub_le_iff_le_add.mpr
    apply csSup_le (n.image f)
    rintro _ ⟨x,u,rfl⟩
    linarith [(abs_le.mp (h x u y v)).2]
  linarith
abbrev CellOscillationBound := @p303_l43

theorem exercise_11_8_4_hint (p : Part I P) (w : PositiveOn α I) (b : Bound I f)
    (m : ∀ J ∈ P, width J < d)
    (v : ∀ x ∈ I, ∀ y ∈ I, |x-y| ≤ d → |f x-f y| ≤ ε) :
    weighted α P (highCell f) - weighted α P (lowCell f) ≤ ε * inc α I := by
  rw [weighted_all,weighted_all,← Finset.sum_sub_distrib,lemma_11_8_4 p α,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro J j
  rcases J.eq_empty_or_nonempty with rfl|n
  · simp
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (p303_l43 n (b.sub (p.sub J j)) (fun x u y t =>
    v x (p.sub J j u) y (p.sub J j t) (((p.cell J j).dist u t).trans (m J j).le)))
    (w J (p.cell J j) (p.sub J j))
abbrev OrdinaryMeshWeightedError := @exercise_11_8_4_hint

theorem uniformBound (i : Box I) (h : CommonRadius I f) : Bound I f := by
  have c : Confined I := (definition_9_1_22_iff I).mpr
    ((Metric.isBounded_Icc _ _).subset i.bounds)
  obtain ⟨M,_,m⟩ := exercise_9_9_5 h (Subset.rfl : I ⊆ I) c
  exact ⟨M,fun x k => abs_le.mpr (m (mem_image_of_mem _ k))⟩

theorem exercise_11_8_4 (i : Box I) (w : PositiveOn α I) (h : CommonRadius I f) :
    StieltjesIntegrable α I f := by
  rcases i.cases with s|⟨a,b,k,v⟩
  · exact ⟨_,Has.small w s f⟩
  refine ⟨_,byGap w ?_⟩
  intro ε e
  obtain ⟨η,l,r⟩ := exists_pos_mul_lt e (inc α I)
  obtain ⟨δ,t,u⟩ := h η l
  obtain ⟨n,_,m,P,p,_,q⟩ := p303_l06 v k t
  have z := uniformBound i h
  obtain ⟨L,R,g,x,y⟩ := p.bracket z α
  refine ⟨L,R,g,?_⟩
  rw [x,y]
  exact (exercise_11_8_4_hint p w z (fun J j => (q J j).trans_lt m) u).trans_lt
    ((mul_comm _ _).trans_lt r)
abbrev UniformStieltjesIntegrability := @exercise_11_8_4

theorem theorem_11_5_1 (i : Box I) (h : CommonRadius I f) : RiemannIntegrable I f :=
  exercise_11_8_4 i (positiveId I) h
abbrev UniformRiemannIntegrability := @theorem_11_5_1

theorem corollary_11_5_2 (h : ContinuousOn f (Icc a b)) : RiemannIntegrable (Icc a b) f := by
  rcases lt_trichotomy a b with d|rfl|d
  · exact theorem_11_5_1 boxCC (theorem_9_9_16 d h)
  · rw [Icc_self]; exact ⟨_,remark_11_3_8 subsingleton_singleton f⟩
  rw [Icc_eq_empty_of_lt d]; exact ⟨_,remark_11_3_8 subsingleton_empty f⟩
abbrev IntegrateContinuousSegment := @corollary_11_5_2

theorem p304_l23 : ContinuousOn (fun x : ℝ => 1/x) (Ioo 0 1) ∧
    ¬ RiemannIntegrable (Ioo 0 1) (fun x => 1/x) := by
  refine ⟨continuousOn_const.div continuousOn_id (fun _ m => m.1.ne'),remark_11_3_6 ?_⟩
  rintro ⟨M,t⟩
  obtain ⟨x,m,k⟩ := reciprocalLarge M
  exact k.not_ge ((le_abs_self _).trans (t x m))
abbrev OpenReciprocalNotIntegrable := p304_l23

end Tao.Analysis1.Chapter11

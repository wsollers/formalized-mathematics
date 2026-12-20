import Lebl.BasicAnalysis1.Chapter05.Additivity
import Lebl.BasicAnalysis1.Chapter03.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Set Filter MeasureTheory
open scoped Topology
variable {a b c d x y v : ℝ} {f g : ℝ → ℝ}

theorem RI.determine (h : RI f a b) (w : ∀ p : Part a b, p.L f ≤ v ∧ v ≤ p.U f) :
    area f a b = v := by
  rw [area_of_le h.1]
  refine le_antisymm (csSup_le ⟨_,single h.1,rfl⟩ ?_) ?_
  · rintro _ ⟨p,rfl⟩; exact (w p).1
  rw [h.2.2]
  refine le_csInf ⟨_,single h.1,rfl⟩ ?_
  rintro _ ⟨p,rfl⟩; exact (w p).2

-- A numerical bridge on the common domain, not an integrability criterion.
theorem p185_l60 (h : RI f a b) (k : IntervalIntegrable f volume a b) :
    area f a b = ∫ t in a..b, f t := by
  apply h.determine
  intro p
  induction p with
  | point => simp [Part.L,Part.U,Part.sum]
  | @cell x y e =>
    have i := intervalIntegral.integral_mono_on e.le
      (intervalIntegrable_const (c := lo f x y)) k fun t ht => (h.2.1.localBounds t ht).1
    have j := intervalIntegral.integral_mono_on e.le k
      (intervalIntegrable_const (c := hi f x y)) fun t ht => (h.2.1.localBounds t ht).2
    simpa [Part.L,Part.U,Part.sum,intervalIntegral.integral_const,smul_eq_mul,mul_comm]
      using And.intro i j
  | @join x y z p q l r =>
    obtain ⟨u,v⟩ := (proposition_5_2_2 p.le q.le).1.mp h
    have i := k.mono_set (show uIcc x y ⊆ uIcc x z by
      rw [uIcc_of_le p.le,uIcc_of_le h.1]; exact Icc_subset_Icc le_rfl q.le)
    have j := k.mono_set (show uIcc y z ⊆ uIcc x z by
      rw [uIcc_of_le q.le,uIcc_of_le h.1]; exact Icc_subset_Icc p.le le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals i j]
    exact ⟨add_le_add (l u i).1 (r v j).1,add_le_add (l u i).2 (r v j).2⟩
abbrev CommonDomainIntervalIntegral := @p185_l60

theorem compactBounds (e : a ≤ b) (h : ContinuousOn f (Icc a b)) : Bd f a b := by
  obtain ⟨x,_,i⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr e) h
  obtain ⟨y,_,j⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr e) h
  exact ⟨f x,f y,fun _ ht => ⟨i ht,j ht⟩⟩

theorem oscillation (e : a ≤ b) (h : Bd f a b) (w : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
    f x - f y ≤ d) : hi f a b - lo f a b ≤ d := by
  apply sub_le_iff_le_add.mpr
  apply csSup_le ((nonempty_Icc.mpr e).image f)
  rintro _ ⟨x,hx,rfl⟩
  apply sub_le_iff_le_add'.mp
  apply le_csInf ((nonempty_Icc.mpr e).image f)
  rintro _ ⟨y,hy,rfl⟩
  linarith [w x hx y hy]

theorem lemma_5_2_7 (e : a ≤ b) (h : ContinuousOn f (Icc a b)) : RI f a b := by
  have k := compactBounds e h
  refine integrableOfSmallGaps k fun ε u => ?_
  obtain ⟨η,i,j⟩ := smallProduct (b-a) u
  obtain ⟨δ,l,r⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h) η i
  obtain ⟨p,hp⟩ := smallGrid e l
  refine ⟨p,?_⟩
  rw [(p182_l03 p (f := f)).2]
  have t : p.all (fun x y => hi f x y - lo f x y ≤ η) := by
    apply p.imp hp
    intro x y hx hxy hy v
    apply oscillation hxy.le (k.sub hx hy)
    intro z hz w hw
    have s := Icc_subset_Icc hx hy
    have m := r z (s hz) w (s hw) (by
      rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hz.1,hz.2,hw.1,hw.2])
    rw [Real.dist_eq] at m
    exact (le_abs_self _).trans m.le
  have s := p.mono (v := fun x y => hi f x y - lo f x y) (w := fun _ _ => η) t
  rw [p.const] at s; linarith
abbrev ContinuousOnCompactIntegrable := @lemma_5_2_7

theorem continuousBridge (e : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    area f a b = ∫ t in a..b, f t := p185_l60 (lemma_5_2_7 e h)
  (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le e]; exact h))

theorem lemma_5_2_8 (h : Bd f a b) {u v : ℕ → ℝ}
    (w : ∀ n, a ≤ u n ∧ u n ≤ v n ∧ v n ≤ b)
    (l : Tendsto u atTop (𝓝 a)) (r : Tendsto v atTop (𝓝 b)) (k : ∀ n, RI f (u n) (v n)) :
    RI f a b ∧ Tendsto (fun n => area f (u n) (v n)) atTop (𝓝 (area f a b)) := by
  have e := (w 0).1.trans ((w 0).2.1.trans (w 0).2.2)
  obtain ⟨m,M,t⟩ := h
  have z (n : ℕ) :
      upper f a b - M*((u n-a)+(b-v n)) ≤ area f (u n) (v n) ∧
      area f (u n) (v n) ≤ lower f a b - m*((u n-a)+(b-v n)) := by
    obtain ⟨i,j,s⟩ := w n
    obtain ⟨o,p⟩ := lemma_5_2_1 i (j.trans s) ⟨_,_,t⟩
    obtain ⟨q,d⟩ := lemma_5_2_1 j s ⟨_,_,t.sub i le_rfl⟩
    obtain ⟨l₁,_,l₂⟩ := proposition_5_1_8 (t.sub le_rfl (j.trans s)) i
    obtain ⟨r₁,_,r₂⟩ := proposition_5_1_8 (t.sub (i.trans j) le_rfl) s
    rw [area_of_le j]
    constructor <;> linarith [(k n).2.2]
  have s : Tendsto (fun n => (u n-a)+(b-v n)) atTop (𝓝 0) := by
    simpa using (l.sub_const a).add (r.const_sub b)
  have i := (s.const_mul M).const_sub (upper f a b)
  have j := (s.const_mul m).const_sub (lower f a b)
  simp only [mul_zero,sub_zero] at i j
  have eq := le_antisymm (Bd.order ⟨_,_,t⟩ e) (le_of_tendsto_of_tendsto i j
    (Eventually.of_forall fun n => (z n).1.trans (z n).2))
  conv at i => rhs; rw [← eq]
  rw [area_of_le e]
  exact ⟨⟨e,⟨_,_,t⟩,eq⟩,tendsto_of_tendsto_of_tendsto_of_le_of_le i j
    (fun n => (z n).1) (fun n => (z n).2)⟩
abbrev ExhaustionByInteriorIntervals := @lemma_5_2_8

theorem exhaust (e : a < b) :
    ∃ u v : ℕ → ℝ, (∀ n, a < u n ∧ u n < v n ∧ v n < b) ∧
      Tendsto u atTop (𝓝 a) ∧ Tendsto v atTop (𝓝 b) := by
  let d := fun n : ℕ => (b-a)/(n+3:ℝ)
  have s : Tendsto d atTop (𝓝 0) := by
    simpa [d,Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat (b-a)).comp
      (tendsto_add_atTop_nat 3)
  refine ⟨fun n => a+d n,fun n => b-d n,fun n => ?_,by simpa using s.const_add a,
    by simpa using s.const_sub b⟩
  have i : 0 < d n := div_pos (sub_pos.mpr e) (by positivity)
  have j : d n < (b-a)/2 := div_lt_div_of_pos_left (sub_pos.mpr e) (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem avoidsInsert {s : Set ℝ} (h : x ≠ y) (k : x ∉ s) : x ∉ insert y s := by
  simp [h,k]

theorem finiteCuts {P : ℝ → ℝ → Prop} (e : a ≤ b) {s : Set ℝ} (hs : s.Finite)
    (join : ∀ x y z, a ≤ x → x ≤ y → y ≤ z → z ≤ b → P x y → P y z → P x z)
    (base : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ t ∈ Ioo x y, t ∉ s) → P x y) : P a b := by
  induction s, hs using Set.Finite.induction_on generalizing a b with
  | empty => exact base a b le_rfl e le_rfl (by simp)
  | @insert t s ht hs ih =>
    by_cases w : t ∈ Ioo a b
    · apply join a t b le_rfl w.1.le w.2.le le_rfl
      · exact ih w.1.le (fun x y z l i j r => join x y z l i j (r.trans w.2.le))
          fun x y l i r k => base x y l i (r.trans w.2.le) fun u hu =>
            avoidsInsert (hu.2.trans_le r).ne (k u hu)
      · exact ih w.2.le (fun x y z l i j r => join x y z (w.1.le.trans l) i j r)
          fun x y l i r k => base x y (w.1.le.trans l) i r fun u hu =>
            avoidsInsert (l.trans_lt hu.1).ne' (k u hu)
    · exact ih e join fun x y l i r k => base x y l i r fun u hu =>
        avoidsInsert (fun eq => w (eq ▸ (show u ∈ Ioo a b from ⟨l.trans_lt hu.1,hu.2.trans_le r⟩))) (k u hu)

def p196_l111 (f : ℝ → ℝ) (a b : ℝ) :=
  {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}.Finite
abbrev FiniteDiscontinuities := p196_l111

theorem theorem_5_2_9 (e : a ≤ b) (h : Bd f a b) (s : FiniteDiscontinuities f a b) :
    RI f a b := by
  refine finiteCuts (P := RI f) e s (fun _ _ _ _ i j _ l r =>
    (proposition_5_2_2 i j).1.mpr ⟨l,r⟩) ?_
  intro x y i j l r
  rcases j.eq_or_lt with rfl|j
  · exact (point f _).1
  obtain ⟨u,v,w,t,z⟩ := exhaust j
  refine (lemma_5_2_8 (h.sub i l) (fun n => ⟨(w n).1.le,(w n).2.1.le,(w n).2.2.le⟩) t z ?_).1
  intro n
  apply lemma_5_2_7 (w n).2.1.le
  intro k hk
  have yk : k ∈ Ioo x y := ⟨(w n).1.trans_le hk.1,hk.2.trans_lt (w n).2.2⟩
  have sub := Icc_subset_Icc (i.trans (w n).1.le) ((w n).2.2.le.trans l)
  exact (show ContinuousWithinAt f (Icc a b) k from not_not.mp fun q => r k yk ⟨sub hk,q⟩).mono sub
abbrev FiniteDiscontinuitiesSuffice := @theorem_5_2_9

theorem exercise_5_2_3 (h : RI f a b) (w : EqOn f g (Ioo a b)) :
    Has g a b (area f a b) := by
  rcases h.1.eq_or_lt with e|e
  · subst b; rw [(point f a).2]; exact point g a
  obtain ⟨u,v,t,l,r⟩ := exhaust e
  have z n := show Has g (u n) (v n) (area f (u n) (v n)) from
    p188_l43 (corollary_5_2_3 h (t n).1.le (t n).2.1.le (t n).2.2.le)
      (fun _ hx => w ⟨(t n).1.trans_le hx.1,hx.2.trans_lt (t n).2.2⟩)
  have k : Bd g a b := by
    obtain ⟨m,M,i⟩ := h.2.1
    refine ⟨min m (min (g a) (g b)),max M (max (g a) (g b)),fun x hx => ?_⟩
    rcases hx.1.eq_or_lt with eq|j
    · subst x; exact ⟨min_le_of_right_le (min_le_left _ _),le_max_of_le_right (le_max_left _ _)⟩
    rcases hx.2.eq_or_lt with eq|s
    · subst x; exact ⟨min_le_of_right_le (min_le_right _ _),le_max_of_le_right (le_max_right _ _)⟩
    rw [← w ⟨j,s⟩]; exact ⟨min_le_of_left_le (i x hx).1,le_max_of_le_left (i x hx).2⟩
  have q n := And.intro (t n).1.le (And.intro (t n).2.1.le (t n).2.2.le)
  obtain ⟨d,m⟩ := lemma_5_2_8 k q l r fun n => (z n).1
  have n := (lemma_5_2_8 h.2.1 q l r fun n => corollary_5_2_3 h (q n).1 (q n).2.1 (q n).2.2).2
  exact ⟨d,tendsto_nhds_unique (m.congr' (Eventually.of_forall fun i => (z i).2)) n⟩
abbrev EndValuesImmaterial := @exercise_5_2_3

theorem proposition_5_2_10 (h : RI f a b) {s : Set ℝ} (hs : s.Finite)
    (w : EqOn f g (Icc a b \ s)) : Has g a b (area f a b) := by
  refine finiteCuts (P := fun x y => Has g x y (area f x y)) h.1 hs ?_ ?_
  · intro x y z i j k l r t
    rw [(proposition_5_2_2 j k).2 (corollary_5_2_3 h i (j.trans k) l)]
    exact r.join t
  · intro x y i j k t
    exact exercise_5_2_3 (corollary_5_2_3 h i j k) fun z hz =>
      w ⟨⟨i.trans hz.1.le,hz.2.le.trans k⟩,t z hz⟩
abbrev ChangingFinitelyManyValues := @proposition_5_2_10

theorem exercise_5_1_9 (h : RI f 0 1) (w : EqOn f g (Ioc 0 1)) :
    Has g 0 1 (area f 0 1) := exercise_5_2_3 h (w.mono Ioo_subset_Ioc_self)
abbrev ChangeAtZero := @exercise_5_1_9

end Lebl.BasicAnalysis1.Chapter05

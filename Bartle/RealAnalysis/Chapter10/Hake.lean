import Bartle.RealAnalysis.Chapter10.Comparisons
import Mathlib.Topology.Order.IsLUB

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Filter Topology Real
open scoped Classical
variable {a b c d L e : ℝ} {f F : ℝ → ℝ} {D : Set ℝ}

/-- The same exhaustion argument works for a missing endpoint and at infinity. -/
theorem patch (u v : ℕ → ℝ) (l : ∀ n, u n < v n) (h : ∀ n, G f (u n) (v n))
    (H : ∀ n, ∀ x ∈ Icc (u n) (v n), GI f (u n) x = F x-F (u n))
    (he : 0 < e) : ∃ B : ℝ → ℝ, Monotone B ∧ (∀ x, 0 ≤ B x ∧ B x ≤ e) ∧
      ∀ t ∈ D, (∃ n, t ∈ Icc (u n) (v n) ∧ Icc (u n) (v n) ∈ 𝓝[D] t) →
        ∀ᶠ x in 𝓝[D] t, |F x-F t-(x-t)*f t| ≤ |B x-B t| := by
  choose A M U using fun n => (h n).control (l n) (show 0 < e/2/2^n by positivity)
  let q n x := A n (clip (u n) (v n) x)-A n (u n)
  have i (n) (x) : clip (u n) (v n) x ∈ Icc (u n) (v n) :=
    ⟨le_min (l n).le (le_max_left ..),min_le_left ..⟩
  have Z (n x) : 0 ≤ q n x := sub_nonneg.mpr ((M n).1 (left_mem_Icc.mpr (l n).le) (i n x) (i n x).1)
  have W (n x) : q n x ≤ e/2/2^n := (sub_le_sub ((M n).1 (i n x) (right_mem_Icc.mpr (l n).le)
    (i n x).2) le_rfl).trans (U n).le
  have S (x) := (summable_geometric_two' e).of_nonneg_of_le (fun n => Z n x) (fun n => W n x)
  have m (n) : Monotone (q n) := fun x y w => sub_le_sub ((M n).1 (i n x) (i n y)
    (min_le_min le_rfl (max_le_max le_rfl w))) le_rfl
  let B x := ∑' n, q n x
  have R : Monotone B := fun x y w => (S x).tsum_le_tsum (fun n => m n w) (S y)
  refine ⟨B,R,fun x => ⟨tsum_nonneg fun n => Z n x,?_⟩,?_⟩
  · exact ((S x).tsum_le_tsum (fun n => W n x) (summable_geometric_two' e)).trans_eq (tsum_geometric_two' e)
  rintro t _ ⟨n,j,k⟩
  have K : 𝓝[D] t ≤ 𝓝[Icc (u n) (v n)] t := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr k)
  filter_upwards [k,((M n).2 t j).filter_mono K] with x hx r
  have Q {y z} (w : y ≤ z) : q n z-q n y ≤ B z-B y := by
    unfold B; rw [← (S z).tsum_sub (S y)]; exact ((S z).sub (S y)).le_tsum n fun k _ => sub_nonneg.mpr (m k w)
  have E : |q n x-q n t| ≤ |B x-B t| := by
    rcases le_total t x with w|w
    · rw [abs_of_nonneg (sub_nonneg.mpr (m n w)),abs_of_nonneg (sub_nonneg.mpr (R w))]; exact Q w
    rw [abs_sub_comm,abs_sub_comm (B x),abs_of_nonneg (sub_nonneg.mpr (m n w)),abs_of_nonneg (sub_nonneg.mpr (R w))]; exact Q w
  simpa [H n x hx,H n t j,q,clip,min_eq_right hx.2,min_eq_right j.2,max_eq_right hx.1,max_eq_right j.1] using
    (show |GI f (u n) x-GI f (u n) t-(x-t)*f t| ≤ |B x-B t| from r.trans (by
      simpa [q,clip,max_eq_right hx.1,max_eq_right j.1,min_eq_right hx.2,min_eq_right j.2] using E))

theorem closeEnd (u v : ℕ → ℝ) (l : a < b) (p : ∀ n, u n < v n) (h : ∀ n, G f (u n) (v n))
    (H : ∀ n, ∀ x ∈ Icc (u n) (v n), GI f (u n) x = F x-F (u n))
    (J : ∀ t ∈ Icc a b, t ≠ c → ∃ n, t ∈ Icc (u n) (v n) ∧ Icc (u n) (v n) ∈ 𝓝[Icc a b] t)
    (C : ContinuousWithinAt F (Icc a b) c) : HasG f a b (F b-F a) := by
  apply byControl l; intro e he
  obtain ⟨B,m,k,T⟩ := patch (D := Icc a b) u v p h H (show 0 < e/4 by positivity)
  obtain ⟨A,r,w,V⟩ := smallJumps (a := a) (b := b) (countable_singleton c) (show 0 < e/4 by positivity)
  refine ⟨fun x => A x+B x,⟨(r.add m).monotoneOn _,fun t i => ?_⟩,by linarith [k a,k b]⟩
  have E (x) : |A x+B x-(A t+B t)| = |A x-A t|+|B x-B t| := by
    rcases le_total x t with z|z
    · rw [abs_of_nonpos (sub_nonpos.mpr (add_le_add (r z) (m z))),abs_of_nonpos (sub_nonpos.mpr (r z)),
        abs_of_nonpos (sub_nonpos.mpr (m z))]; ring
    rw [abs_of_nonneg (sub_nonneg.mpr (add_le_add (r z) (m z))),abs_of_nonneg (sub_nonneg.mpr (r z)),
      abs_of_nonneg (sub_nonneg.mpr (m z))]; ring
  by_cases z : t = c
  · subst t; obtain ⟨d,d0,D⟩ := V c rfl
    have U : Tendsto (fun x => |F x-F c-(x-c)*f c|) (𝓝[Icc a b] c) (𝓝 0) := by
      simpa using ((C.tendsto.sub_const (F c)).sub
        (((continuousWithinAt_id (s := Icc a b) (x := c)).sub_const c).mul_const (f c))).abs
    filter_upwards [U.eventually (gt_mem_nhds d0)] with x hx; rw [E]
    by_cases n : x = c
    · simp [n]
    exact (hx.le.trans (D x n)).trans (le_add_of_nonneg_right (abs_nonneg _))
  filter_upwards [T t i (J t i z)] with x hx; rw [E]; exact hx.trans (le_add_of_nonneg_left (abs_nonneg _))

theorem theorem_10_2_1 (l : a < b) : HasG f a b L ↔ (∀ x ∈ Ioo a b, G f a x) ∧
    Tendsto (GI f a) (𝓝[<] b) (𝓝 L) := by
  constructor
  · intro H; have h : G f a b := ⟨_,H⟩
    refine ⟨fun x i => h.subinterval le_rfl i.1.le i.2.le,?_⟩
    rw [← H.val l.le]; exact (theorem_10_1_11_a l h b (right_mem_Icc.mpr l.le)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds l)] with x i j using ⟨j.le,le_of_lt i⟩)))
  rintro ⟨h,T⟩; obtain ⟨v,_,p,V⟩ := exists_seq_strictMono_tendsto' l
  let F x := if x = b then L else GI f a x
  have C : ContinuousWithinAt F (Icc a b) b := by
    rw [ContinuousWithinAt,show F b = L by simp [F]]
    apply Metric.tendsto_nhds.mpr; intro e he
    obtain ⟨d,k,D⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp T e he)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds b k)] with x i j
    rcases i.2.eq_or_lt with rfl|r
    · simpa [F] using he
    simpa [F,r.ne] using D (show x ∈ Metric.ball b d ∩ Iio b from ⟨j,r⟩)
  have A := closeEnd (F := F) (fun _ => a) v l (fun n => (p n).1) (fun n => h _ (p n))
    (fun n x i => by simp [F,(i.2.trans_lt (p n).2).ne,l.ne]) (by
      intro t i z; obtain ⟨n,N⟩ := (V.eventually (lt_mem_nhds (lt_of_le_of_ne i.2 z))).exists
      exact ⟨n,⟨i.1,N.le⟩,by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds N)] with x j k using ⟨j.1,k.le⟩⟩) C
  simpa [F,l.ne] using A

theorem leftHake (l : a < b) : HasG f a b L ↔ (∀ x ∈ Ioo a b, G f x b) ∧
    Tendsto (fun x => GI f x b) (𝓝[>] a) (𝓝 L) := by
  constructor
  · intro H; have h : G f a b := ⟨_,H⟩
    refine ⟨fun x i => h.subinterval i.1.le i.2.le le_rfl,?_⟩
    have T := (theorem_10_1_11_a l h a (left_mem_Icc.mpr l.le)).tendsto
    have w : 𝓝[>] a ≤ 𝓝[Icc a b] a := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds l)] with x i j using ⟨le_of_lt i,j.le⟩))
    have R := (T.mono_left w).const_sub (GI f a b); rw [giSelf,sub_zero,H.val l.le] at R
    exact R.congr' (by
      filter_upwards [show Icc a b ∈ 𝓝[>] a from w self_mem_nhdsWithin] with x i
      linarith [h.cut i.1 i.2,H.val l.le])
  rintro ⟨h,T⟩; obtain ⟨u,_,p,V⟩ := exists_seq_strictAnti_tendsto' l
  let F x := if x = a then -L else -GI f x b
  have C : ContinuousWithinAt F (Icc a b) a := by
    rw [ContinuousWithinAt,show F a = -L by simp [F]]
    apply Metric.tendsto_nhds.mpr; intro e he
    obtain ⟨d,k,D⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp T.neg e he)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a k)] with x i j
    rcases i.1.eq_or_lt with rfl|r
    · simpa [F] using he
    simpa [F,r.ne'] using D (show x ∈ Metric.ball a d ∩ Ioi a from ⟨j,r⟩)
  have A := closeEnd u (fun _ => b) l (fun n => (p n).2) (fun n => h _ (p n)) (F := F)
    (fun n x i => by simp [F,((p n).1.trans_le i.1).ne',(p n).1.ne']; linarith [(h _ (p n)).cut i.1 i.2]) (by
      intro t i z; obtain ⟨n,N⟩ := (V.eventually (gt_mem_nhds (lt_of_le_of_ne i.1 (Ne.symm z)))).exists
      exact ⟨n,⟨N.le,i.2⟩,by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds N)] with x j k using ⟨k.le,j.2⟩⟩) C
  simpa [F,l.ne'] using A

def improper (f : ℝ → ℝ) (a c b L : ℝ) := ∃ A B, L = A+B ∧
  (∀ x ∈ Ioo a c, R f a x) ∧ Tendsto (J f a) (𝓝[<] c) (𝓝 A) ∧
  (∀ x ∈ Ioo c b, R f x b) ∧ Tendsto (fun x => J f x b) (𝓝[>] c) (𝓝 B)

theorem p300_l16 (l : a < c) (r : c < b) (h : improper f a c b L) : HasG f a b L := by
  obtain ⟨A,B,rfl,H,T,K,U⟩ := h
  apply HasG.join l.le r.le
  · apply (theorem_10_2_1 l).mpr; refine ⟨fun x i => ⟨_,ofR i.1 (H x i)⟩,T.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds l)] with x i j
    exact ((ofR j (H x ⟨j,i⟩)).val j.le).symm
  apply (leftHake r).mpr; refine ⟨fun x i => ⟨_,ofR i.2 (K x i)⟩,U.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds r)] with x i j
  exact ((ofR j (K x ⟨i,j⟩)).val j.le).symm

theorem p300_l06 : Tendsto (fun x => J (fun t => 1/√t) x 1) (𝓝[>] 0) (𝓝 2) := by
  have H : HasG (fun t => 1/√t) 0 1 2 := by simpa using example_10_1_10_a one_pos
  apply ((leftHake zero_lt_one).mp H).2.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with x i j
  exact (ofR j (theorem_7_2_6 j (continuousOn_const.div continuous_sqrt.continuousOn
    fun y hy => (sqrt_pos.mpr (lt_of_lt_of_le i hy.1)).ne'))).val j.le

theorem p300_l13 : Tendsto (fun c => J (fun x => sin (1/x)) c 1) (𝓝[>] 0)
    (𝓝 (J (fun x => sin (1/x)) 0 1)) := (exercise_7_2_11 zero_lt_one
      (theorem_7_1_5 zero_lt_one exercise_7_2_12.1) fun _ i =>
        corollary_7_2_9 exercise_7_2_12.1 i.1.le i.2 le_rfl).2

theorem exercise_10_2_1 (l : a < b) : HasG f a b L ↔ ∀ c : ℕ → ℝ, StrictMono c →
    (∀ n, c n ∈ Ioo a b) → Tendsto c atTop (𝓝 b) →
    (∀ n, G f a (c n)) ∧ Tendsto (fun n => GI f a (c n)) atTop (𝓝 L) := by
  rw [theorem_10_2_1 l]; constructor
  · exact fun ⟨h,T⟩ c _ i C => ⟨fun n => h _ (i n),T.comp (tendsto_nhdsWithin_iff.mpr
      ⟨C,Eventually.of_forall fun n => (i n).2⟩)⟩
  intro H; constructor
  · intro x i; obtain ⟨u,m,p,T⟩ := exists_seq_strictMono_tendsto' l
    obtain ⟨n,k⟩ := (T.eventually (lt_mem_nhds i.2)).exists
    exact ((H u m p T).1 n).subinterval le_rfl i.1.le k.le
  by_contra z
  rw [Metric.tendsto_nhds] at z; push Not at z; obtain ⟨e,p,k⟩ := z
  let S := {x ∈ Ioo a b | e ≤ dist (GI f a x) L}
  have Z : b ∈ closure S := by
    rw [mem_closure_iff_frequently]; apply Frequently.mono (Frequently.filter_mono
      ((k.and_eventually self_mem_nhdsWithin).and_eventually (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds l))) nhdsWithin_le_nhds)
    exact fun _ h => ⟨⟨h.2,h.1.2⟩,h.1.1⟩
  have B : IsLUB S b := isLUB_of_mem_closure (fun _ i => i.1.2.le) Z
  obtain ⟨u,m,_,T,q⟩ := B.exists_seq_strictMono_tendsto_of_notMem (fun i => lt_irrefl _ i.1.2)
    (by by_contra! h; rw [h,closure_empty] at Z; exact Z)
  obtain ⟨n,w⟩ := (Metric.tendsto_nhds.mp (H u m (fun n => (q n).1) T).2 e p).exists
  exact (q n).2.not_gt w

abbrev RootImproperLimit := @p300_l06
abbrev SineImproperLimit := @p300_l13
abbrev SplitImproperIntegral := @improper
abbrev SplitImproperConsistency := @p300_l16
abbrev LeftEndpointHake := @leftHake
abbrev RightEndpointHake := @theorem_10_2_1
abbrev SequentialHake := @exercise_10_2_1

end
end Bartle.RealAnalysis.Chapter10

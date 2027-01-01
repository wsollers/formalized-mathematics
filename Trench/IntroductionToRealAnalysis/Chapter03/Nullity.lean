import Trench.IntroductionToRealAnalysis.Chapter03.Algebra
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Analysis.Oscillation
import Mathlib.Topology.UnitInterval

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
variable {a b x y ρ δ v : ℝ} {f g : ℝ → ℝ} {s t : Set ℝ}

abbrev OscillationOn (f : ℝ → ℝ) (I : Set ℝ) : ℝ≥0∞ := Metric.ediam (f '' I)
abbrev OscillationWithin (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨅ δ : ℝ, ⨅ _ : 0 < δ, OscillationOn f (I ∩ Ioo (x-δ) (x+δ))
/-- The points of `[a,b]` with relative oscillation at least `ρ`. -/
abbrev RiemannExceptionalSet (f : ℝ → ℝ) (a b ρ : ℝ) : Set ℝ :=
  Icc a b ∩ {x | ENNReal.ofReal ρ ≤ OscillationWithin f (Icc a b) x}
abbrev HasSmallFiniteCovers (E : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (a b : Fin N → ℝ), (∀ i, a i < b i) ∧
    E ⊆ (⋃ i, Ioo (a i) (b i)) ∧ (∑ i, (b i-a i)) < ε

theorem oscillation_eq (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    OscillationWithin f I x = oscillationWithin f I x := by
  simpa only [oscillationWithin,inter_comm] using
    (((nhdsWithin_hasBasis (nhds_basis_Ioo_pos x) I).map f).biInf_mem
      (f := Metric.ediam) fun _ _ h => Metric.ediam_mono h).symm

theorem superlevel_closed {I : Set ℝ} (h : IsClosed I) (r : ℝ≥0∞) :
    IsClosed (I ∩ {x | r ≤ OscillationWithin f I x}) := by
  refine isClosed_of_closure_subset fun x hx =>
    ⟨h.closure_subset (closure_mono inter_subset_left hx),show r ≤ OscillationWithin f I x from le_iInf₂ fun δ hδ => ?_⟩
  obtain ⟨y,hy,_,k⟩ := mem_closure_iff.mp hx _ isOpen_Ioo
    (show x ∈ Ioo (x-δ) (x+δ) from ⟨by linarith,by linarith⟩)
  have p := lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
  refine (k.trans (iInf₂_le _ p)).trans (Metric.ediam_mono (image_mono ?_))
  exact inter_subset_inter_right _ (Ioo_subset_Ioo
    (by linarith [min_le_left (y-(x-δ)) (x+δ-y)]) (by linarith [min_le_right (y-(x-δ)) (x+δ-y)]))

-- Lengths are charged only to cells whose interior meets `E`.
theorem exceptional_cost (p : Part a b) (h : Bd f a b) {E : Set ℝ} (r : 0 < ρ)
    (k : ∀ x ∈ E, ∀ u v, x ∈ Ioo u v → ENNReal.ofReal ρ ≤ OscillationOn f (Icc u v)) :
    volume (E ∩ Icc a b) ≤ ENNReal.ofReal ((p.U f-p.L f)/ρ) := by
  induction p with
  | point x => exact (measure_mono inter_subset_right).trans (by simp)
  | @cell x y e =>
    change _ ≤ ENNReal.ofReal ((hi f x y*(y-x)-lo f x y*(y-x))/ρ)
    rw [← sub_mul]
    by_cases m : (E ∩ Ioo x y).Nonempty
    · obtain ⟨z,hz,w⟩ := m
      obtain ⟨_,_,B⟩ := absoluteBound h
      have q := k z hz x y w
      have bdd : Bornology.IsBounded (f '' Icc x y) :=
        isBounded_iff_forall_norm_le.mpr ⟨_,by rintro _ ⟨t,ht,rfl⟩; exact B t ht⟩
      rw [OscillationOn,Real.ediam_eq bdd] at q
      have q' : ρ ≤ hi f x y-lo f x y :=
        (ENNReal.ofReal_le_ofReal_iff' .. |>.mp q).resolve_right r.not_ge
      refine (measure_mono inter_subset_right).trans ?_
      rw [Real.volume_Icc]
      refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ r).mpr ?_)
      nlinarith [sub_pos.mpr e]
    have : E ∩ Icc x y ⊆ {x,y} := fun z hz => by
      by_contra n
      simp only [mem_insert_iff,mem_singleton_iff,not_or] at n
      exact m ⟨z,hz.1,lt_of_le_of_ne hz.2.1 (Ne.symm n.1),lt_of_le_of_ne hz.2.2 n.2⟩
    rw [measure_mono_null this ((finite_singleton y).insert x |>.measure_zero _)]; exact bot_le
  | @join x y z p q i j =>
    have l := i (h.sub le_rfl q.le)
    have u := j (h.sub p.le le_rfl)
    rw [show (p.join q).U f-(p.join q).L f = (p.U f-p.L f)+(q.U f-q.L f) by
      change p.U f+q.U f-(p.L f+q.L f) = _; ring,add_div,
      ENNReal.ofReal_add (div_nonneg (sub_nonneg.mpr ((p184_l81 p p (h.sub le_rfl q.le)))) r.le)
        (div_nonneg (sub_nonneg.mpr ((p184_l81 q q (h.sub p.le le_rfl)))) r.le)]
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add l u))
    rw [← inter_union_distrib_left,Icc_union_Icc_eq_Icc p.le q.le]

theorem smallGap (e : a < b) (h : Bd f a b)
    (z : volume {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Part a b, p.U f-p.L f < ε := by
  have be := sub_pos.mpr e
  let W := hi f a b-lo f a b
  have B := h.localBounds
  have hW : 0 ≤ W := by
    have := B a ⟨le_rfl,e.le⟩; unfold W; linarith
  let η := ε/(2*(b-a))
  have hη : 0 < η := by unfold η; positivity
  have hc : 0 < ε/(2*(W+1)) := by positivity
  obtain ⟨V,sub,oV,vV⟩ := Set.exists_isOpen_lt_of_lt _ _ (z.trans_lt (ENNReal.ofReal_pos.mpr hc))
  let m (x y : ℝ) := volume.real (V ∩ Ioc x y)
  let ι := {O : Set ℝ // IsOpen O ∧ (O ⊆ V ∨ ∀ s ∈ O ∩ Icc a b, ∀ t ∈ O ∩ Icc a b, f s-f t ≤ η)}
  obtain ⟨t,t0,mono,⟨N,tN⟩,hcell⟩ := exists_monotone_Icc_subset_open_cover_Icc e.le
    (c := fun O : ι => Subtype.val ⁻¹' O.1) (fun O => O.2.1.preimage continuous_subtype_val) (by
      intro x _
      by_cases c : ContinuousWithinAt f (Icc a b) x
      · obtain ⟨O,oO,xO,k⟩ := mem_nhdsWithin.mp (c (Metric.ball_mem_nhds _ (half_pos hη)))
        refine mem_iUnion.mpr ⟨⟨O,oO,.inr fun s hs t ht => ?_⟩,xO⟩
        have p := abs_lt.mp (Metric.mem_ball.mp (k hs))
        have q := abs_lt.mp (Metric.mem_ball.mp (k ht))
        linarith
      exact mem_iUnion.mpr ⟨⟨V,oV,.inl subset_rfl⟩,sub ⟨x.2,c⟩⟩)
  have H (n : ℕ) : ∃ p : Part a (t n), p.U f-p.L f ≤ η*(t n-a)+W*m a (t n) := by
    induction n with
    | zero =>
      rw [t0]
      exact ⟨.point a,by simp [Part.U,Part.L,Part.sum,m]⟩
    | succ n ih =>
      obtain ⟨p,hp⟩ := ih
      have le : (t n : ℝ) ≤ t (n+1) := mono n.le_succ
      rcases le.eq_or_lt with q|q
      · rw [← q]; exact ⟨p,hp⟩
      refine ⟨p.join (.cell q),?_⟩
      have add : m a (t (n+1)) = m a (t n)+m (t n) (t (n+1)) := by
        unfold m
        rw [← Ioc_union_Ioc_eq_Ioc (t n).2.1 le,inter_union_distrib_left]
        exact measureReal_union (((Ioc_disjoint_Ioc_of_le le_rfl)).mono inter_subset_right inter_subset_right)
          (oV.measurableSet.inter measurableSet_Ioc)
          (measure_ne_top_of_subset inter_subset_right measure_Ioc_lt_top.ne)
          (measure_ne_top_of_subset inter_subset_right measure_Ioc_lt_top.ne)
      have mn : 0 ≤ m (t n) (t (n+1)) := measureReal_nonneg
      have inc := sub_pos.mpr q
      have cell : (hi f (t n) (t (n+1))-lo f (t n) (t (n+1)))*((t (n+1):ℝ)-t n) ≤
          η*((t (n+1):ℝ)-t n)+W*m (t n) (t (n+1)) := by
        have sb : Icc (t n:ℝ) (t (n+1)) ⊆ Icc a b := Icc_subset_Icc (t n).2.1 (t (n+1)).2.2
        obtain ⟨⟨O,oO,k⟩,c⟩ := hcell n
        have c' : Icc (t n:ℝ) (t (n+1)) ⊆ O := fun x hx => c (a := ⟨x,sb hx⟩) hx
        rcases k with k|k
        · have : m (t n) (t (n+1)) = (t (n+1):ℝ)-t n := by
            unfold m
            rw [inter_eq_right.mpr (Ioc_subset_Icc_self.trans (c'.trans k)),Real.volume_real_Ioc_of_le le]
          rw [this]
          have w := Lebl.BasicAnalysis1.Chapter05.oscillation le (h.sub (t n).2.1 (t (n+1)).2.2) (d := W) fun x hx y hy => by
            have := B x (sb hx); have := B y (sb hy); unfold W; linarith
          nlinarith
        have w := Lebl.BasicAnalysis1.Chapter05.oscillation le (h.sub (t n).2.1 (t (n+1)).2.2) (d := η) fun x hx y hy =>
          k x ⟨c' hx,sb hx⟩ y ⟨c' hy,sb hy⟩
        nlinarith [mul_nonneg hW mn]
      change p.U f+hi f (t n) (t (n+1))*((t (n+1):ℝ)-t n)-(p.L f+lo f (t n) (t (n+1))*((t (n+1):ℝ)-t n)) ≤ _
      rw [add]; linarith
  have := H N; rw [tN N le_rfl] at this
  obtain ⟨p,hp⟩ := this
  refine ⟨p,hp.trans_lt ?_⟩
  have mV : m a b ≤ ε/(2*(W+1)) := ENNReal.toReal_le_of_le_ofReal hc.le
    ((measure_mono inter_subset_left).trans vV.le)
  have : η*(b-a) = ε/2 := by unfold η; field_simp
  have : W*m a b < ε/2 := by
    refine (mul_le_mul_of_nonneg_left mV hW).trans_lt ?_
    rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  linarith

def definition_3_5_1 (f : ℝ → ℝ) (a b : ℝ) :=
  (OscillationOn f (Icc a b),OscillationWithin f (Icc a b))
abbrev SegmentAndPointOscillation := definition_3_5_1 -- 181:51-182:10

theorem exercise_3_5_1 (e : a ≤ b) (h : Bd f a b) :
    IsLUB {r | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, r = |f x-f y|} (hi f a b-lo f a b) ∧
    OscillationOn f (Icc a b) = ENNReal.ofReal (hi f a b-lo f a b) := by
  obtain ⟨M,_,H⟩ := absoluteBound h
  refine ⟨⟨?_,fun t ht => Lebl.BasicAnalysis1.Chapter05.oscillation e h (fun x hx y hy => (le_abs_self _).trans
    (ht ⟨x,hx,y,hy,rfl⟩))⟩,Real.ediam_eq
    (isBounded_iff_forall_norm_le.mpr ⟨M,by rintro _ ⟨t,ht,rfl⟩; exact H t ht⟩)⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨p,q⟩ := h.localBounds x hx; obtain ⟨r,s⟩ := h.localBounds y hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩
abbrev DiameterIsExtremeDifference := @exercise_3_5_1 -- 187:15-23

theorem p182_l11 (f : ℝ → ℝ) (a b x : ℝ) :
    Tendsto (fun d => OscillationOn f (Icc a b ∩ Icc (x-d) (x+d))) (𝓝[>] 0)
      (𝓝 (OscillationWithin f (Icc a b) x)) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact hr.trans_le ((iInf₂_le d hd).trans (Metric.ediam_mono
      (image_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))))
  obtain ⟨δ,hδ⟩ := iInf_lt_iff.mp hr
  obtain ⟨p,k⟩ := iInf_lt_iff.mp hδ
  filter_upwards [Ioo_mem_nhdsGT p] with d hd
  exact (Metric.ediam_mono (image_mono (inter_subset_inter_right _
    (Icc_subset_Ioo (by linarith [hd.2]) (by linarith [hd.2]))))).trans_lt k
abbrev CenteredClosedWindowsIncludingEndpoints := p182_l11 -- 182:3-14

theorem theorem_3_5_2 {I : Set ℝ} (h : x ∈ I) :
    ContinuousWithinAt f I x ↔ OscillationWithin f I x = 0 := by
  rw [oscillation_eq]; exact (OscillationWithin.eq_zero_iff_continuousWithinAt f h).symm
abbrev ZeroOscillationExactlyRelativeContinuity := @theorem_3_5_2 -- 182:15-42

theorem lemma_3_5_3 (h : ∀ x ∈ Icc a b, OscillationWithin f (Icc a b) x < ENNReal.ofReal ρ) :
    ∃ δ > 0, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → v-u < δ →
      OscillationOn f (Icc u v) ≤ ENNReal.ofReal ρ := by
  simp only [oscillation_eq] at h
  obtain ⟨δ,p,Q⟩ := isCompact_Icc.uniform_oscillationWithin h
  refine ⟨δ,p,fun u hu v hv _ t => (Metric.ediam_mono (image_mono fun y hy => ?_)).trans (Q u hu)⟩
  refine ⟨?_,hu.1.trans hy.1,hy.2.trans hv.2⟩
  rw [Metric.eball_ofReal,Real.ball_eq_Ioo]
  exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
abbrev UniformSmallIntervalOscillation := @lemma_3_5_3 -- 182:43-183:30

theorem p184_l26_counterexample :
    ∃ g : ℝ → ℝ, Bd g (-1) 1 ∧ (0:ℝ) ∈ Icc (-1:ℝ) 0 ∩ RiemannExceptionalSet g (-1) 1 1 ∧
      OscillationOn g (Icc (-1) 0) = 0 := by
  let g := fun x : ℝ => if 0 < x then (1:ℝ) else 0
  refine ⟨g,⟨0,1,fun x _ => by unfold g; split <;> norm_num⟩,⟨by norm_num,by norm_num,?_⟩,?_⟩
  · change ENNReal.ofReal 1 ≤ OscillationWithin g (Icc (-1) 1) 0
    refine le_iInf₂ fun r hr => ?_
    obtain ⟨y,hy,t⟩ := exists_between (lt_min hr zero_lt_one)
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp t
    have H : (0:ℝ) ∈ Icc (-1:ℝ) 1 ∩ Ioo (0-r) (0+r) :=
      ⟨by norm_num,⟨by linarith,by linarith⟩⟩
    have K : y ∈ Icc (-1:ℝ) 1 ∩ Ioo (0-r) (0+r) :=
      ⟨⟨by linarith,h₂.le⟩,by linarith,by linarith⟩
    simpa [g,hy,edist_dist,Real.dist_eq] using
      Metric.edist_le_ediam_of_mem (mem_image_of_mem g K) (mem_image_of_mem g H)
  apply le_antisymm _ bot_le
  exact Metric.ediam_image_le_iff.mpr fun x hx y hy =>
    by simp [g,not_lt.mpr hx.2,not_lt.mpr hy.2]
abbrev KnotJumpCanLeaveOneCellConstant := p184_l26_counterexample -- 184:26-28

theorem p184_l26_corrected {u v : ℝ} (h : x ∈ RiemannExceptionalSet f a b ρ)
    (k : x ∈ Ioo u v) : ENNReal.ofReal ρ ≤ OscillationOn f (Icc u v) := by
  have p := lt_min (sub_pos.mpr k.1) (sub_pos.mpr k.2)
  apply h.2.trans ((iInf₂_le _ p).trans ?_)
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
    push Not at d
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

theorem prefix_iff : NullByPrefixes s ↔ volume s = 0 := by
  constructor
  · intro k
    refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε h _ => ?_)
    obtain ⟨l,r,i,j,w⟩ := k ε h
    refine (measure_mono j).trans ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_of_sum_range_le fun n => ?_))
    simp only [Real.volume_Ioo,zero_add]
    rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => sub_nonneg.mpr (i m).le,← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (w n).le
  intro k ε h
  have h' := ENNReal.ofReal_pos.mpr (half_pos h)
  obtain ⟨d,d0,dS⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.ofReal_pos.mpr (div_pos h four_pos)).ne' ℕ
  rw [← k] at h'
  rw [Real.volume_val,StieltjesFunction.measure] at h'
  change StieltjesFunction.id.outer s < ENNReal.ofReal (ε/2) at h'
  rw [StieltjesFunction.outer,OuterMeasure.ofFunction_apply] at h'
  obtain ⟨S,hS⟩ := iInf_lt_iff.mp h'
  obtain ⟨cov,cost⟩ := iInf_lt_iff.mp hS
  have H (n : ℕ) : ∃ l r : ℝ, l < r ∧ S n ⊆ Ioo l r ∧
      ENNReal.ofReal (r-l) ≤ StieltjesFunction.id.length (S n)+(d n+d n) := by
    have t : StieltjesFunction.id.length (S n) < StieltjesFunction.id.length (S n)+d n :=
      ENNReal.lt_add_right (ENNReal.ne_top_of_tsum_ne_top cost.ne_top n) (by simpa using (d0 n).ne')
    conv_lhs at t => rw [StieltjesFunction.length_eq]
    obtain ⟨u,t⟩ := iInf_lt_iff.mp t
    obtain ⟨v,t⟩ := iInf_lt_iff.mp t
    obtain ⟨m,t⟩ := iInf_lt_iff.mp t
    have p : (0:ℝ) < d n := d0 n
    refine ⟨u,max u v+d n,by linarith [le_max_left u v],fun x hx => ?_,?_⟩
    · have := m ⟨hx,fun h => (not_isBot x) h⟩
      exact ⟨this.1,by linarith [this.2,le_max_right u v]⟩
    rw [show max u v+d n-u = max 0 (v-u)+d n by
      rcases le_total u v with q|q
      · simp [q]; ring
      simp [q],
      ENNReal.ofReal_add (le_max_left _ _) p.le,ENNReal.ofReal_coe_nnreal,← add_assoc]
    gcongr
    simpa [ENNReal.ofReal_max] using t.le
  choose l r lr sub len using H
  refine ⟨l,r,lr,cov.trans (iUnion_mono sub),fun n => ?_⟩
  rw [← ENNReal.ofReal_lt_ofReal_iff h,ENNReal.ofReal_sum_of_nonneg fun m _ => sub_nonneg.mpr (lr m).le]
  refine (ENNReal.sum_le_tsum _).trans_lt ((ENNReal.tsum_le_tsum len).trans_lt ?_)
  rw [ENNReal.tsum_add,ENNReal.tsum_add,show ε = ε/2+(ε/4+ε/4) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.add_lt_add cost (ENNReal.add_lt_add dS dS)

theorem finite_covers_null (h : HasSmallFiniteCovers s) : volume s = 0 := by
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε t _ => ?_)
  obtain ⟨N,l,r,i,j,w⟩ := h ε t
  refine (measure_mono j).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  simp only [Real.volume_Ioo,zero_add]
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => sub_nonneg.mpr (i m).le,← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal w.le

theorem finite_covers_of_compact (c : IsCompact s) (h : NullByPrefixes s) :
    HasSmallFiniteCovers s := by
  intro ε t
  obtain ⟨l,r,i,j,w⟩ := h ε t
  obtain ⟨T,k⟩ := c.elim_finite_subcover _ (fun _ => isOpen_Ioo) j
  obtain ⟨N,hN⟩ := T.exists_nat_subset_range
  refine ⟨N,fun n => l n,fun n => r n,fun n => i n,fun x hx => ?_,?_⟩
  · obtain ⟨n,hn,m⟩ := mem_iUnion₂.mp (k hx)
    exact mem_iUnion.mpr ⟨⟨n,Finset.mem_range.mp (hN hn)⟩,m⟩
  rw [Fin.sum_univ_eq_sum_range (fun n => r n-l n)]; exact w N
theorem p186_l03 (k : s ⊆ t) (h : NullByPrefixes t) : NullByPrefixes s := by
  intro ε p; obtain ⟨l,r,i,j,w⟩ := h ε p
  exact ⟨l,r,i,k.trans j,w⟩
abbrev NullityPassesToSubsets := @p186_l03 -- 186:3-4
theorem example_3_5_1 : NullByPrefixes ∅ := prefix_iff.mpr measure_empty
abbrev EmptyNullSet := example_3_5_1 -- 186:5-6
theorem example_3_5_2 (h : s.Finite) : NullByPrefixes s := prefix_iff.mpr (h.measure_zero _)
abbrev FiniteNullSet := @example_3_5_2 -- 186:7-9
def p186_l10 (S : Set ℝ) := ∃ u : ℕ → ℝ, Function.Injective u ∧ range u = S
abbrev Denumerable := p186_l10 -- 186:10-14
theorem example_3_5_3 (h : Denumerable s) : NullByPrefixes s := by
  obtain ⟨u,_,rfl⟩ := h
  exact prefix_iff.mpr ((countable_range _).measure_zero _)
abbrev EnumeratedNullSet := @example_3_5_3 -- 186:10-23
theorem uncountable_cantor : ¬ cantorSet.Countable := fun h =>
  Cardinal.aleph0_lt_continuum.not_ge (by
    have := h.to_subtype
    have := cantorSetEquivNatToBool.symm.injective.countable
    have k := Cardinal.mk_le_aleph0_iff.mpr this
    simpa only [Cardinal.mk_pi,Cardinal.mk_bool,Cardinal.prod_const,Cardinal.mk_nat,
      Cardinal.lift_id,Cardinal.two_power_aleph0,Cardinal.lift_uzero] using k)

theorem null_cantor : volume cantorSet = 0 := by
  have l : (· / 3) '' cantorSet = (3 * · : ℝ → ℝ) ⁻¹' cantorSet := by
    ext x; exact ⟨by rintro ⟨y,hy,rfl⟩; simpa [mul_div_cancel₀] using hy,
      fun h => ⟨3*x,h,by ring⟩⟩
  have r : (fun x => (2+x)/3) '' cantorSet = (3 * · : ℝ → ℝ) ⁻¹' ((· - 2) ⁻¹' cantorSet) := by
    ext x; exact ⟨by rintro ⟨y,hy,rfl⟩; simpa [mul_div_cancel₀] using hy,
      fun h => ⟨3*x-2,h,by ring⟩⟩
  have fin : volume cantorSet ≠ ∞ := isCompact_cantorSet.measure_ne_top
  have k : volume.real cantorSet ≤ 3⁻¹*volume.real cantorSet+3⁻¹*volume.real cantorSet := by
    conv_lhs => rw [cantorSet_eq_union_halves]
    refine (measureReal_union_le _ _).trans_eq ?_
    rw [l,r,measureReal_def,measureReal_def,Real.volume_preimage_mul_left (by norm_num),
      Real.volume_preimage_mul_left (by norm_num),show volume ((· - (2:ℝ)) ⁻¹' cantorSet) = volume cantorSet by
        simpa only [sub_eq_add_neg] using measure_preimage_add_right volume (-2) cantorSet,ENNReal.toReal_mul]
    norm_num [measureReal_def]
  have n : 0 ≤ volume.real cantorSet := measureReal_nonneg
  exact (measureReal_eq_zero_iff fin).mp (by linarith)

theorem p186_l24 : ∃ S : Set ℝ, ¬ S.Countable ∧ NullByPrefixes S :=
  ⟨_,uncountable_cantor,prefix_iff.mpr null_cantor⟩
abbrev UncountableNullCantorWitness := p186_l24 -- 186:24-25
theorem p186_l18 (n : ℕ) :
    ∑ i ∈ Finset.range n, (1/2:ℝ)^(i+1) = 1-(1/2:ℝ)^n ∧ 1-(1/2:ℝ)^n < 1 := by
  refine ⟨?_,sub_lt_self _ (by positivity)⟩
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
abbrev GeometricCoverBudget := p186_l18 -- 186:18-23

theorem exercise_3_5_3 (u : NullByPrefixes s) (v : NullByPrefixes t) : NullByPrefixes (s ∪ t) := by
  rw [prefix_iff] at *
  exact measure_union_null u v
abbrev UnionOfTwoNullSets := @exercise_3_5_3 -- 187:27-29

def disc (f : ℝ → ℝ) (a b : ℝ) := {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}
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
    (t.trans ((theorem_3_5_2 hx).mp w).le)⟩
abbrev ReciprocalLevelsExhaustDiscontinuities := p186_l34 -- 186:30-46

theorem theorem_3_5_6 (e : a < b) (h : Bd f a b) :
    RI f a b ↔ NullByPrefixes (disc f a b) := by
  rw [prefix_iff]
  refine ⟨fun i => ?_,fun z => (proposition_5_1_13 h).mpr fun _ => smallGap e h z⟩
  rw [p186_l34]
  refine measure_iUnion_null fun n => ?_
  have r : (0:ℝ) < 1/(n+1:ℝ) := by positivity
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε t _ => ?_)
  obtain ⟨p,hp⟩ := (proposition_5_1_13 h).mp i (ε*(1/(n+1:ℝ))) (mul_pos t r)
  refine (measure_mono (subset_inter subset_rfl inter_subset_left)).trans
    ((exceptional_cost p h r fun _ hx _ _ => p184_l26_corrected hx).trans ?_)
  rw [zero_add,← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ r).mpr hp.le)
abbrev LebesgueCriterionForDarbouxAndMesh := @theorem_3_5_6 -- 186:27-187:13

theorem lemma_3_5_4 (e : a < b) (h : Bd f a b) :
    (∀ ρ, IsClosed (RiemannExceptionalSet f a b ρ)) ∧
    (RI f a b ↔ ∀ ρ : ℝ, 0 < ρ → HasSmallFiniteCovers (RiemannExceptionalSet f a b ρ)) := by
  have cl (ρ : ℝ) : IsClosed (RiemannExceptionalSet f a b ρ) := superlevel_closed isClosed_Icc _
  refine ⟨cl,?_⟩
  rw [theorem_3_5_6 e h,p186_l34]
  refine ⟨fun k ρ t => finite_covers_of_compact (isCompact_Icc.of_isClosed_subset (cl ρ)
      inter_subset_left) (p186_l03 ?_ k),fun k => prefix_iff.mpr
    (measure_iUnion_null fun _ => finite_covers_null (k _ (by positivity)))⟩
  obtain ⟨n,l⟩ := exists_nat_one_div_lt t
  exact subset_iUnion_of_subset n fun x hx => ⟨hx.1,(ENNReal.ofReal_le_ofReal l.le).trans hx.2⟩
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
  simp [Z]; norm_num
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
        have z := prefix_iff.mp (p186_l03 u k)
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

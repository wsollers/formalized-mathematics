import Lebl.BasicAnalysis1.Chapter03.PeriodicLimits
import Lebl.BasicAnalysis1.Chapter01.Intervals
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Order.Monotone.Extension

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter03
open Filter Set
open scoped Topology
variable {S I J : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}

abbrev eitherOrder (f : ℝ → ℝ) (S : Set ℝ) := MonotoneOn f S ∨ AntitoneOn f S
abbrev eitherStrict (f : ℝ → ℝ) (S : Set ℝ) := StrictMonoOn f S ∨ StrictAntiOn f S
theorem definition_3_6_1 (f : ℝ → ℝ) (S : Set ℝ) :
    (eitherOrder f S ↔ (∀ x ∈ S, ∀ y ∈ S, x < y → f x ≤ f y) ∨
      (∀ x ∈ S, ∀ y ∈ S, x < y → f y ≤ f x)) ∧
    (eitherStrict f S ↔ (∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y) ∨
      (∀ x ∈ S, ∀ y ∈ S, x < y → f y < f x)) := by
  refine ⟨or_congr ⟨fun h _ m _ n e => h m n e.le,?_⟩
    ⟨fun h _ m _ n e => h m n e.le,?_⟩,Iff.rfl⟩ <;>
    intro h x m y n e <;> rcases e.eq_or_lt with rfl | w
  · exact le_rfl
  · exact h _ m _ n w
  · exact le_rfl
  · exact h _ m _ n w
abbrev OrderDirections := definition_3_6_1
theorem p149_l15 : (MonotoneOn f S ↔ AntitoneOn (-f) S) ∧
    (AntitoneOn f S ↔ MonotoneOn (-f) S) :=
  ⟨⟨fun h _ a _ b e => neg_le_neg (h a b e),fun h _ a _ b e => neg_le_neg_iff.mp (h a b e)⟩,
   ⟨fun h _ a _ b e => neg_le_neg (h a b e),fun h _ a _ b e => neg_le_neg_iff.mp (h a b e)⟩⟩
abbrev NegationSwapsOrder := @p149_l15

def supAlong (f : ℝ → ℝ) (S : Set ℝ) (l : Filter ℝ) :=
  (BddAbove (f '' S) → Tendsto f l (𝓝 (sSup (f '' S)))) ∧
  (¬BddAbove (f '' S) → Tendsto f l atTop)
def infAlong (f : ℝ → ℝ) (S : Set ℝ) (l : Filter ℝ) :=
  (BddBelow (f '' S) → Tendsto f l (𝓝 (sInf (f '' S)))) ∧
  (¬BddBelow (f '' S) → Tendsto f l atBot)

theorem upperApproach {l : Filter ℝ} [l.NeBot] (m : ∀ᶠ x in l, x ∈ S)
    (u : ∀ y ∈ S, ∀ᶠ x in l, f y ≤ f x) : supAlong f S l := by
  constructor
  · intro b
    refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha =>
      m.mono fun x hx => (le_csSup b (mem_image_of_mem f hx)).trans_lt ha⟩
    obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := exists_lt_of_lt_csSup ((show S.Nonempty from m.exists).image f) ha
    exact (u y hy).mono fun _ e => h.trans_le e
  · intro b
    apply strictTop.mpr
    intro a
    obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := not_bddAbove_iff.mp b a
    exact (u y hy).mono fun _ e => h.trans_le e

theorem lowerApproach {l : Filter ℝ} [l.NeBot] (m : ∀ᶠ x in l, x ∈ S)
    (u : ∀ y ∈ S, ∀ᶠ x in l, f x ≤ f y) : infAlong f S l := by
  constructor
  · intro b
    refine tendsto_order.mpr ⟨fun a ha =>
      m.mono fun x hx => ha.trans_le (csInf_le b (mem_image_of_mem f hx)),fun a ha => ?_⟩
    obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := exists_lt_of_csInf_lt ((show S.Nonempty from m.exists).image f) ha
    exact (u y hy).mono fun _ e => e.trans_lt h
  · intro b
    apply strictBot.mpr
    intro a
    obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := not_bddBelow_iff.mp b a
    exact (u y hy).mono fun _ e => e.trans_lt h

theorem inPunct (S : Set ℝ) (c : ℝ) : ∀ᶠ x in punct S c, x ∈ S :=
  eventually_mem_nhdsWithin.mono fun _ h => h.1

theorem proposition_3_6_2 (u : MonotoneOn f S) (v : AntitoneOn g S) (c : ℝ) :
    (Cluster (S ∩ Iio c) c → supAlong f (S ∩ Iio c) (punct (S ∩ Iio c) c) ∧
      infAlong g (S ∩ Iio c) (punct (S ∩ Iio c) c)) ∧
    (Cluster (S ∩ Ioi c) c → infAlong f (S ∩ Ioi c) (punct (S ∩ Ioi c) c) ∧
      supAlong g (S ∩ Ioi c) (punct (S ∩ Ioi c) c)) ∧
    (active S .plus → supAlong f S (TailTop S) ∧ infAlong g S (TailTop S)) ∧
    (active S .minus → infAlong f S (TailBot S) ∧ supAlong g S (TailBot S)) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · haveI := accPt_principal_iff_nhdsWithin.mp h
    have m := inPunct (S ∩ Iio c) c
    have t (y : ℝ) (hy : y < c) : ∀ᶠ x in punct (S ∩ Iio c) c, y < x :=
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hy)
    exact ⟨upperApproach m fun y hy => (m.and (t y hy.2)).mono fun _ w =>
      u hy.1 w.1.1 w.2.le,lowerApproach m fun y hy => (m.and (t y hy.2)).mono fun _ w =>
      v hy.1 w.1.1 w.2.le⟩
  · haveI := accPt_principal_iff_nhdsWithin.mp h
    have m := inPunct (S ∩ Ioi c) c
    have t (y : ℝ) (hy : c < y) : ∀ᶠ x in punct (S ∩ Ioi c) c, x < y :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)
    exact ⟨lowerApproach m fun y hy => (m.and (t y hy.2)).mono fun _ w =>
      u w.1.1 hy.1 w.2.le,upperApproach m fun y hy => (m.and (t y hy.2)).mono fun _ w =>
      v w.1.1 hy.1 w.2.le⟩
  · haveI : (TailTop S).NeBot := h
    have m : ∀ᶠ x in TailTop S, x ∈ S := eventually_inf_principal.mpr (by simp)
    have t (y : ℝ) : ∀ᶠ x in TailTop S, y ≤ x :=
      (eventually_ge_atTop y).filter_mono inf_le_left
    exact ⟨upperApproach m fun y hy => (m.and (t y)).mono fun _ w => u hy w.1 w.2,
      lowerApproach m fun y hy => (m.and (t y)).mono fun _ w => v hy w.1 w.2⟩
  · haveI : (TailBot S).NeBot := h
    have m : ∀ᶠ x in TailBot S, x ∈ S := eventually_inf_principal.mpr (by simp)
    have t (y : ℝ) : ∀ᶠ x in TailBot S, x ≤ y :=
      (eventually_le_atBot y).filter_mono inf_le_left
    exact ⟨lowerApproach m fun y hy => (m.and (t y)).mono fun _ w => u w.1 hy w.2,
      upperApproach m fun y hy => (m.and (t y)).mono fun _ w => v w.1 hy w.2⟩
abbrev MonotoneSideAndTailLimits := @proposition_3_6_2

theorem p150_l14 (u : MonotoneOn f S) (hc : c ∈ S) (l : Cluster (S ∩ Iio c) c)
    (r : Cluster (S ∩ Ioi c) c) :
    ∃ a b, SideLimit .left S f c a ∧ SideLimit .right S f c b ∧ a ≤ f c ∧ f c ≤ b ∧
      (ContinuousWithinAt f S c ↔ a = b) ∧ (Ioo a b \ {f c}) ⊆ (f '' S)ᶜ := by
  have w := proposition_3_6_2 u (p149_l15.1.mp u) c
  have ba : f c ∈ upperBounds (f '' (S ∩ Iio c)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact u hx.1 hc (le_of_lt hx.2)
  have bb : f c ∈ lowerBounds (f '' (S ∩ Ioi c)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact u hc hx.1 (le_of_lt hx.2)
  let a := sSup (f '' (S ∩ Iio c))
  let b := sInf (f '' (S ∩ Ioi c))
  haveI := accPt_principal_iff_nhdsWithin.mp l
  haveI := accPt_principal_iff_nhdsWithin.mp r
  have la : a ≤ f c := csSup_le ((show (S ∩ Iio c).Nonempty from
    (inPunct (S ∩ Iio c) c).exists).image f) ba
  have rb : f c ≤ b := le_csInf ((show (S ∩ Ioi c).Nonempty from
    (inPunct (S ∩ Ioi c) c).exists).image f) bb
  have A : SideLimit .left S f c a := ⟨l,(w.1 l).1.1 ⟨_,ba⟩⟩
  have B : SideLimit .right S f c b := ⟨r,(w.2.1 r).1.1 ⟨_,bb⟩⟩
  refine ⟨a,b,A,B,la,rb,?_,?_⟩
  · rw [punctContinuous,(proposition_3_1_17 l r).2]
    constructor
    · rintro ⟨p,q⟩
      haveI : (punct (S ∩ sideSet .left c) c).NeBot := accPt_principal_iff_nhdsWithin.mp A.1
      haveI : (punct (S ∩ sideSet .right c) c).NeBot := accPt_principal_iff_nhdsWithin.mp B.1
      exact (tendsto_nhds_unique A.2 p.2).trans (tendsto_nhds_unique q.2 B.2)
    · intro e
      have h : f c = a := le_antisymm (rb.trans_eq e.symm) la
      rw [h]
      exact ⟨A,e.symm ▸ B⟩
  · rintro _ ⟨⟨h,k⟩,ne⟩ ⟨x,hx,rfl⟩
    rcases lt_trichotomy x c with e | rfl | e
    · exact h.not_ge (le_csSup ⟨_,ba⟩ ⟨x,⟨hx,e⟩,rfl⟩)
    · exact ne rfl
    · exact k.not_ge (csInf_le ⟨_,bb⟩ ⟨x,⟨hx,e⟩,rfl⟩)
abbrev JumpAndMissingValues := @p150_l14

theorem intervalOrd : Chapter01.BookInterval I ↔ I.Nontrivial ∧ I.OrdConnected := by
  rw [Chapter01.proposition_1_4_1]
  refine and_congr_right fun _ => ⟨fun h => ⟨?_⟩,fun h a ha b hb x l r =>
    h.out ha hb ⟨l.le,r.le⟩⟩
  intro a ha b hb x hx
  rcases hx.1.eq_or_lt with rfl | l
  · exact ha
  rcases hx.2.eq_or_lt with rfl | r
  · exact hb
  exact h _ ha _ hb _ l r

theorem monotoneConnectedContinuous {β : Type*} [LinearOrder β] [DenselyOrdered β]
    [TopologicalSpace β] [OrderTopology β] {u : ℝ → β}
    (h : MonotoneOn u S) (k : (u '' S).OrdConnected) : ContinuousOn u S := by
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases p : ∀ y ∈ S, a < u y
    · exact eventually_mem_nhdsWithin.mono p
    push Not at p
    obtain ⟨y,hy,l⟩ := p
    obtain ⟨b,r,s⟩ := exists_between ha
    obtain ⟨z,hz,e⟩ := k.out (mem_image_of_mem u hy) (mem_image_of_mem u hx)
      (show b ∈ Icc (u y) (u x) from ⟨l.trans r.le,s.le⟩)
    have zx : z < x := lt_of_not_ge fun q => s.not_ge ((h hx hz q).trans_eq e)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zx)] with w hw t
    exact r.trans_le (e.symm.trans_le (h hz hw (le_of_lt t)))
  · intro a ha
    by_cases p : ∀ y ∈ S, u y < a
    · exact eventually_mem_nhdsWithin.mono p
    push Not at p
    obtain ⟨y,hy,l⟩ := p
    obtain ⟨b,r,s⟩ := exists_between ha
    obtain ⟨z,hz,e⟩ := k.out (mem_image_of_mem u hx) (mem_image_of_mem u hy)
      (show b ∈ Icc (u x) (u y) from ⟨r.le,s.le.trans l⟩)
    have xz : x < z := lt_of_not_ge fun q => r.not_ge (e.symm.trans_le (h hz hx q))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds xz)] with w hw t
    exact ((h hw hz (le_of_lt t)).trans_eq e).trans_lt s

theorem orderContinuous (u : eitherOrder f S) (k : (f '' S).OrdConnected) : ContinuousOn f S := by
  rcases u with h | h
  · exact monotoneConnectedContinuous h k
  · exact monotoneConnectedContinuous (β := ℝᵒᵈ) (u := f) h.dual_right
      ⟨fun _ ha _ hb _ hz => k.out hb ha ⟨hz.2,hz.1⟩⟩

theorem corollary_3_6_3 (i : Chapter01.BookInterval I) (u : eitherOrder f I)
    (n : (f '' I).Nontrivial) : Chapter01.BookInterval (f '' I) ↔ ContinuousOn f I :=
  ⟨fun k => orderContinuous u (intervalOrd.mp k).2,fun h =>
    intervalOrd.mpr ⟨n,((intervalOrd.mp i).2.isPreconnected.image f h).ordConnected⟩⟩
abbrev IntervalRangeCriterion := @corollary_3_6_3
theorem p152_l73 (i : Chapter01.BookInterval I) (u : eitherStrict f I) :
    Chapter01.BookInterval (f '' I) ↔ ContinuousOn f I := by
  obtain ⟨x,hx,y,hy,e⟩ := (intervalOrd.mp i).1.exists_lt
  have inj := u.elim StrictMonoOn.injOn StrictAntiOn.injOn
  exact corollary_3_6_3 i (u.imp StrictMonoOn.monotoneOn StrictAntiOn.antitoneOn)
    ⟨f x,mem_image_of_mem f hx,f y,mem_image_of_mem f hy,fun t => e.ne (inj hx hy t)⟩
abbrev StrictIntervalRangeCriterion := @p152_l73
theorem p150_l26 (h : I.Nonempty) (b : ℝ) :
    (f '' I = {b} ↔ ∀ x ∈ I, f x = b) ∧ ((∀ x ∈ I, f x = b) → ContinuousOn f I) := by
  refine ⟨⟨fun e _ hx => show _ ∈ ({b} : Set ℝ) from e ▸ mem_image_of_mem f hx,fun p => ?_⟩,
    fun p => (show ContinuousOn (fun _ => b) I from continuousOn_const).congr fun _ hx => p _ hx⟩
  ext y
  constructor
  · rintro ⟨x,m,rfl⟩
    exact p _ m
  · intro hy
    rw [mem_singleton_iff.mp hy]
    exact ⟨_,h.choose_spec,p _ h.choose_spec⟩
abbrev ConstantRangeAndContinuity := @p150_l26

theorem corollary_3_6_4 (u : eitherOrder f I) :
    {x ∈ I | ¬ContinuousWithinAt f I x}.Countable := by
  rcases u with h | h
  · exact h.countable_not_continuousWithinAt
  · exact h.countable_not_continuousWithinAt
abbrev CountablyManyJumps := @corollary_3_6_4

def innerJumps (f : ℝ → ℝ) (I : Set ℝ) := {c ∈ I |
  Cluster (I ∩ Iio c) c ∧ Cluster (I ∩ Ioi c) c ∧ ¬ContinuousWithinAt f I c}

theorem p151_l17 (i : Chapter01.BookInterval I) (u : MonotoneOn f I) :
    ∃ q : innerJumps f I → ℚ, StrictMono q ∧
      ∀ c : innerJumps f I, ∃ a b, SideLimit .left I f c a ∧ SideLimit .right I f c b ∧
        a < (q c : ℝ) ∧ (q c : ℝ) < b := by
  have gap (x : innerJumps f I) : ∃ q : ℚ, ∃ a b, SideLimit .left I f x a ∧
      SideLimit .right I f x b ∧ a < (q:ℝ) ∧ (q:ℝ) < b := by
    obtain ⟨m,l,r,n⟩ := x.property
    obtain ⟨a,b,s,t,h,k,e,_⟩ := p150_l14 u m l r
    obtain ⟨q,v,w⟩ := exists_rat_btwn ((h.trans k).lt_of_ne (fun z => n (e.mpr z)))
    exact ⟨q,a,b,s,t,v,w⟩
  let q := fun x => (gap x).choose
  refine ⟨q,?_,fun x => (gap x).choose_spec⟩
  intro x y h
  obtain ⟨a,b,_,r,_,v⟩ := (gap x).choose_spec
  obtain ⟨d,e,l,_,w,_⟩ := (gap y).choose_spec
  obtain ⟨t,k,m⟩ := exists_between (show (x:ℝ) < y from h)
  have ht := (intervalOrd.mp i).2.out x.property.1 y.property.1
    (show t ∈ Icc (x:ℝ) y from ⟨k.le,m.le⟩)
  haveI := accPt_principal_iff_nhdsWithin.mp r.1
  haveI := accPt_principal_iff_nhdsWithin.mp l.1
  have bt : b ≤ f t := by
    apply le_of_tendsto r.2
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds k)] with z hz p
    exact u hz.1.1 ht (le_of_lt p)
  have td : f t ≤ d := by
    apply ge_of_tendsto l.2
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds m)] with z hz p
    exact u ht hz.1.1 (le_of_lt p)
  exact_mod_cast (v.trans_le (bt.trans td)).trans w
abbrev RationalJumpLabels := @p151_l17

theorem p152_l05 (u : eitherStrict f S) :
    InjOn f S ∧ ∃ g, InvOn g f S (f '' S) ∧ MapsTo g (f '' S) S := by
  have i : InjOn f S := u.elim StrictMonoOn.injOn StrictAntiOn.injOn
  exact ⟨i,Function.invFunOn f S,
    ⟨fun _ hx => i (Function.invFunOn_mem ⟨_,hx,rfl⟩) hx (Function.invFunOn_eq ⟨_,hx,rfl⟩),
      fun _ h => Function.invFunOn_eq h⟩,fun _ h => Function.invFunOn_mem h⟩
abbrev StrictOrderHasInverse := @p152_l05

theorem p152_l11 (k : LeftInvOn g f I) :
    (StrictMonoOn f I → StrictMonoOn g (f '' I)) ∧
    (StrictAntiOn f I → StrictAntiOn g (f '' I)) ∧ g '' (f '' I) = I := by
  refine ⟨?_,?_,?_⟩
  · rintro h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    rw [k hx,k hy]
    exact (h.lt_iff_lt hx hy).mp e
  · rintro h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    rw [k hx,k hy]
    exact lt_of_not_ge fun w => e.not_ge (h.antitoneOn hx hy w)
  · ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      rwa [k hy]
    · exact fun hx => ⟨_,mem_image_of_mem f hx,k hx⟩
abbrev InverseOrientation := @p152_l11
theorem proposition_3_6_6 (i : Chapter01.BookInterval I) (u : eitherStrict f I)
    (k : LeftInvOn g f I) : ContinuousOn g (f '' I) := by
  obtain ⟨a,b,e⟩ := p152_l11 k
  apply orderContinuous (u.imp (fun h => (a h).monotoneOn) (fun h => (b h).antitoneOn))
  rw [e]
  exact (intervalOrd.mp i).2
abbrev ContinuousInverseOnImage := @proposition_3_6_6

def skip (x : ℝ) := if x < 0 then x else x+1
def unskip (x : ℝ) := if x < 0 then x else x-1
theorem example_3_6_7 :
    StrictMono skip ∧ ¬ContinuousAt skip 0 ∧ range skip = Iio 0 ∪ Ici 1 ∧
    ¬Chapter01.BookInterval (range skip) ∧ InvOn unskip skip univ (Iio 0 ∪ Ici 1) ∧
    ContinuousOn unskip (Iio 0 ∪ Ici 1) := by
  have m : StrictMono skip := by
    intro a b e
    unfold skip
    split_ifs <;> linarith
  have l : LeftInvOn unskip skip univ := by
    intro x _
    unfold unskip skip
    split_ifs <;> linarith
  have e : range skip = Iio 0 ∪ Ici 1 := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      by_cases p : x < 0
      · exact Or.inl (by simpa [skip,p] using p)
      · exact Or.inr (by simp [skip,p]; linarith)
    · rintro (h|h)
      · exact ⟨y,if_pos h⟩
      · change 1 ≤ y at h
        exact ⟨y-1,by simp [skip,show ¬y-1 < 0 by linarith]⟩
  have i : Chapter01.BookInterval univ := Or.inr (Or.inr (Or.inr rfl))
  have d : ¬Chapter01.BookInterval (range skip) := by
    rw [e]
    intro w
    have z := (intervalOrd.mp w).2.out (show (-1:ℝ) ∈ Iio 0 ∪ Ici 1 by simp)
      (show (1:ℝ) ∈ Iio 0 ∪ Ici 1 by simp) (show (0:ℝ) ∈ Icc (-1) 1 by simp)
    norm_num at z
  refine ⟨m,?_,e,d,⟨l,?_⟩,?_⟩
  · intro h
    have t : Tendsto skip (𝓝[<] 0) (𝓝 0) :=
      (show Tendsto id (𝓝[<] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).congr'
        (eventually_mem_nhdsWithin.mono fun _ hx => (if_pos hx).symm)
    have z := tendsto_nhds_unique t (h.continuousWithinAt (s := Iio 0)).tendsto
    norm_num [skip] at z
  · rw [← e,← image_univ]
    exact l.rightInvOn_image
  · rw [← e,← image_univ]
    exact proposition_3_6_6 i (.inl (m.strictMonoOn _)) l
abbrev JumpWithContinuousInverse := example_3_6_7

theorem p152_l69 (i : Chapter01.BookInterval I) (j : Chapter01.BookInterval J)
    (u : eitherStrict f I) (e : f '' I = J) (k : LeftInvOn g f I) :
    ContinuousOn f I ∧ ContinuousOn g J := by
  subst J
  exact ⟨orderContinuous (u.imp StrictMonoOn.monotoneOn StrictAntiOn.antitoneOn)
    (intervalOrd.mp j).2,proposition_3_6_6 i u k⟩
abbrev ContinuousInBothDirections := @p152_l69

end Lebl.BasicAnalysis1.Chapter03

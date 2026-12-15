import Zorich.MathematicalAnalysis1.Chapter04.Discontinuities
import Zorich.MathematicalAnalysis1.Chapter04.Global
import Zorich.MathematicalAnalysis1.Chapter03.Endpoints
import Mathlib.Topology.Order.Monotone

namespace Zorich.MathematicalAnalysis1.Chapter04
noncomputable section
open Filter Topology Set Function Chapter03
variable {E : Set ℝ} {f : ℝ → ℝ} {a b l r : ℝ}

abbrev strict (f : ℝ → ℝ) (E : Set ℝ) := StrictMonoOn f E ∨ StrictAntiOn f E
abbrev ordered (f : ℝ → ℝ) (E : Set ℝ) := MonotoneOn f E ∨ AntitoneOn f E

-- 184:27-29 claim StrictInjectivity | Neither direction of strict monotonicity needs an interval for injectivity.
theorem p184_l27 (h : strict f E) : InjOn f E := h.elim StrictMonoOn.injOn StrictAntiOn.injOn

-- 184:25-32 proposition ContinuousInjection | On a closed interval continuity gives the converse.
theorem proposition_4_2_1 (p : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    InjOn f (Icc a b) ↔ strict f (Icc a b) :=
  ⟨h.strictMonoOn_of_injOn_Icc' p,p184_l27⟩

-- 184:33-44 claim NoTurningTriple | An injective continuous map preserves strict betweenness.
theorem p184_l33 (p : a ≤ b) (h : ContinuousOn f (Icc a b)) (k : InjOn f (Icc a b))
    {x y z : ℝ} (i : x ∈ Icc a b) (j : y ∈ Icc a b) (u : z ∈ Icc a b)
    (xy : x < y) (yz : y < z) :
    (f x < f y ∧ f y < f z) ∨ (f z < f y ∧ f y < f x) :=
  ((proposition_4_2_1 p h).mp k).imp (fun t => ⟨t i j xy,t j u yz⟩)
    (fun t => ⟨t j u yz,t i j xy⟩)

-- 184:49-56 claim ForwardOrder | Equation (4.1): order is reflected as well as preserved.
theorem p184_l49 (h : StrictMonoOn f E) (i : a ∈ E) (j : b ∈ E) : a < b ↔ f a < f b :=
  (h.lt_iff_lt i j).symm

-- 184:46-185:17 proposition OrderedInverse | The inverse on the image is bijective in the same orientation.
theorem proposition_4_2_2 (h : strict f E) :
    BijOn f E (f '' E) ∧ InvOn (invFunOn f E) f E (f '' E) ∧
    invFunOn f E '' (f '' E) = E ∧
    (StrictMonoOn f E → StrictMonoOn (invFunOn f E) (f '' E)) ∧
    (StrictAntiOn f E → StrictAntiOn (invFunOn f E) (f '' E)) := by
  have i := p184_l27 h
  have j : BijOn f E (f '' E) := ⟨mapsTo_image _ _,i,Subset.rfl⟩
  have k := i.leftInvOn_invFunOn
  refine ⟨j,j.invOn_invFunOn,i.invFunOn_image Subset.rfl,?_,?_⟩
  · rintro m _ ⟨x,u,rfl⟩ _ ⟨y,v,rfl⟩ e
    rw [k u,k v]; exact (m.lt_iff_lt u v).mp e
  rintro m _ ⟨x,u,rfl⟩ _ ⟨y,v,rfl⟩ e
  rw [k u,k v]
  exact lt_of_not_ge fun w => e.not_ge (m.antitoneOn u v w)

-- 185:8-17 claim InverseOrder | Equation (4.2) on the image and its decreasing counterpart.
theorem p185_l08 (i : a ∈ f '' E) (j : b ∈ f '' E) :
    (StrictMonoOn f E → (invFunOn f E a < invFunOn f E b ↔ a < b)) ∧
    (StrictAntiOn f E → (invFunOn f E a < invFunOn f E b ↔ b < a)) := by
  refine ⟨fun m => ((proposition_4_2_2 (.inl m)).2.2.2.1 m).lt_iff_lt i j,fun m => ?_⟩
  have q := (proposition_4_2_2 (.inr m)).2.2.2.2 m
  exact ⟨fun h => lt_of_not_ge fun w => h.not_ge (q.antitoneOn i j w),q j i⟩

structure Profile (f : ℝ → ℝ) (E : Set ℝ) (a l r : ℝ) : Prop where
  mem : a ∈ E
  ltend : Tendsto f (left E a) (𝓝 l)
  rtend : Tendsto f (right E a) (𝓝 r)
  lo : l ≤ f a
  hi : f a ≤ r
  before : ∀ x ∈ E, x < a → f x ≤ l
  after : ∀ x ∈ E, a < x → r ≤ f x
  activeL : l < f a → (left E a).NeBot
  activeR : f a < r → (right E a).NeBot

-- 185:23-44 claim MonotoneSideBounds | Use the supremum on the left and infimum on the right, filling an absent side by the central value.
theorem p185_l23 (m : MonotoneOn f E) (i : a ∈ E) : ∃ l r, Profile f E a l r := by
  have L : ∃ l, Tendsto f (left E a) (𝓝 l) ∧ l ≤ f a ∧
      (∀ x ∈ E, x < a → f x ≤ l) ∧ (l < f a → (left E a).NeBot) := by
    by_cases h : (left E a).NeBot
    · haveI := h
      have u : f a ∈ upperBounds (f '' (E ∩ Iio a)) := by
        rintro _ ⟨x,⟨j,k⟩,rfl⟩; exact m j i (le_of_lt k)
      have t : E ∩ Iio a ∈ left E a := self_mem_nhdsWithin
      have k := theorem_3_2_6_upper t (fun x hx => mem_nhdsWithin_of_mem_nhds
        (le_mem_nhds hx.2)) (m.mono inter_subset_left)
      exact ⟨_,k.2 ⟨_,u⟩,csSup_le ((Filter.nonempty_of_mem t).image f) u,
        fun x j q => le_csSup ⟨_,u⟩ ⟨x,⟨j,q⟩,rfl⟩,fun _ => h⟩
    exact ⟨_,p176_l39 h _ _,le_rfl,fun x j k => m j i k.le,fun q => False.elim (lt_irrefl _ q)⟩
  obtain ⟨u,t,w,d,k⟩ := L
  by_cases h : (right E a).NeBot
  · haveI := h
    have v : f a ∈ lowerBounds (f '' (E ∩ Ioi a)) := by
      rintro _ ⟨x,⟨j,q⟩,rfl⟩; exact m i j (le_of_lt q)
    have s : E ∩ Ioi a ∈ right E a := self_mem_nhdsWithin
    have z := theorem_3_2_6_lower s (fun x hx => mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds hx.2)) (m.mono inter_subset_left)
    exact ⟨u,_,i,t,z.2 ⟨_,v⟩,w,le_csInf ((Filter.nonempty_of_mem s).image f) v,d,
      fun x j q => csInf_le ⟨_,v⟩ ⟨x,⟨j,q⟩,rfl⟩,k,fun _ => h⟩
  exact ⟨u,f a,i,t,p176_l39 h _ _,w,le_rfl,d,fun x j q => m i j q.le,k,
    fun q => False.elim (lt_irrefl _ q)⟩

-- 185:21-47 proposition MonotoneJumps | Negation handles the decreasing case on the same relative sides.
theorem proposition_4_2_3 (h : ordered f E) (n : definition_4_1_4 f E a) :
    definition_4_1_6 f E a := by
  rcases h with m|m
  · obtain ⟨l,r,k⟩ := p185_l23 m n.1
    exact ⟨n,⟨l,k.ltend⟩,⟨r,k.rtend⟩⟩
  obtain ⟨l,r,k⟩ := p185_l23 (f := fun x => -f x) (fun _ i _ j p =>
    neg_le_neg (m i j p)) n.1
  exact ⟨n,⟨-l,by simpa using k.ltend.neg⟩,⟨-r,by simpa using k.rtend.neg⟩⟩

abbrev holes (l c r : ℝ) := Ioo l c ∪ Ioo c r

-- 185:49-186:14 corollary MissingValues | An actual side jumps, and both open gaps miss the range.
theorem corollary_4_2_1 (k : Profile f E a l r) (n : definition_4_1_4 f E a) :
    (((left E a).NeBot ∧ l < f a) ∨ ((right E a).NeBot ∧ f a < r)) ∧
    Disjoint (holes l (f a) r) (f '' E) := by
  constructor
  · by_cases p : l < f a
    · exact .inl ⟨k.activeL p,p⟩
    have u := le_antisymm k.lo (le_of_not_gt p)
    have v : f a < r := by
      by_contra! q
      have w := le_antisymm q k.hi
      apply n.2
      rw [← continuousWithinAt_sdiff_self,show E \ {a} = E ∩ Iio a ∪ E ∩ Ioi a by
        ext x; simp only [Set.mem_sdiff,mem_singleton_iff,mem_union,mem_inter_iff,mem_Iio,mem_Ioi]
        grind [ne_iff_lt_or_gt],continuousWithinAt_union]
      have lt := k.ltend
      have rt := k.rtend
      rw [u] at lt
      rw [w] at rt
      exact ⟨lt,rt⟩
    exact .inr ⟨k.activeR v,v⟩
  apply Set.disjoint_left.mpr
  rintro _ j ⟨x,i,rfl⟩
  rcases lt_trichotomy x a with h|rfl|h
  · rcases j with j|j <;> linarith [j.1,k.before x i h,k.lo]
  · rcases j with j|j
    · exact lt_irrefl _ j.2
    exact lt_irrefl _ j.1
  rcases j with j|j <;> linarith [j.2,k.after x i h,k.hi]

-- 185:55-186:14 claim DecreasingGaps | Reflection gives reversed inequalities and reflected missing intervals.
theorem p185_l55 (m : AntitoneOn f E) (n : definition_4_1_4 f E a) :
    ∃ l r, Tendsto f (left E a) (𝓝 l) ∧ Tendsto f (right E a) (𝓝 r) ∧
      f a ≤ l ∧ r ≤ f a ∧ (f a < l ∨ r < f a) ∧ Disjoint (holes r (f a) l) (f '' E) := by
  obtain ⟨l,r,k⟩ := p185_l23 (f := fun x => -f x) (fun _ i _ j p => neg_le_neg (m i j p)) n.1
  have d := corollary_4_2_1 k ⟨n.1,fun h => n.2 (by simpa [Pi.neg_def] using h.neg)⟩
  refine ⟨-l,-r,by simpa using k.ltend.neg,by simpa using k.rtend.neg,
    by linarith [k.lo],by linarith [k.hi],?_,?_⟩
  · rcases d.1 with p|p
    · left; linarith [p.2]
    right; linarith [p.2]
  apply Set.disjoint_left.mpr
  rintro _ j ⟨x,i,rfl⟩
  apply Set.disjoint_left.mp d.2 _ (mem_image_of_mem _ i)
  rcases j with j|j
  · right; constructor <;> linarith [j.1,j.2]
  left; constructor <;> linarith [j.1,j.2]

-- 186:15-19 claim OrderedGaps | The right boundary at an earlier point cannot exceed the later left boundary.
theorem p186_l15 {u v : ℝ} (m : MonotoneOn f E) (i : Profile f E a l r)
    (j : Profile f E b u v) (h : a < b) :
    r ≤ u ∧ Disjoint (holes l (f a) r) (holes u (f b) v) := by
  have q : r ≤ u := by
    by_cases k : f a < r
    · haveI := i.activeR k
      obtain ⟨x,⟨s,t⟩,w⟩ := (show ∀ᶠ x in right E a, x ∈ E ∩ Ioi a ∧ x < b from
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h))).exists
      exact (i.after x s t).trans (j.before x s w)
    exact (le_of_not_gt k).trans (j.before a i.mem h)
  refine ⟨q,Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> linarith [hx.2,hy.1,i.hi,j.lo]

-- 186:21-30 corollary CountablyManyJumps | Either weak monotonicity direction gives an at-most-countable exceptional set.
theorem corollary_4_2_2 (m : ordered f E) :
    {x | definition_4_1_4 f E x}.Countable :=
  m.elim MonotoneOn.countable_not_continuousWithinAt AntitoneOn.countable_not_continuousWithinAt

-- 186:23-30 claim RationalGapLabels | Disjoint inhabited open intervals have distinct rational labels.
theorem p186_l23 {ι : Type*} (l r : ι → ℝ) (h : ∀ i, l i < r i)
    (d : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))) :
    ∃ q : ι → ℚ, Injective q ∧ ∀ i, (q i:ℝ) ∈ Ioo (l i) (r i) := by
  choose q k using fun i => exists_rat_btwn (h i)
  refine ⟨q,fun i j e => ?_,k⟩
  by_contra n
  exact Set.disjoint_left.mp (d n) (k i) (by rw [e]; exact k j)

lemma continuousOfFilled (m : MonotoneOn f E)
    (h : ∀ x ∈ E, ∀ y ∈ E, Icc (f x) (f y) ⊆ f '' E) : ContinuousOn f E := by
  intro a i
  by_contra n
  obtain ⟨l,r,k⟩ := p185_l23 m i
  obtain ⟨p,d⟩ := corollary_4_2_1 k ⟨i,n⟩
  rcases p with ⟨u,w⟩|⟨u,w⟩
  · obtain ⟨x,j,t⟩ := Filter.nonempty_of_mem (show E ∩ Iio a ∈ left E a from self_mem_nhdsWithin)
    obtain ⟨z,s,v⟩ := exists_between w
    exact Set.disjoint_left.mp d (.inl ⟨s,v⟩)
      (h x j a i ⟨(k.before _ j t).trans s.le,v.le⟩)
  obtain ⟨x,j,t⟩ := Filter.nonempty_of_mem (show E ∩ Ioi a ∈ right E a from self_mem_nhdsWithin)
  obtain ⟨z,s,v⟩ := exists_between w
  exact Set.disjoint_left.mp d (.inr ⟨s,v⟩)
    (h a i x j ⟨s.le,v.le.trans (k.after _ j t)⟩)

lemma continuousOfIntervalImage (m : ordered f E) (k : OrdConnected (f '' E)) :
    ContinuousOn f E := by
  rcases m with m|m
  · exact continuousOfFilled m fun x i y j => k.out (mem_image_of_mem _ i) (mem_image_of_mem _ j)
  have h : ContinuousOn (fun x => -f x) E := by
    apply continuousOfFilled (fun _ i _ j p => neg_le_neg (m i j p))
    intro x i y j z v
    obtain ⟨u,w,e⟩ := k.out (mem_image_of_mem f j) (mem_image_of_mem f i)
      (show -z ∈ Icc (f y) (f x) from ⟨by linarith [v.2],by linarith [v.1]⟩)
    exact ⟨u,w,by dsimp; linarith⟩
  intro x hx
  simpa [Pi.neg_def] using (h x hx).neg

-- 186:32-187:8 proposition MonotoneImageCriterion | The closed interval of endpoint values must be filled exactly.
theorem proposition_4_2_4 (h : a ≤ b) (m : ordered f (Icc a b)) :
    ContinuousOn f (Icc a b) ↔ f '' Icc a b = uIcc (f a) (f b) := by
  constructor
  · intro t
    rcases m with u|u
    · rw [uIcc_of_le (u (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h)]
      exact t.image_Icc_of_monotoneOn h u
    rw [uIcc_of_ge (u (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h)]
    exact t.image_Icc_of_antitoneOn h u
  exact fun e => continuousOfIntervalImage m (by rw [e]; infer_instance)

-- 187:9-12 theorem InverseOnImage | Every strictly ordered function has an inverse in the same direction.
theorem theorem_4_2_5 (h : strict f E) :
    InvOn (invFunOn f E) f E (f '' E) ∧ strict (invFunOn f E) (f '' E) := by
  obtain ⟨_,i,_,u,v⟩ := proposition_4_2_2 h
  exact ⟨i,h.imp u v⟩

-- 187:13-21 theorem ContinuousInverse | The inverse on the closed interval of values is continuous.
theorem theorem_4_2_5_interval (p : a ≤ b) (h : strict f (Icc a b)) (t : ContinuousOn f (Icc a b)) :
    f '' Icc a b = uIcc (f a) (f b) ∧ ContinuousOn (invFunOn f (Icc a b)) (f '' Icc a b) :=
  ⟨(proposition_4_2_4 p (h.imp StrictMonoOn.monotoneOn StrictAntiOn.antitoneOn)).mp t,
    continuousOfIntervalImage ((theorem_4_2_5 h).2.imp StrictMonoOn.monotoneOn
      StrictAntiOn.antitoneOn) (by rw [(proposition_4_2_2 h).2.2.1]; infer_instance)⟩

abbrev StrictInjectivity := @p184_l27
abbrev ContinuousInjection := @proposition_4_2_1
abbrev NoTurningTriple := @p184_l33
abbrev ForwardOrder := @p184_l49
abbrev OrderedInverse := @proposition_4_2_2
abbrev InverseOrder := @p185_l08
abbrev MonotoneSideBounds := @p185_l23
abbrev MonotoneJumps := @proposition_4_2_3
abbrev MissingValues := @corollary_4_2_1
abbrev DecreasingGaps := @p185_l55
abbrev OrderedGaps := @p186_l15
abbrev CountablyManyJumps := @corollary_4_2_2
abbrev RationalGapLabels := @p186_l23
abbrev MonotoneImageCriterion := @proposition_4_2_4
abbrev InverseOnImage := @theorem_4_2_5
abbrev ContinuousInverse := @theorem_4_2_5_interval

end
end Zorich.MathematicalAnalysis1.Chapter04

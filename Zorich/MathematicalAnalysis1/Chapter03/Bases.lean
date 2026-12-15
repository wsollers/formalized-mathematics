import Zorich.MathematicalAnalysis1.Chapter03.LimitLaws

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set
variable {X Y : Type*} {f : X → ℝ} {A : ℝ} {B : FilterBasis X}

-- 147:20-26 definition DirectedBase | The two displayed conditions on members and refinements, literally.
def definition_3_2_11 (S : Set (Set X)) :=
  (∀ u ∈ S, u.Nonempty) ∧ ∀ u ∈ S, ∀ v ∈ S, ∃ w ∈ S, w ⊆ u ∩ v

-- 147:20-26 counterexample EmptyBaseFamily | The two universal clauses alone also accept an empty collection.
theorem p147_l20_obstruction : definition_3_2_11 (∅ : Set (Set ℝ)) ∧
    ¬∃ C : FilterBasis ℝ, C.sets = ∅ := by
  refine ⟨by simp [definition_3_2_11],?_⟩
  rintro ⟨C,h⟩; exact C.nonempty.ne_empty h

-- 147:20-149:7 correction ProperFilterBase | The implicit inhabited-family requirement is exactly what is missing.
theorem p147_l20_corrected {S : Set (Set X)} : S.Nonempty ∧ definition_3_2_11 S ↔
    ∃ C : FilterBasis X, C.sets = S ∧ C.filter.NeBot := by
  constructor
  · rintro ⟨p,q,r⟩
    let C : FilterBasis X := ⟨S,p,fun {u v} i j => r u i v j⟩
    exact ⟨C,rfl,C.hasBasis.neBot_iff.mpr (fun {_} h => q _ h)⟩
  rintro ⟨C,rfl,h⟩
  exact ⟨C.nonempty,fun _ hu => C.hasBasis.neBot_iff.mp h hu,fun _ i _ j => C.inter_sets i j⟩

def window (E : Set ℝ) (a r s : ℝ) := {x ∈ E | a-r < x ∧ x < a+s ∧ x ≠ a}
def absoluteTail (E : Set ℝ) (c : ℝ) := {x ∈ E | c < |x|}
abbrev far (E : Set ℝ) : Filter ℝ := (atTop ⊔ atBot) ⊓ 𝓟 E
abbrev infinityBase : Filter ℝ := atTop ⊔ atBot

-- 148:12-33 table DeletedWindows | Relative asymmetric windows; taking the whole line gives the ordinary puncture.
theorem table_3_1_finite {E U : Set ℝ} {a : ℝ} : U ∈ approach E a ↔
    ∃ r > 0, ∃ s > 0, window E a r s ⊆ U := by
  rw [approach,Metric.mem_nhdsWithin_iff]
  constructor
  · rintro ⟨r,p,h⟩
    refine ⟨r,p,r,p,?_⟩
    rintro x ⟨e,l,u,k⟩
    exact h ⟨by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith, e,k⟩
  rintro ⟨r,p,s,q,h⟩
  refine ⟨min r s,lt_min p q,?_⟩
  rintro x ⟨w,e,k⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at w
  exact h ⟨e,by linarith [min_le_left r s,w.1],by linarith [min_le_right r s,w.2],k⟩

lemma infinityTest {P : ℝ → Prop} : (∀ᶠ x in infinityBase, P x) ↔
    ∃ c : ℝ, ∀ x : ℝ, c < |x| → P x := by
  rw [infinityBase,eventually_sup,atTop_basis_Ioi.eventually_iff,atBot_basis_Iio.eventually_iff]
  constructor
  · rintro ⟨⟨a,_,h⟩,b,_,k⟩
    refine ⟨max a (-b),fun x p => ?_⟩
    rcases lt_abs.mp p with u|v
    · exact h (show x ∈ Ioi a from (le_max_left _ _).trans_lt u)
    exact k (show x ∈ Iio b by change x < b; linarith [le_max_right a (-b)])
  rintro ⟨c,h⟩
  exact ⟨⟨c,trivial,fun x t => h x (lt_abs.mpr (.inl t))⟩,
    ⟨-c,trivial,fun x t => h x (lt_abs.mpr (.inr (by change x < -c at t; linarith)))⟩⟩

-- 148:19-45 table AbsoluteTails | Unsigned infinity on an unbounded set is the join of both real ends restricted to it.
theorem table_3_1_infinite (E : Set ℝ) : (far E).HasBasis (fun _ : ℝ => True) (absoluteTail E) ∧
    ((far E).NeBot ↔ ∀ c : ℝ, ∃ x ∈ E, c < |x|) := by
  have h : (far E).HasBasis (fun _ : ℝ => True) (absoluteTail E) := by
    apply hasBasis_iff.mpr
    intro U
    change (∀ᶠ x in infinityBase ⊓ 𝓟 E, x ∈ U) ↔ _
    rw [eventually_inf_principal,infinityTest]
    simp only [true_and,absoluteTail,subset_def,mem_setOf_eq,and_imp]
    exact exists_congr fun _ => forall_congr' fun _ => forall_swap
  exact ⟨h,by simp [h.neBot_iff,absoluteTail,Set.Nonempty]⟩

-- 148:46-57 claim RestrictedSideLimits | Side conditions already exclude the endpoint.
theorem p148_l46 (a : ℝ) (E : Set ℝ) :
    approach (E ∩ Ioi a) a = 𝓝[E ∩ Ioi a] a ∧
    approach (E ∩ Iio a) a = 𝓝[E ∩ Iio a] a := by
  have h (s : Set ℝ) (p : a ∉ s) : s \ {a} = s :=
    Subset.antisymm sdiff_subset (fun x hx => ⟨hx,by rintro (rfl : x = a); exact p hx⟩)
  simp [approach,h (E ∩ Ioi a) (by simp),h (E ∩ Iio a) (by simp)]

-- 148:58-73 claim RestrictedEnds | A fixed cutoff removes the opposite tail; naturals use strict final segments.
theorem p148_l58 (E : Set ℝ) (c : ℝ) : far (E ∩ Ioi c) = atTop ⊓ 𝓟 E ∧
    far (E ∩ Iio c) = atBot ⊓ 𝓟 E ∧ (atTop : Filter ℕ).HasBasis (fun _ => True) Ioi := by
  refine ⟨?_,?_,atTop_basis_Ioi⟩
  · ext U
    change (∀ᶠ x in infinityBase ⊓ 𝓟 (E ∩ Ioi c), x ∈ U) ↔ (∀ᶠ x in atTop ⊓ 𝓟 E, x ∈ U)
    rw [eventually_inf_principal,eventually_inf_principal,infinityBase,eventually_sup]
    exact ⟨fun h => (h.1.and (eventually_gt_atTop c)).mono fun x k e => k.1 ⟨e,k.2⟩,
      fun h => ⟨h.mono fun _ k e => k e.1,(eventually_lt_atBot c).mono fun _ p e => (p.not_gt e.2).elim⟩⟩
  ext U
  change (∀ᶠ x in infinityBase ⊓ 𝓟 (E ∩ Iio c), x ∈ U) ↔ (∀ᶠ x in atBot ⊓ 𝓟 E, x ∈ U)
  rw [eventually_inf_principal,eventually_inf_principal,infinityBase,eventually_sup]
  exact ⟨fun h => (h.2.and (eventually_lt_atBot c)).mono fun x k e => k.1 ⟨e,k.2⟩,
    fun h => ⟨(eventually_gt_atTop c).mono fun _ p e => (p.not_gt e.2).elim,h.mono fun _ k e => k e.1⟩⟩

-- 148:74-77 claim IntervalBaseIntersection | A window intersection uses smaller radii, a tail intersection the larger cutoff.
theorem p148_l74 (E : Set ℝ) (a r s t u : ℝ) :
    window E a r s ∩ window E a t u = window E a (min r t) (min s u) ∧
    absoluteTail E r ∩ absoluteTail E s = absoluteTail E (max r s) := by
  have h : a-min r t = max (a-r) (a-t) := by
    rcases le_total r t with k|k
    · rw [min_eq_left k,max_eq_left (by linarith)]
    · rw [min_eq_right k,max_eq_right (by linarith)]
  constructor <;> ext x <;> simp only [window,absoluteTail,mem_setOf_eq,mem_inter_iff,
    h,add_min,max_lt_iff,lt_min_iff] <;> tauto

-- 148:78-80 claim DiskRefinement | In the plane any two open balls through a point contain a smaller centered ball.
theorem p148_l78 {Z : Type*} [MetricSpace Z] {p a b : Z} {r s : ℝ}
    (h : p ∈ Metric.ball a r) (k : p ∈ Metric.ball b s) :
    ∃ t > 0, Metric.ball p t ⊆ Metric.ball a r ∩ Metric.ball b s :=
  Metric.mem_nhds_iff.mp (inter_mem (Metric.isOpen_ball.mem_nhds h) (Metric.isOpen_ball.mem_nhds k))

def disk (a b r : ℝ) := {z : ℝ × ℝ | (z.1-a)^2+(z.2-b)^2 < r^2}

-- 148:78-80 counterexample LensNotDisk | A vertical chord is too long for the horizontal width of a lens.
theorem p148_l79 : (0,0) ∈ disk (-1) 0 (3/2) ∩ disk 1 0 (3/2) ∧
    ¬ ∃ a b r, disk (-1) 0 (3/2) ∩ disk 1 0 (3/2) = disk a b r := by
  refine ⟨by norm_num [disk],?_⟩
  rintro ⟨a,b,r,e⟩
  have v : (0,1) ∈ disk a b r := by rw [← e]; norm_num [disk]
  have w : (0,-1) ∈ disk a b r := by rw [← e]; norm_num [disk]
  have l : (1,0) ∉ disk a b r := by rw [← e]; norm_num [disk]
  have m : (-1,0) ∉ disk a b r := by rw [← e]; norm_num [disk]
  simp only [disk,mem_setOf_eq,not_lt] at v w l m
  nlinarith

-- 149:9-25 definition BaseLimit | Ordinary filter convergence is the image-containment test.
theorem definition_3_2_12 : Tendsto f B.filter (𝓝 A) ↔
    ∀ V ∈ 𝓝 A, ∃ U ∈ B, f '' U ⊆ V := by
  simp only [tendsto_def,B.mem_filter_iff,image_subset_iff]

-- 149:26-41 claim BasePrecision | Passing to symmetric neighborhoods does not change the limit.
theorem p149_l26 : Tendsto f B.filter (𝓝 A) ↔
    ∀ ε > 0, ∃ U ∈ B, ∀ x ∈ U, |f x-A| < ε := by
  simp only [Metric.tendsto_nhds,B.hasBasis.eventually_iff,id,Real.dist_eq]

-- 149:46-55 claim LeftLimitPrecision | Left endpoint test in terms of a positive width.
theorem p149_l46 {u : ℝ → ℝ} {a : ℝ} : Tendsto u (𝓝[<] a) (𝓝 A) ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ioo (a-δ) a, |u x-A| < ε := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  refine forall_congr' fun ε => forall_congr' fun _ => exists_congr fun δ => and_congr_right fun d => ?_
  constructor
  · rintro h x ⟨l,r⟩
    simpa [Real.dist_eq] using h r (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  intro h x p q
  rw [Real.dist_eq,abs_lt] at q
  rw [Real.dist_eq]; exact h _ ⟨by linarith [q.1],p⟩

-- 149:56-64 claim NegativeTailPrecision | Decode the negative infinite input.
theorem p149_l56 {u : ℝ → ℝ} : Tendsto u atBot (𝓝 A) ↔
    ∀ ε > 0, ∃ d : ℝ, ∀ x < d, |u x-A| < ε := by
  simp [Metric.tendsto_nhds,atBot_basis_Iio.eventually_iff,Real.dist_eq]

-- 150:4-27 claim UnsignedInfiniteLimit | Magnitude exceeds every positive threshold on a base member.
theorem p150_l4 : Tendsto f B.filter infinityBase ↔
    ∀ c > 0, ∃ U ∈ B, ∀ x ∈ U, c < |f x| := by
  constructor
  · intro t c _
    exact B.hasBasis.eventually_iff.mp (t.eventually (infinityTest.mpr ⟨c,fun _ h => h⟩))
  intro h
  apply tendsto_def.mpr
  intro U u
  obtain ⟨c,w⟩ := infinityTest.mp (show ∀ᶠ x in infinityBase, x ∈ U from u)
  obtain ⟨V,v,r⟩ := h (max c 1) (lt_max_of_lt_right one_pos)
  exact B.mem_filter_iff.mpr ⟨V,v,fun x hx => w _ ((le_max_left _ _).trans_lt (r x hx))⟩

-- 150:28-44 claim SignedInfiniteLimits | Signed thresholds range over the whole line.
theorem p150_l28 : (Tendsto f B.filter atTop ↔ ∀ c, ∃ U ∈ B, ∀ x ∈ U, c < f x) ∧
    (Tendsto f B.filter atBot ↔ ∀ c, ∃ U ∈ B, ∀ x ∈ U, f x < c) := by
  simp [B.hasBasis.tendsto_iff atTop_basis_Ioi,B.hasBasis.tendsto_iff atBot_basis_Iio]

-- 150:45-58 exercise InfiniteInputOutput | Specialize thresholds to positive input and negative output infinity.
theorem p150_l45 {u : ℝ → ℝ} : Tendsto u atTop atBot ↔ ∀ c, ∃ d, ∀ x > d, u x < c := by
  simp [atTop_basis_Ioi.tendsto_iff atBot_basis_Iio]

-- 150:63-64 definition ConstantOverBase | One member supports a constant value.
theorem definition_3_2_13 : (∃ c, definition_3_2_4 B.filter f c) ↔
    ∃ c, ∃ U ∈ B, ∀ x ∈ U, f x = c := by simp [definition_3_2_4,B.hasBasis.eventually_iff]

-- 150:65-66 definition BoundedOverBase | The upper estimate can always be chosen positive.
theorem definition_3_2_14 : localBound B.filter f ↔
    ∃ c > 0, ∃ U ∈ B, ∀ x ∈ U, |f x| < c := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨max c 1,lt_max_of_lt_right one_pos,B.hasBasis.eventually_iff.mp
      (h.mono fun _ t => t.trans_le (le_max_left _ _))⟩
  rintro ⟨c,_,h⟩; exact ⟨c,B.hasBasis.eventually_iff.mpr h⟩

-- 150:67-68 definition InfinitesimalOverBase | Specialize the precision test to zero.
theorem definition_3_2_15 : p133_l78 B.filter f ↔
    ∀ ε > 0, ∃ U ∈ B, ∀ x ∈ U, |f x| < ε := by simpa [p133_l78] using
      (p149_l26 (B := B) (f := f) (A := 0))

-- 150:69-151:13 claim GeneralBaseTransfer | The filter-level theorems specialize to any proper base, also on nonnumeric domains.
theorem p150_l69 [B.filter.NeBot] (t : Tendsto f B.filter (𝓝 A)) :
    localBound B.filter f ∧ ∀ C, Tendsto f B.filter (𝓝 C) → A = C :=
  ⟨theorem_3_2_1_b t,fun _ s => theorem_3_2_1_c t s⟩

abbrev DirectedBase := @definition_3_2_11
abbrev EmptyBaseFamily := @p147_l20_obstruction
abbrev ProperFilterBase := @p147_l20_corrected
abbrev DeletedWindows := @table_3_1_finite
abbrev AbsoluteTails := @table_3_1_infinite
abbrev RestrictedSideLimits := @p148_l46
abbrev RestrictedEnds := @p148_l58
abbrev IntervalBaseIntersection := @p148_l74
abbrev DiskRefinement := @p148_l78
abbrev LensNotDisk := @p148_l79
abbrev BaseLimit := @definition_3_2_12
abbrev BasePrecision := @p149_l26
abbrev LeftLimitPrecision := @p149_l46
abbrev NegativeTailPrecision := @p149_l56
abbrev UnsignedInfiniteLimit := @p150_l4
abbrev SignedInfiniteLimits := @p150_l28
abbrev InfiniteInputOutput := @p150_l45
abbrev ConstantOverBase := @definition_3_2_13
abbrev BoundedOverBase := @definition_3_2_14
abbrev InfinitesimalOverBase := @definition_3_2_15
abbrev GeneralBaseTransfer := @p150_l69

end
end Zorich.MathematicalAnalysis1.Chapter03

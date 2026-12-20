import Trench.IntroductionToRealAnalysis.Chapter03.Transport
import Trench.IntroductionToRealAnalysis.Chapter03.Ends

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn)
open scoped Topology
variable {s t : Set ℝ} {f g d : ℝ → ℝ} {a b L : ℝ} {r : Filter ℝ}

-- Non-strict tails work also at included endpoints, where they reduce to
-- evaluation. Strictly monotone parameterizations are not required.
def Edge (s : Set ℝ) (R : ℝ → ℝ → Prop) (F : ℝ → ℝ) (L : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ c ∈ s, ∀ x ∈ s, R c x → |F x-L| < ε

theorem edge_iff {R : ℝ → ℝ → Prop} (m : s ∈ r)
    (late : ∀ c ∈ s, ∀ᶠ x in r, R c x)
    (B : ∀ u ∈ r, ∃ c ∈ s, ∀ x ∈ s, R c x → x ∈ u) :
    Edge s R f L ↔ Tendsto f r (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq]
  refine ⟨fun k ε h => ?_,fun k ε h => B _ (k ε h)⟩
  obtain ⟨c,hc,w⟩ := k ε h
  filter_upwards [m,late c hc] with x hx l using w x hx l

theorem right_iff (E : RightEnd a s r) :
    Edge s (· ≤ ·) f L ↔ Tendsto f r (𝓝 L) := by
  refine edge_iff E.mem (fun c hc => (E.late _ hc).mono fun _ e => e.le) (fun u hu => ?_)
  obtain ⟨c,hc,_,z⟩ := E.base _ hu
  exact ⟨c,hc,z⟩

theorem left_iff (h : a < b) :
    Edge (Ioc a b) (· ≥ ·) f L ↔ Tendsto f (𝓝[>] a) (𝓝 L) := by
  refine edge_iff (Ioc_mem_nhdsGT h) (fun c hc => ?_) (fun u hu => ?_)
  · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hc.1)] with x hx using le_of_lt hx
  obtain ⟨d,hd,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hu
  obtain ⟨c,i,j⟩ := exists_between (lt_min h hd)
  obtain ⟨p,q⟩ := lt_min_iff.mp j
  exact ⟨c,⟨i,p.le⟩,fun x hx w => k ⟨hx.1,lt_of_le_of_lt w q⟩⟩

theorem left_infinite (b : ℝ) :
    Edge (Iic b) (· ≥ ·) f L ↔ Tendsto f atBot (𝓝 L) := by
  refine edge_iff (Iic_mem_atBot b) (fun c _ => eventually_le_atBot c) (fun u hu => ?_)
  obtain ⟨c,k⟩ := mem_atBot_sets.mp hu
  exact ⟨min b c,mem_Iic.mpr (min_le_left _ _),fun x _ hx => k x (le_trans hx (min_le_right _ _))⟩

theorem closed_edge (h : a ∈ s) {R : ℝ → ℝ → Prop}
    (e : ∀ x ∈ s, R x a) (w : ∀ x ∈ s, R a x → x = a) :
    Edge s R f L ↔ f a = L := by
  constructor
  · intro k
    by_contra n
    obtain ⟨c,hc,z⟩ := k _ (abs_pos.mpr (sub_ne_zero.mpr n))
    exact (z _ h (e c hc)).false
  intro t ε i
  exact ⟨a,h,fun x hx j => by simpa [w x hx j,t] using i⟩

def EndsAt (f : ℝ → ℝ) (s : Set ℝ) (a L : ℝ) :=
  LocalOn f s ∧ ∃ l u, Edge s (· ≥ ·) (fun x => area f x a) l ∧
    Edge s (· ≤ ·) (area f a) u ∧ L = l+u

theorem p174_l39 (E : RightEnd a s r) :
    EndsAt f s a L ↔ LocalOn f s ∧ Tendsto (area f a) r (𝓝 L) := by
  unfold EndsAt
  simp only [right_iff E,closed_edge E.start (R := (· ≥ ·)) (fun x hx => E.lower x hx)
    (fun x hx k => le_antisymm k (E.lower _ hx)),(point f a).2]
  constructor
  · rintro ⟨i,_,_,rfl,t,rfl⟩; exact ⟨i,by simpa using t⟩
  exact fun h => ⟨h.1,0,L,rfl,h.2,(zero_add _).symm⟩
abbrev OrderedCutoffsRecoverRightTruncation := @p174_l39 -- 174:37-40

private theorem pull {F H : ℝ → ℝ} {R S : ℝ → ℝ → Prop}
    (A : MapsTo g s t) (B : SurjOn g s t)
    (m : ∀ x ∈ s, ∀ y ∈ s, R x y → S (g x) (g y))
    (n : ∀ x ∈ s, ∀ y ∈ s, S (g x) (g y) → R x y ∨ g x = g y)
    (e : ∀ x ∈ s, H x = F (g x)) (z : ∀ x, R x x) :
    Edge s R H L ↔ Edge t S F L := by
  constructor
  · intro k ε p
    obtain ⟨c,hc,w⟩ := k ε p
    refine ⟨_,A hc,fun y hy i => ?_⟩
    obtain ⟨x,hx,rfl⟩ := B hy
    rcases n c hc x hx i with l|l
    · rw [← e x hx]; exact w _ hx l
    rw [← l,← e c hc]; exact w _ hc (z _)
  intro k ε p
  obtain ⟨y,hy,w⟩ := k ε p
  obtain ⟨c,hc,rfl⟩ := B hy
  exact ⟨c,hc,fun x hx l => by rw [e x hx]; exact w _ (A hx) (m c hc x hx l)⟩

theorem theorem_3_4_13 (o : s.OrdConnected) (i : LocalOn f t)
    (j : DerivativesOn g d s) (k : LocalOn d s)
    (m : MonotoneOn g s ∨ AntitoneOn g s) (A : MapsTo g s t) (B : SurjOn g s t)
    (h : a ∈ s) :
    EndsAt (fun x => f (g x)*|d x|) s a L ↔ EndsAt f t (g a) L := by
  let H := fun x => f (g x)*|d x|
  have w {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (e : x ≤ y) :
      Has H x y (area f (min (g x) (g y)) (max (g x) (g y))) := by
    rcases e.eq_or_lt with rfl|e
    · simpa [(point f (g x)).2] using point H x
    have b := i _ (show min (g x) (g y) ∈ t from by
        rcases min_choice (g x) (g y) with z|z <;> rw [z]; exact A hx; exact A hy)
      _ (show max (g x) (g y) ∈ t from by
        rcases max_choice (g x) (g y) with z|z <;> rw [z]; exact A hx; exact A hy)
      (min_le_max)
    have S := o.out hx hy
    exact ((theorem_3_3_18 e (fun z hz => (j _ (S hz)).mono S) (k _ hx _ hy e.le)
      (m.imp (fun u => u.mono S) (fun u => u.mono S)) b.2.1).2 _).mp ⟨b,rfl⟩
  have I : LocalOn H s := fun _ hx _ hy e => (w hx hy e).1
  rcases m with m|m
  · have Z (x : ℝ) (hx : x ∈ s) (y : ℝ) (hy : y ∈ s) :
        area H x y = area f (g x) (g y) := by
      rcases le_total x y with e|e
      · simpa [min_eq_left (m hx hy e),max_eq_right (m hx hy e)] using (w hx hy e).2
      rw [(p188_l49 H x y).1,(p188_l49 f (g x) (g y)).1]
      simp [min_eq_left (m hy hx e),max_eq_right (m hy hx e),(w hy hx e).2]
    have P (l : ℝ) : Edge s (· ≥ ·) (fun x => area H x a) l ↔
        Edge t (· ≥ ·) (fun x => area f x (g a)) l :=
      pull A B (fun _ hx _ hy e => m hy hx e) (fun _ hx _ hy e =>
        (le_total _ _).imp_right fun z => le_antisymm (m hx hy z) e)
        (fun _ hx => Z _ hx a h) (fun _ => le_rfl)
    have Q (u : ℝ) : Edge s (· ≤ ·) (area H a) u ↔ Edge t (· ≤ ·) (area f (g a)) u :=
      pull A B (fun _ hx _ hy e => m hx hy e) (fun _ hx _ hy e =>
        (le_total _ _).imp_right fun z => le_antisymm e (m hy hx z))
        (Z a h) (fun _ => le_rfl)
    change EndsAt H s a L ↔ _
    simp only [EndsAt,I,i,P,Q]
  have Z (x : ℝ) (hx : x ∈ s) (y : ℝ) (hy : y ∈ s) :
      area H x y = area f (g y) (g x) := by
    rcases le_total x y with e|e
    · simpa [min_eq_right (m hx hy e),max_eq_left (m hx hy e)] using (w hx hy e).2
    rw [(p188_l49 H x y).1,(p188_l49 f (g y) (g x)).1]
    simp [min_eq_right (m hy hx e),max_eq_left (m hy hx e),(w hy hx e).2]
  have P (l : ℝ) : Edge s (· ≥ ·) (fun x => area H x a) l ↔
      Edge t (· ≤ ·) (area f (g a)) l :=
    pull A B (fun _ hx _ hy e => m hy hx e) (fun _ hx _ hy e =>
      (le_total _ _).imp_right fun z => le_antisymm e (m hx hy z))
      (fun _ hx => Z _ hx a h) (fun _ => le_rfl)
  have Q (u : ℝ) : Edge s (· ≤ ·) (area H a) u ↔
      Edge t (· ≥ ·) (fun x => area f x (g a)) u :=
    pull A B (fun _ hx _ hy e => m hx hy e) (fun _ hx _ hy e =>
      (le_total _ _).imp_right fun z => le_antisymm (m hy hx z) e)
      (Z a h) (fun _ => le_rfl)
  constructor
  · rintro ⟨_,l,u,p,q,rfl⟩; exact ⟨i,u,l,(Q u).mp q,(P l).mp p,add_comm _ _⟩
  rintro ⟨_,l,u,p,q,rfl⟩; exact ⟨I,u,l,(P u).mpr q,(Q l).mpr p,add_comm _ _⟩
abbrev MonotoneTransportOfIndependentEnds := @theorem_3_4_13 -- 174:41-175:8

private theorem regular_split {c : ℝ} (h : RI f a b) (k : c ∈ Ioo a b) :
    SplitLimit f (Ioo a b) (𝓝[>] a) (𝓝[<] b) c (area f a b) := by
  have I : LocalOn f (Icc a b) := fun _ hx _ hy e => theorem_3_3_8 h hx.1 e hy.2
  have A := theorem_3_3_8 h le_rfl k.1.le k.2.le
  have B := theorem_3_3_8 h k.1.le k.2.le le_rfl
  have L := exercise_3_4_1_b k.1 A.2.1 (fun x hx y hy e =>
    I x ⟨hx.1.le,hx.2.trans k.2.le⟩ y ⟨hy.1.le,hy.2.trans k.2.le⟩ e)
  have R := exercise_3_4_1_a k.2 B.2.1 (fun x hx y hy e =>
    I x ⟨k.1.le.trans hx.1,hx.2.le⟩ y ⟨k.1.le.trans hy.1,hy.2.le⟩ e)
  exact ⟨k,fun _ hx _ hy => I _ (Ioo_subset_Icc_self hx) _ (Ioo_subset_Icc_self hy),
    _,_,L.2.1.2.2,R.2.1.2.2,(theorem_3_3_9 A B).2⟩

-- The cubic is increasing on the image interval but doubles back on
-- the parameter interval. The absolute derivative counts this extra travel.
theorem p175_l05_counterexample :
    ∃ G D : ℝ → ℝ, MonotoneOn G (Ioo 2 3) ∧ (∀ x, HasDerivAt G (D x) x) ∧
      LocalOn D (Ioo 2 3) ∧ MapsTo G (Ioo 0 1) (Ioo 2 3) ∧
      SurjOn G (Ioo 0 1) (Ioo 2 3) ∧
      SplitLimit (fun _ => 1) (Ioo 2 3) (𝓝[>] 2) (𝓝[<] 3) (5/2) 1 ∧
      ∃ L > 1, SplitLimit (fun x => |D x|) (Ioo 0 1) (𝓝[>] 0) (𝓝[<] 1) (1/2) L := by
  let G := fun x : ℝ => 6*x^3-9*x^2+4*x+2
  let D := fun x : ℝ => 18*x^2-18*x+4
  have d (x : ℝ) : HasDerivAt G (D x) x := by
    have i := hasDerivAt_id' x
    convert! ((((i.pow 3).const_mul 6).sub ((i.pow 2).const_mul 9)).add
      (i.const_mul 4)).add_const 2 using 1
    unfold D; norm_num <;> ring
  have C : Continuous D := by unfold D; fun_prop
  have M : MonotoneOn G (Ioo 2 3) := by
    intro x hx y hy e
    have r : 0 ≤ 6*(x^2+x*y+y^2)-9*(x+y)+4 := by
      nlinarith [hx.1,hy.1,sq_nonneg (x-2),sq_nonneg (y-2),
        mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hy.1)]
    unfold G
    linarith [mul_nonneg (sub_nonneg.mpr e) r]
  have a : G 0 = 2 := by norm_num [G]
  have b : G 1 = 3 := by norm_num [G]
  refine ⟨G,D,M,d,local_cont ordConnected_Ioo C.continuousOn,?_,?_,?_,?_⟩
  · intro x hx
    have p (z : ℝ) : 0 < 6*z^2-9*z+4 := by nlinarith [sq_nonneg (z-3/4)]
    unfold G
    constructor
    · linarith [mul_pos hx.1 (p x)]
    linarith [mul_pos (sub_pos.mpr hx.2) (p (1-x))]
  · intro y hy
    have W : Continuous G := by unfold G; fun_prop
    obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc zero_le_one W.continuousOn
      (show y ∈ Icc (G 0) (G 1) by rw [a,b]; exact Ioo_subset_Icc_self hy)
    exact ⟨x,⟨hx.1.lt_of_ne (fun t => hy.1.ne (a.symm.trans (congrArg G t))),
      hx.2.lt_of_ne (fun t => hy.2.ne ((congrArg G t).trans b))⟩,rfl⟩
  · have H := example_5_1_11 (by norm_num : (2:ℝ) ≤ 3) 1
    have T := regular_split H.1 (c := 5/2) (by norm_num)
    rw [H.2,show (1:ℝ)*(3-2) = 1 by norm_num] at T
    exact T
  have I := lemma_5_2_7 zero_le_one C.continuousOn
  have J := (theorem_3_3_5 I).1
  have W := J.sub I
  have V := (exercise_3_3_13 zero_lt_one W.1
    (fun x _ => sub_nonneg.mpr (le_abs_self _))).2 (1/2) (by norm_num)
    ((C.abs.sub C).continuousWithinAt) (by norm_num [D])
  rw [W.2,corollary_3_3_13 (F := G) (fun x _ => (d x).hasDerivWithinAt) I,a,b] at V
  exact ⟨_,by linarith,regular_split J (by norm_num)⟩
abbrev ImageIntervalRegularityDoesNotControlParameters := p175_l05_counterexample -- 175:4-8

end Trench.IntroductionToRealAnalysis.Chapter03

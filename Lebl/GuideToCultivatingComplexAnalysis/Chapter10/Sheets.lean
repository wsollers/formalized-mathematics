import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Monodromy
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Examples

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Set Filter Metric Complex Chapter01 Chapter02 Chapter03 Chapter04 Chapter05 Chapter06
open scoped Topology
variable {U V W B : Set ℂ} {f g h : ℂ → ℂ} {x y p : ℂ}

def Branch (f : ℂ → ℂ) (U B : Set ℂ) (g : ℂ → ℂ) :=
  Holomorphic g B ∧ MapsTo g B U ∧ ∀ y ∈ B, f (g y) = y

def SplitOver (f : ℂ → ℂ) (U B : Set ℂ) :=
  ∀ x ∈ U, f x ∈ B → ∃ g, Branch f U B g ∧ g (f x) = x

def definition_10_2_7 (f : ℂ → ℂ) (U V : Set ℂ) :=
  IsOpen U ∧ IsOpen V ∧ Holomorphic f U ∧ MapsTo f U V ∧ SurjOn f U V ∧
    ∀ y ∈ V, ∃ B, PlaneDomain B ∧ y ∈ B ∧ B ⊆ V ∧ SplitOver f U B
abbrev Cover := definition_10_2_7

lemma Cover.hol (c : Cover f U V) : Holomorphic f U := c.2.2.1
lemma Cover.maps (c : Cover f U V) : MapsTo f U V := c.2.2.2.1
lemma Cover.onto (c : Cover f U V) : SurjOn f U V := c.2.2.2.2.1
lemma Cover.split (c : Cover f U V) :
    ∀ y ∈ V, ∃ B, PlaneDomain B ∧ y ∈ B ∧ B ⊆ V ∧ SplitOver f U B := c.2.2.2.2.2

lemma Branch.inj (a : Branch f U B g) : InjOn g B :=
  fun x hx y hy e => (a.2.2 x hx).symm.trans ((congrArg f e).trans (a.2.2 y hy))

lemma Branch.sheet (o : PlaneDomain B) (a : Branch f U B g) :
    PlaneDomain (g '' B) ∧ g '' B ⊆ U ∧ Biholomorphism g B (g '' B) :=
  ⟨⟨injectiveOpen o.1 a.1 a.inj,o.2.image _ (fun x hx =>
    (a.1 x hx).continuousAt.continuousWithinAt)⟩,a.2.1.image_subset,
    (theorem_5_6_3 o.1 a.1 a.inj).2.2⟩

lemma Branch.left (a : Branch f U B g) (hx : x ∈ g '' B) : g (f x) = x := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [a.2.2 _ hy]

lemma SplitOver.locallyInjective (s : SplitOver f U B) (b : PlaneDomain B)
    (hx : x ∈ U) (y : f x ∈ B) : ∃ T ∈ 𝓝 x, InjOn f T := by
  obtain ⟨g,a,e⟩ := s x hx y
  exact ⟨g '' B,(a.sheet b).1.1.mem_nhds ⟨_,y,e⟩,fun _ i _ j k =>
    (a.left i).symm.trans ((congrArg g k).trans (a.left j))⟩

lemma Cover.loc (c : Cover f U V) (hx : x ∈ U) : ∃ T ∈ 𝓝 x, InjOn f T := by
  obtain ⟨B,b,y,_,s⟩ := c.split _ (c.maps hx)
  exact s.locallyInjective b hx y

lemma Cover.equalNear (c : Cover f U V) (a : ContinuousAt g p) (b : ContinuousAt h p)
    (m : g p ∈ U) (e : g p = h p) (j : f ∘ g =ᶠ[𝓝 p] f ∘ h) : g =ᶠ[𝓝 p] h := by
  obtain ⟨T,t,i⟩ := c.loc m
  filter_upwards [a.preimage_mem_nhds t,b.preimage_mem_nhds (show T ∈ 𝓝 (h p) by rwa [← e]),j]
    with z l r k
  exact i l r k

lemma Cover.unique (c : Cover f U V) (w : PlaneDomain W) (a : Holomorphic g W)
    (b : Holomorphic h W) (m : MapsTo g W U) (e : EqOn (f ∘ g) (f ∘ h) W)
    (hp : p ∈ W) (j : g p = h p) : EqOn g h W :=
  (analytic w.1 a).eqOn_of_preconnected_of_eventuallyEq (analytic w.1 b) w.2.2 hp
    (c.equalNear (a p hp).continuousAt (b p hp).continuousAt (m hp) j
      (e.eventuallyEq_of_mem (w.1.mem_nhds hp)))

theorem p226_l40 (c : Cover f U V) (b : PlaneDomain B) (s : SplitOver f U B) :
    ∃ S : Set (Set ℂ), ⋃₀ S = U ∩ f ⁻¹' B ∧ S.PairwiseDisjoint id ∧
      ∀ T ∈ S, PlaneDomain T ∧ Biholomorphism f T B := by
  let S := {T | ∃ g, Branch f U B g ∧ T = g '' B}
  refine ⟨S,Subset.antisymm ?_ ?_,?_,?_⟩
  · intro x hx
    obtain ⟨_,⟨g,a,rfl⟩,y,hy,rfl⟩ := mem_sUnion.mp hx
    exact ⟨a.2.1 hy,by change f (g y) ∈ B; rwa [a.2.2 _ hy]⟩
  · rintro x ⟨hx,h⟩
    obtain ⟨g,a,e⟩ := s x hx h
    exact mem_sUnion.mpr ⟨_,⟨g,a,rfl⟩,_,h,e⟩
  · rintro _ ⟨g,a,rfl⟩ _ ⟨h,d,rfl⟩ n
    apply Set.disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,j⟩
    have r : x = y := (a.2.2 x hx).symm.trans ((congrArg f j.symm).trans (d.2.2 y hy))
    subst y
    exact n ((c.unique b a.1 d.1 a.2.1 (fun z hz => (a.2.2 z hz).trans
      (d.2.2 z hz).symm) hx j.symm).image_eq)
  rintro _ ⟨g,a,rfl⟩
  have i := a.sheet b
  have k : InvOn g f (g '' B) B := ⟨fun _ hz => a.left hz,fun _ hz => a.2.2 _ hz⟩
  exact ⟨i.1,⟨fun _ hz => by obtain ⟨_,h,rfl⟩ := hz; rwa [a.2.2 _ h],k.1.injOn,
    fun y hy => ⟨_,mem_image_of_mem _ hy,a.2.2 _ hy⟩⟩,
    fun z hz => c.hol z (i.2.1 hz),g,k,a.1⟩
abbrev DisjointBiholomorphicSheets := @p226_l40

theorem p226_l41 (o : IsOpen U) (v : IsOpen V) (d : Holomorphic f U)
    (m : MapsTo f U V) (r : SurjOn f U V)
    (s : ∀ y ∈ V, ∃ B, PlaneDomain B ∧ y ∈ B ∧ B ⊆ V ∧
      ∃ S : Set (Set ℂ), ⋃₀ S = U ∩ f ⁻¹' B ∧ S.PairwiseDisjoint id ∧
        ∀ T ∈ S, PlaneDomain T ∧ Biholomorphism f T B) : Cover f U V := by
  refine ⟨o,v,d,m,r,fun y hy => ?_⟩
  obtain ⟨B,b,h,t,S,l,_,j⟩ := s y hy
  refine ⟨B,b,h,t,fun x hx k => ?_⟩
  obtain ⟨T,u,z⟩ := mem_sUnion.mp (show x ∈ ⋃₀ S by rw [l]; exact ⟨hx,k⟩)
  obtain ⟨_,a,_,g,i,q⟩ := j T u
  have n : T ⊆ U := (subset_sUnion_of_mem u).trans (by rw [l]; exact inter_subset_left)
  exact ⟨g,⟨q,fun _ hw => n (i.1.mapsTo a.surjOn hw),fun _ hw => i.2 hw⟩,i.1 z⟩
abbrev SheetsGiveUniformInverseBranches := @p226_l41

theorem p226_l42 (c : Cover f U V) (b : PlaneDomain B) (s : SplitOver f U B) :
    ∃ S : Set (Set ℂ), S.Countable ∧ ⋃₀ S = U ∩ f ⁻¹' B ∧ S.PairwiseDisjoint id ∧
      ∀ T ∈ S, PlaneDomain T ∧ Biholomorphism f T B := by
  obtain ⟨S,e,i,d⟩ := p226_l40 c b s
  exact ⟨S,i.countable_of_isOpen (fun _ h => (d _ h).1.1) (fun _ h => (d _ h).1.2.1),e,i,d⟩
abbrev AtMostCountablyManySheets := @p226_l42

theorem p227_l07 (c : Cover f U V) (hp : p ∈ V) :
    ∃ r > 0, ball p r ⊆ V ∧ SplitOver f U (ball p r) := by
  obtain ⟨B,b,j,k,s⟩ := c.split p hp
  obtain ⟨r,a,l⟩ := Metric.isOpen_iff.mp b.1 p j
  refine ⟨r,a,l.trans k,fun x hx t => ?_⟩
  obtain ⟨g,d,e⟩ := s x hx (l t)
  exact ⟨g,⟨fun _ hz => d.1 _ (l hz),fun _ hz => d.2.1 (l hz),fun _ hz => d.2.2 _ (l hz)⟩,e⟩
abbrev EvenlyCoveredDiscs := @p227_l07

lemma ballDomain {r : ℝ} (p : ℂ) (a : 0 < r) : PlaneDomain (ball p r) :=
  ⟨isOpen_ball,⟨p,mem_ball_self a⟩,(convex_ball _ _).isPreconnected⟩

theorem example_10_2_9 : Cover exp univ {0}ᶜ := by
  refine ⟨isOpen_univ,isOpen_compl_singleton,fun _ _ => differentiableAt_exp,
    fun _ _ => exp_ne_zero _,fun y hy => ⟨log y,trivial,exp_log hy⟩,fun y hy => ?_⟩
  obtain ⟨r,a,l⟩ := Metric.isOpen_iff.mp isOpen_compl_singleton y hy
  obtain ⟨g,d,k⟩ := p093_l25 isOpen_ball (U := ball y r)
    ⟨y,mem_ball_self a,(convex_ball _ _).starConvex (mem_ball_self a)⟩ (fun h => l h rfl)
  have e (z) (hz : z ∈ ball y r) : exp (g z) = z := by simpa using p092_l14.mp (k z hz)
  refine ⟨_,ballDomain y a,mem_ball_self a,l,fun x _ hx =>
    ⟨fun z => g z-g (exp x)+x,⟨fun z hz => ((d z hz).differentiableAt.sub_const _).add_const _,
      mapsTo_univ _ _,?_⟩,by simp⟩⟩
  intro z hz
  rw [exp_add,exp_sub,e z hz,e _ hx,div_mul_cancel₀ _ (exp_ne_zero _)]
abbrev ExponentialCover := example_10_2_9

theorem example_10_2_8 : Cover (fun z : ℂ => z^2) {0}ᶜ {0}ᶜ := by
  have root (y : ℂ) (n : y ≠ 0) : exp (log y/2)^2 = y := by
    rw [sq,← exp_add,add_halves,exp_log n]
  refine ⟨isOpen_compl_singleton,isOpen_compl_singleton,fun _ _ => by fun_prop,
    fun _ h => pow_ne_zero _ h,fun y hy => ⟨_,exp_ne_zero _,root y hy⟩,fun y hy => ?_⟩
  obtain ⟨B,b,m,l,s⟩ := example_10_2_9.split y hy
  obtain ⟨g,d,_⟩ := s (log y) trivial (by rwa [exp_log hy])
  let R (w : ℂ) := exp (g w/2)
  have e (w) (hw : w ∈ B) : R w ^ 2 = w := by
    unfold R; rw [sq,← exp_add,add_halves,d.2.2 w hw]
  refine ⟨B,b,m,l,fun x hx h => ?_⟩
  change x^2 ∈ B at h
  have n : R (x^2) ≠ 0 := exp_ne_zero _
  refine ⟨fun w => R w / R (x^2) * x,⟨fun z hz =>
    (((d.1 _ hz).div_const (2:ℂ)).cexp.div_const _).mul_const _,
    fun _ _ => mul_ne_zero (div_ne_zero (exp_ne_zero _) n) hx,fun w hw => ?_⟩,
    by simp [n]⟩
  dsimp only; rw [mul_pow,div_pow,e _ hw,e _ h,div_mul_cancel₀ _ (pow_ne_zero _ hx)]
abbrev SquareCover := example_10_2_8

abbrev p226_l47 := @exercise_5_6_4
abbrev FixedFiberSizeExcludesCriticalPoints := @p226_l47

theorem example_10_2_10 {k : ℕ} (o : IsOpen U) (v : IsOpen V)
    (d : Holomorphic f U) (m : MapsTo f U V) (r : SurjOn f U V)
    (b : ∀ w ∈ V, {z ∈ U | f z = w}.Finite ∧ {z ∈ U | f z = w}.ncard = k) :
    Cover f U V := by
  classical
  refine ⟨o,v,d,m,r,fun y hy => ?_⟩
  let S := {z ∈ U | f z = y}
  have t : S.Finite := (b y hy).1
  obtain ⟨T,a,j⟩ := t.t2_separation
  have H (x) (hx : x ∈ S) : ∃ B ∈ 𝓝 y, ∃ g, Branch f (U ∩ T x) B g := by
    have u : IsOpen (U ∩ T x) := o.inter (a x).2
    obtain ⟨W,l,w,p,A,_,g,i,q⟩ := exercise_5_6_1 u
      (fun z hz => d _ hz.1) ⟨hx.1,(a x).1⟩ (p226_l47 o d m b _ hx.1)
    exact ⟨f '' W,A.mem_nhds ⟨x,p,hx.2⟩,g,fun z hz => (q z hz).differentiableAt,
      fun z hz => l (i.1.mapsTo (surjOn_image f W) hz),fun _ hz => i.2 hz⟩
  choose! B hB g hg using H
  obtain ⟨δ,e,l⟩ := Metric.mem_nhds_iff.mp ((v.eventually_mem hy).and
    ((eventually_all_finite t).mpr (fun x hx => eventually_mem_set.mpr (hB x hx))))
  refine ⟨_,ballDomain y e,mem_ball_self e,fun _ hz => (l hz).1,fun x hx u => ?_⟩
  let G := fun z => g z (f x)
  have Y (z) (hz : z ∈ S) := (hg z hz).2.1 ((l u).2 z hz)
  have i : InjOn G S := by
    intro z hz w hw E
    exact by_contra fun n => Set.disjoint_left.mp (j hz hw n) (Y z hz).2
      (by change G z ∈ _; rw [E]; exact (Y w hw).2)
  have K : G '' S = {w ∈ U | f w = f x} := by
    apply Set.eq_of_subset_of_ncard_le _ _ (b _ (m hx)).1
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨(Y z hz).1,(hg z hz).2.2 _ ((l u).2 z hz)⟩
    rw [i.ncard_image,(b _ (m hx)).2]
    exact (b y hy).2.ge
  obtain ⟨z,hz,w⟩ := (show x ∈ G '' S by rw [K]; exact ⟨hx,rfl⟩)
  exact ⟨g z,⟨fun _ hv => (hg z hz).1 _ ((l hv).2 z hz),
    fun _ hv => ((hg z hz).2.1 ((l hv).2 z hz)).1,
    fun _ hv => (hg z hz).2.2 _ ((l hv).2 z hz)⟩,w⟩
abbrev ConstantFiniteDegreeCover := @example_10_2_10
abbrev exercise_10_2_10 := @example_10_2_10
abbrev ExhaustFibersByLocalInverses := @exercise_10_2_10

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10

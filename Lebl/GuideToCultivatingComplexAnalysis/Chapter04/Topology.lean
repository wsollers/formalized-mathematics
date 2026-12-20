import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Primitives
import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Infinity

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Filter Metric Bornology OnePoint Chapter01 Chapter02 Chapter03
open scoped Topology Pointwise

variable {U S K : Set ℂ} {p z : ℂ} {r : ℝ} {A : List (ℤ × Track U)}

theorem p099_l31 : Simply univ ∧ Simply (ball 0 1) ∧ Simply UpperPlane := by
  have k : StarLike UpperPlane := by
    refine ⟨I,by simp [UpperPlane,p011_l63],?_⟩
    intro x hx a b ha hb h
    change 0 < x.im at hx
    simp only [UpperPlane,p011_l63,mem_setOf,real_smul,add_im,mul_im,ofReal_re,ofReal_im,
      I_im,zero_mul,add_zero,mul_one]
    rcases ha.eq_or_lt with e|e
    · nlinarith
    · exact add_pos_of_pos_of_nonneg e (mul_nonneg hb hx.le)
  exact ⟨exercise_4_3_1_a isOpen_univ ⟨0,trivial,(convex_univ).starConvex trivial⟩,
    exercise_4_3_1_a isOpen_ball ⟨0,mem_ball_self one_pos,
      (convex_ball _ _).starConvex (mem_ball_self one_pos)⟩,
    exercise_4_3_1_a (isOpen_lt continuous_const continuous_im) k⟩
abbrev StandardSimplyConnectedDomains := p099_l31

def extendedIndex (A : List (ℤ × Track U)) (x : RiemannSphere) :=
  x.elim 0 (Winding A)

theorem p103_l03 (a : Cycle A) :
    ContinuousOn (extendedIndex A) (finPt '' trace A)ᶜ ∧
      ∀ x ∈ (finPt '' trace A)ᶜ, ∃ n : ℤ, extendedIndex A x = n := by
  constructor
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    cases x using OnePoint.rec with
    | infty =>
      rw [OnePoint.continuousAt_infty',atInfinity]
      exact tendsto_const_nhds.congr' ((vanishesFar a).mono fun _ h => h.2.symm)
    | coe z =>
      rw [OnePoint.continuousAt_coe]
      exact (p095_l79 A).continuousAt ((traceCompact A).isClosed.isOpen_compl.mem_nhds
        (show z ∉ trace A from fun h => hx (mem_image_of_mem _ h)))
  · intro x hx
    cases x using OnePoint.rec with
    | infty => exact ⟨0,Int.cast_zero.symm⟩
    | coe z => exact proposition_4_1_2 a (fun h => hx (mem_image_of_mem _ h))
abbrev IndexAtInfinity := @p103_l03

theorem proposition_4_3_7 (o : PlaneDomain U) (k : IsConnected (finPt '' U)ᶜ) : Simply U := by
  refine ⟨o,fun A a z hz => ?_⟩
  obtain ⟨c,d⟩ := p103_l03 a
  have m := compl_subset_compl.mpr (image_mono (f := finPt) (traceSubset A))
  have n : finPt z ∈ (finPt '' U)ᶜ := by simpa [finPt] using hz
  exact countableConstant k.isPreconnected (c.mono m) (countable_range (fun i : ℤ => (i:ℂ)))
    (fun _ h => by obtain ⟨i,e⟩ := d _ (m h); exact ⟨i,e.symm⟩) n OnePoint.infty_notMem_image_coe
abbrev ConnectedSphereComplement := @proposition_4_3_7

theorem p103_l10 : IsConnected Puncturedᶜ ∧ ¬ IsConnected (finPt '' Punctured)ᶜ := by
  refine ⟨by simpa [Punctured] using (isConnected_singleton (x := (0:ℂ))),fun k => ?_⟩
  have h : PlaneDomain Punctured := by
    have c := outerConnected 0 (le_refl 0)
    simp only [closedBall_zero] at c
    exact ⟨isClosed_singleton.isOpen_compl,⟨⟨1,one_ne_zero⟩,c⟩⟩
  exact exercise_4_3_1_b (proposition_4_3_7 h k)
abbrev InfinityCannotBeDiscarded := p103_l10

theorem exercise_4_3_4 (m : sphere p r ⊆ U) (k : z ∈ ball p r) (n : z ∉ U) :
    ¬ Simply U := by
  intro s
  have h := pos_of_mem_ball k
  exact one_ne_zero (((exercise_4_1_6 h m).1 k).symm.trans (s.2 _ (roundCycle h m) z n))
abbrev EnclosedOmission := @exercise_4_3_4

theorem exercise_4_3_5 (k : IsCompact K) (h : K.Nonempty) (e : Exterior K S) :
    PlaneDomain S ∧ ¬ Simply S := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨R,m⟩ := (isBounded_iff_subset_closedBall 0).mp k.isBounded
  have b := mem_closedBall.mp (m hz)
  have M : sphere (0:ℂ) (R+1) ⊆ S := fun x hx =>
    containsOutside e (dist_nonneg.trans b) m (by
      rw [mem_compl_iff,mem_closedBall,mem_sphere.mp hx]; linarith)
  obtain ⟨p,hp,rfl⟩ := e.1
  exact ⟨⟨k.isClosed.isOpen_compl.connectedComponentIn,isConnected_connectedComponentIn_iff.mpr hp⟩,
    exercise_4_3_4 M (show z ∈ ball (0:ℂ) (R+1) by rw [mem_ball]; linarith)
      (fun j => connectedComponentIn_subset _ _ j hz)⟩
abbrev CompactObstacle := @exercise_4_3_5

theorem exercise_4_3_8_1 : Simply slitPlane ∧ Simply (-slitPlane) ∧
    (slitPlane ∩ -slitPlane).Nonempty ∧ ¬ Simply (slitPlane ∪ -slitPlane) := by
  have a : Simply slitPlane := exercise_4_3_1_a isOpen_slitPlane p091_l21.2.1
  have b : Simply (-slitPlane) := exercise_4_3_1_a (isOpen_slitPlane.preimage continuous_neg)
    ⟨-1,by simp,starConvex_one_slitPlane.neg⟩
  have h : slitPlane ∪ -slitPlane = Punctured := by
    ext z
    exact ⟨fun t => t.elim slitPlane_ne_zero
      (fun j => neg_ne_zero.mp (slitPlane_ne_zero j)),mem_slitPlane_or_neg_mem_slitPlane⟩
  have x : I ∈ slitPlane ∩ -slitPlane := by simp [mem_slitPlane_iff]
  exact ⟨a,b,⟨I,x⟩,h.symm ▸ exercise_4_3_1_b⟩
abbrev OppositeSlitsUnion := exercise_4_3_8_1

theorem exercise_4_3_8_2 : ¬ IsConnected (slitPlane ∩ -slitPlane) ∧
    ¬ Simply (slitPlane ∩ -slitPlane) := by
  have x : I ∈ slitPlane ∩ -slitPlane := by simp [mem_slitPlane_iff]
  have y : -I ∈ slitPlane ∩ -slitPlane := by simp [mem_slitPlane_iff]
  suffices n : ¬ IsConnected (slitPlane ∩ -slitPlane) from ⟨n,fun s => n s.1.2⟩
  intro s
  obtain ⟨z,⟨u,v⟩,e⟩ := s.isPreconnected.intermediate_value y x continuous_im.continuousOn
    (show (0:ℝ) ∈ Icc (-I).im I.im by simp)
  change -z ∈ slitPlane at v
  simp [mem_slitPlane_iff,e] at u v
  linarith
abbrev OppositeSlitsIntersection := exercise_4_3_8_2

def comb := {z : ℂ | z.im < 0 ∨ z.re ∉ range (fun n : ℤ => (n:ℝ))}
def tooth (n : ℤ) := (fun t : ℝ => (n:ℂ)+t*I) '' Ici 0

lemma combDomain : PlaneDomain comb := by
  have m : -I ∈ comb := by simp [comb]
  refine ⟨(isOpen_lt continuous_im continuous_const).union
    (Real.isOpen_compl_range_intCast.preimage continuous_re),⟨⟨_,m⟩,?_⟩⟩
  apply isPreconnected_of_forall (-I)
  intro z hz
  let g := fun t : ℝ => (z.re:ℂ)+t*I
  let H := {w : ℂ | w.im < 0}
  have c : Convex ℝ H := by
    intro x hx y hy a b ha hb h
    change x.im < 0 at hx; change y.im < 0 at hy
    simp [H,real_smul]
    rcases ha.eq_or_lt with e|e
    · nlinarith
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hb hy.le]
  rcases hz with h|h
  · exact ⟨H,fun _ j => Or.inl j,by simp [H],h,c.isPreconnected⟩
  · refine ⟨H ∪ range g,union_subset (fun _ j => Or.inl j) ?_,Or.inl (by simp [H]),
      Or.inr ⟨z.im,re_add_im _⟩,c.isPreconnected.union' ?_
        (isPreconnected_range (by unfold g; fun_prop))⟩
    · rintro _ ⟨t,rfl⟩; exact Or.inr (by simpa [g] using h)
    · exact ⟨g (-1),by simp [g,H],mem_range_self _⟩

lemma toothData (n : ℤ) :
    IsPreconnected (tooth n) ∧ tooth n ⊆ combᶜ ∧ (n:ℂ) ∈ tooth n ∧ ¬ IsBounded (tooth n) := by
  refine ⟨isPreconnected_Ici.image _ (by fun_prop),?_,⟨0,mem_Ici.mpr le_rfl,by simp⟩,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    simp [comb,show 0 ≤ t from ht]
  · intro b
    obtain ⟨R,h⟩ := b.exists_norm_le
    let t := |R|+1
    have e := h ((n:ℂ)+t*I) ⟨t,by unfold t; exact show 0 ≤ |R|+1 by positivity,rfl⟩
    have j := (abs_im_le_norm _).trans e
    simp [t,abs_of_nonneg (show 0 ≤ |R|+1 by positivity)] at j
    linarith [le_abs_self R]

theorem exercise_4_3_10 : Simply comb ∧
    (range (fun n : ℤ => connectedComponentIn combᶜ (n:ℂ))).Infinite ∧
    IsConnected (finPt '' comb)ᶜ := by
  have s : IsConnected (finPt '' comb)ᶜ := by
    refine ⟨⟨∞,infty_notMem_image_coe⟩,isPreconnected_of_forall ∞ ?_⟩
    intro x hx
    cases x using OnePoint.rec with
    | infty => exact ⟨{∞},singleton_subset_iff.mpr hx,rfl,rfl,isConnected_singleton.2⟩
    | coe z =>
      have h : z ∉ comb := fun t => hx (mem_image_of_mem _ t)
      simp only [comb,mem_setOf,not_or,not_lt,not_not] at h
      obtain ⟨n,e⟩ := h.2
      obtain ⟨c,m,_,b⟩ := toothData n
      have y : z ∈ tooth n := ⟨z.im,h.1,by dsimp only at e ⊢; rw [← ofReal_intCast,e,re_add_im]⟩
      have j : (∞ : RiemannSphere) ∈ closure (finPt '' tooth n) := by
        by_contra k
        have t := finiteToInfinity.eventually
          (isClosed_closure.isOpen_compl.eventually_mem k)
        exact b (t.mono fun w hw i => hw (subset_closure (mem_image_of_mem _ i)))
      refine ⟨insert ∞ (finPt '' tooth n),insert_subset infty_notMem_image_coe ?_,
        mem_insert _ _,mem_insert_of_mem _ (mem_image_of_mem _ y),
        (c.image finPt OnePoint.continuous_coe.continuousOn).subset_closure
          (subset_insert _ _) (insert_subset j subset_closure)⟩
      rintro _ ⟨w,hw,rfl⟩ ⟨v,hv,e'⟩
      exact m hw ((OnePoint.coe_injective e') ▸ hv)
  refine ⟨proposition_4_3_7 combDomain s,infinite_range_of_injective ?_,s⟩
  intro i j e
  have X := (toothData i).2.1 (toothData i).2.2.1
  have Y := (toothData j).2.1 (toothData j).2.2.1
  have T := mem_connectedComponentIn X
  change connectedComponentIn combᶜ (i:ℂ) = _ at e
  rw [e] at T
  have k := countableConstant isPreconnected_connectedComponentIn continuous_re.continuousOn
    (countable_range (fun n : ℤ => (n:ℝ)))
    (fun _ h => by
      have a := connectedComponentIn_subset _ _ h
      exact not_not.mp (fun n => a (Or.inr n))) T (mem_connectedComponentIn Y)
  simpa using k
abbrev InfiniteCombComplement := exercise_4_3_10

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04

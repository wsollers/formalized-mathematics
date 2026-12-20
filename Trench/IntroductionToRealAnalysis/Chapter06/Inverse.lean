import Trench.IntroductionToRealAnalysis.Chapter06.Estimates
import Lebl.BasicAnalysis2.Chapter08.Higher

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Function Filter Metric Matrix
open scoped Topology ContDiff
open Chapter05 (E)
variable {n : ℕ} {F G : E n → E n} {S T : Set (E n)} {a : E n}

abbrev p404_l59 := @Set.image
abbrev p406_l03 := @Set.InjOn

theorem p406_l11_counterexample (v : E n) (h : v ≠ 0) :
    Bijective (fun x => x+v) ∧ ∀ y : E n, y+v ≠ y := by
  refine ⟨⟨fun _ _ e => add_right_cancel e,fun y => ⟨y-v,sub_add_cancel _ _⟩⟩,?_⟩
  intro y e
  exact h (add_left_cancel (e.trans (add_zero y).symm))

theorem p406_l11_corrected (i : InjOn F S) :
    (∀ y ∈ F '' S, ∃! x, x ∈ S ∧ F x = y) ∧ InjOn (invFunOn F S) (F '' S) ∧
    LeftInvOn F (invFunOn F S) (F '' S) := by
  have l : LeftInvOn F (invFunOn F S) (F '' S) := by
    rintro _ ⟨x,hx,rfl⟩; rw [i.leftInvOn_invFunOn hx]
  refine ⟨?_,l.injOn,l⟩
  rintro _ ⟨x,m,rfl⟩
  exact ⟨x,⟨m,rfl⟩,fun _ p => i p.1 m p.2⟩

theorem p409_l40 (i : InjOn F S) : LeftInvOn (invFunOn F S) F S ∧
    RightInvOn (invFunOn F S) F (F '' S) ∧ invFunOn F S '' (F '' S) = S := by
  refine ⟨i.leftInvOn_invFunOn,?_,i.invFunOn_image Subset.rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [i.leftInvOn_invFunOn hx]

theorem exercise_6_3_1 {H : E n → E n} (g : LeftInvOn G F S) (h : LeftInvOn H F S) :
    EqOn G H (F '' S) := by
  rintro _ ⟨x,hx,rfl⟩; exact (g hx).trans (h hx).symm

def p410_l03 (F : E n → E n) (a : E n) := ∃ U ∈ 𝓝 a, InjOn F U

def definition_6_3_2 (F : E n → E n) (S : Set (E n)) :=
  IsOpen S ∧ InjOn F S ∧ ContDiffOn ℝ 1 F S ∧ ∀ x ∈ S, J F x ≠ 0
abbrev Regular {n : ℕ} := @definition_6_3_2 n

def p415_l05 (F : E n → E n) (S : Set (E n)) := ∃ U, S ⊆ U ∧ Regular F U

lemma asEquiv (d : DifferentiableAt ℝ F a) (j : J F a ≠ 0) :
    ∃ L : E n ≃L[ℝ] E n, HasFDerivAt F L.toContinuousLinearMap a := by
  obtain ⟨L,e⟩ := Lebl.BasicAnalysis2.Chapter08.opRegular (D F a) j
  refine ⟨L,?_⟩; rw [e]; exact error_iff.mp (p392_l73 d)

theorem p417_l46 (f : DifferentiableAt ℝ F a) (g : DifferentiableAt ℝ G (F a))
    (l : ∀ᶠ x in 𝓝 a, G (F x) = x) : D G (F a)*D F a = 1 := by
  have i : G ∘ F =ᶠ[𝓝 a] id := l
  apply act_inj
  rw [← (theorem_6_2_8 g f).2.1,p392_l03 (g.comp _ f),i.fderiv_eq,
    (hasFDerivAt_id _).fderiv,act_one]

lemma smoothInverse (r : Regular F S) (l : LeftInvOn G F S)
    {q : ℕ} (p : 0 < q) (h : ContDiffOn ℝ q F S) : ContDiffOn ℝ q G (F '' S) := by
  rintro _ ⟨x,hx,rfl⟩
  have c := h.contDiffAt (r.1.mem_nhds hx)
  have nz : (q : ℕ∞ω) ≠ 0 := by exact_mod_cast p.ne'
  obtain ⟨A,d⟩ := asEquiv (c.differentiableAt nz) (r.2.2.2 x hx)
  have e : ∀ᶠ y in 𝓝 x, G (F y) = y := (r.1.eventually_mem hx).mono fun _ hy => l hy
  exact ((c.to_localInverse d nz).congr_of_eventuallyEq
    ((c.hasStrictFDerivAt' d nz).localInverse_unique e)).contDiffWithinAt

theorem theorem_6_3_3 (r : Regular F S) (l : LeftInvOn G F S) :
    Regular G (F '' S) ∧ ∀ x ∈ S, D G (F x) = (D F x)⁻¹ := by
  obtain ⟨o,i,c,j⟩ := r
  have u : IsOpen (F '' S) := Lebl.BasicAnalysis2.Chapter08.corollary_8_5_2 o c
    (fun x hx => asEquiv ((c.contDiffAt (o.mem_nhds hx)).differentiableAt one_ne_zero)
      (j x hx)) o Subset.rfl
  have t : ContDiffOn ℝ 1 G (F '' S) := smoothInverse ⟨o,i,c,j⟩ l (q := 1) one_pos c
  have eq (x) (hx : x ∈ S) : D G (F x)*D F x = 1 :=
    p417_l46 ((c.contDiffAt (o.mem_nhds hx)).differentiableAt one_ne_zero)
      ((t.contDiffAt (u.mem_nhds (mem_image_of_mem F hx))).differentiableAt one_ne_zero)
      ((o.eventually_mem hx).mono fun _ hy => l hy)
  refine ⟨⟨u,?_,t,?_⟩,fun x hx => (Matrix.inv_eq_right_inv
    (mul_eq_one_comm.mp (eq x hx))).symm⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    rw [l hx,l hy] at e; rw [e]
  · rintro _ ⟨x,hx,rfl⟩
    exact (unit_det _).mp ((p380_l57 _).mpr ⟨_,eq x hx,mul_eq_one_comm.mp (eq x hx)⟩)

theorem exercise_6_3_11 (r : Regular F S) (l : LeftInvOn G F S)
    {q : ℕ} (p : 1 < q)
    (h : ∀ i, Lebl.BasicAnalysis2.Chapter08.definition_8_6_1 S q (fun x => F x i)) :
    ∀ i, Lebl.BasicAnalysis2.Chapter08.definition_8_6_1 (F '' S) q (fun y => G y i) := by
  have d : ContDiffOn ℝ q F S :=
    (contDiffOn_piLp 2).mpr fun i => (Lebl.BasicAnalysis2.Chapter08.p060_l51 r.1 q).mp (h i)
  have c := smoothInverse r l (by omega : 0 < q) d
  exact fun i => (Lebl.BasicAnalysis2.Chapter08.p060_l51 (theorem_6_3_3 r l).1.1 q).mpr
    ((contDiffOn_piLp 2).mp c i)

def p419_l32 (F G : E n → E n) (T : Set (E n)) :=
  ∃ S, Regular F S ∧ F '' S = T ∧ LeftInvOn G F S

theorem p419_l34 : (∃ G, p419_l32 F G T) ↔ ∃ S, Regular F S ∧ F '' S = T := by
  constructor
  · rintro ⟨_,S,r,e,_⟩; exact ⟨S,r,e⟩
  · rintro ⟨S,r,e⟩; exact ⟨_,S,r,e,r.2.1.leftInvOn_invFunOn⟩

theorem p419_l39 {U : Set (E n)} {H : E n → E n}
    (p : F '' S = T) (q : F '' U = T) (l : LeftInvOn G F S) (k : LeftInvOn H F U)
    (ne : S ≠ U) : ¬EqOn G H T := by
  have image {V : Set (E n)} {K : E n → E n} (e : F '' V = T)
      (w : LeftInvOn K F V) : K '' T = V := by
    rw [← e]; ext x
    constructor
    · rintro ⟨_,⟨y,m,rfl⟩,rfl⟩; rwa [w m]
    · intro m; exact ⟨_,mem_image_of_mem F m,w m⟩
  intro h
  apply ne
  exact (image p l).symm.trans ((Set.image_congr (fun _ m => h m)).trans (image q k))

def neighborhoodInverse (F : E n → E n) (a : E n) (S : Set (E n)) :=
  ∃ (N : Set (E n)) (G : E n → E n), a ∈ N ∧ N ⊆ S ∧ Regular F N ∧
    LeftInvOn G F N ∧ Regular G (F '' N) ∧ ∀ x ∈ N, D G (F x) = (D F x)⁻¹

theorem corollary_6_3_5 (o : IsOpen S) (h : a ∈ S) (c : ContDiffOn ℝ 1 F S)
    (j : J F a ≠ 0) : neighborhoodInverse F a S := by
  obtain ⟨L,d⟩ := asEquiv ((c.contDiffAt (o.mem_nhds h)).differentiableAt one_ne_zero) j
  obtain ⟨N,W,G,u,v,p,s,e,_,l,_,g,_⟩ :=
    Lebl.BasicAnalysis2.Chapter08.theorem_8_5_1 o h c L d
  subst W
  have r : Regular F N := by
    refine ⟨u,l.injOn,c.mono s,fun x hx => ?_⟩
    have b := p417_l46 ((c.contDiffAt (o.mem_nhds (s hx))).differentiableAt one_ne_zero)
      ((g.contDiffAt (v.mem_nhds (mem_image_of_mem F hx))).differentiableAt one_ne_zero)
      ((u.eventually_mem hx).mono fun _ hy => l hy)
    exact (unit_det _).mp ((p380_l57 _).mpr ⟨_,mul_eq_one_comm.mp b,b⟩)
  exact ⟨N,G,p,s,r,l,theorem_6_3_3 r l⟩

theorem theorem_6_3_4 (o : IsOpen S) (c : ContDiffOn ℝ 1 F S)
    (j : ∀ x ∈ S, J F x ≠ 0) (h : a ∈ S) : neighborhoodInverse F a S :=
  corollary_6_3_5 o h c (j a h)

theorem p417_l24 (r : Regular F S) (l : LeftInvOn G F S) (h : a ∈ S) :
    ∃ C > 0, ∀ᶠ u in 𝓝 (F a), ‖G u-a‖ ≤ C*‖u-F a‖ := by
  have t := (theorem_6_3_3 r l).1
  have d := (t.2.2.1.contDiffAt (t.1.mem_nhds (mem_image_of_mem F h))).differentiableAt one_ne_zero
  obtain ⟨δ,p,q⟩ := exercise_6_2_17 d one_pos
  refine ⟨‖act (D G (F a))‖+1,add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos,?_⟩
  filter_upwards [ball_mem_nhds (F a) p] with u hu
  simpa [l h] using q u (by rwa [mem_ball,dist_eq_norm] at hu)

theorem p418_l07 (r : Regular F S) (l : LeftInvOn G F S) (h : a ∈ S) :
    Approx G (F a) (D F a)⁻¹ := by
  obtain ⟨t,e⟩ := theorem_6_3_3 r l
  rw [← e a h]
  exact p392_l73 ((t.2.2.1.contDiffAt
    (t.1.mem_nhds (mem_image_of_mem F h))).differentiableAt one_ne_zero)

theorem p418_l46_corrected (r : Regular F S) (l : LeftInvOn G F S) (h : a ∈ S) :
    Tendsto (fun y => ‖G y-a‖⁻¹ • (y-F a-act (D F a) (G y-a))) (𝓝 (F a)) (𝓝 0) := by
  let H := fun x => ‖x-a‖⁻¹ • (F x-F a-act (D F a) (x-a))
  have t := (theorem_6_3_3 r l).1
  have k := t.1.mem_nhds (mem_image_of_mem F h)
  have e : ContinuousAt H a := by
    rw [← continuousWithinAt_univ,← continuousWithinAt_sdiff_self,← compl_eq_univ_sdiff,
      ContinuousWithinAt,show H a = 0 by simp [H]]
    exact p392_l73 ((r.2.2.1.contDiffAt (r.1.mem_nhds h)).differentiableAt one_ne_zero)
  have c : ContinuousAt (H ∘ G) (F a) :=
    (show ContinuousAt H (G (F a)) by rwa [l h]).comp
      (t.2.2.1.continuousOn.continuousAt k)
  have d := c.tendsto
  rw [Function.comp_apply,l h,show H a = 0 by simp [H]] at d
  apply d.congr'
  filter_upwards [k] with y m
  obtain ⟨x,hx,rfl⟩ := m
  simp [H,l hx]

theorem p418_l46_counterexample (x : ℝ) (p : 0 < x) :
    Tendsto (fun t : ℝ => t^2 / |t|) (𝓝 0) (𝓝 0) ∧ x^2 / |x| ≠ 0 := by
  have e : (fun t : ℝ => t^2 / |t|) = abs := by
    funext t
    by_cases h : t = 0
    · simp [h]
    rw [div_eq_iff (abs_ne_zero.mpr h),← sq,sq_abs]
  refine ⟨?_,by positivity⟩
  rw [e]; simpa using (continuous_abs.continuousAt (x := (0:ℝ))).tendsto

theorem exercise_6_3_18_corrected (f : DifferentiableAt ℝ F a) (g : DifferentiableAt ℝ G (F a))
    (l : ∀ᶠ x in 𝓝 a, G (F x) = x) : J F a * J G (F a) = 1 := by
  rw [mul_comm,J,p394_l40,p394_l40,← det_mul,p417_l46 f g l,det_one]

theorem p427_l89 (k : IsCompact T) (r : Regular F S) (s : T ⊆ S) :
    frontier (F '' T) ⊆ F '' frontier T := by
  have z := (k.image_of_continuousOn (r.2.2.1.continuousOn.mono s)).isClosed
  have t : Regular F (interior T) :=
    ⟨isOpen_interior,r.2.1.mono (interior_subset.trans s),r.2.2.1.mono
      (interior_subset.trans s),fun x h => r.2.2.2 x (s (interior_subset h))⟩
  have o := (theorem_6_3_3 t t.2.1.leftInvOn_invFunOn).1.1
  rw [frontier,z.closure_eq,frontier,k.isClosed.closure_eq]
  rintro _ ⟨⟨x,hx,rfl⟩,e⟩
  exact ⟨x,⟨hx,fun h => e (interior_maximal (image_mono interior_subset) o
    (mem_image_of_mem F h))⟩,rfl⟩

theorem exercise_6_3_23 (k : IsCompact T) (h : p415_l05 F T) :
    F '' frontier T = frontier (F '' T) := by
  obtain ⟨S,s,r⟩ := h
  let G := invFunOn F S
  have l : LeftInvOn G F S := r.2.1.leftInvOn_invFunOn
  have e : G '' (F '' T) = T := r.2.1.invFunOn_image s
  have b := p427_l89 (k.image_of_continuousOn (r.2.2.1.continuousOn.mono s))
    (theorem_6_3_3 r l).1 (image_mono s)
  rw [e] at b
  refine Subset.antisymm ?_ (p427_l89 k r s)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,rfl⟩ := b hx
  have m : y ∈ F '' T := by
    have z := (k.image_of_continuousOn (r.2.2.1.continuousOn.mono s)).isClosed
    exact z.frontier_subset hy
  rwa [(p409_l40 r.2.1).2.1 (image_mono s m)]

abbrev ImageOfARegion := @p404_l59 -- 404:59-80
abbrev InvertibilityOnTheDomain := @p406_l03 -- 406:3-5
abbrev TranslationHasNoFixedPoint := @p406_l11_counterexample -- 406:5-11
abbrev UniquePreimageAndInverseSymmetry := @p406_l11_corrected -- 406:5-22
abbrev InverseOfRestriction := @p409_l40 -- 409:40-50
abbrev InverseUniqueOnImage := @exercise_6_3_1 -- 424:7-8
abbrev LocallyInvertible := @p410_l03 -- 410:3-4
abbrev RegularOnOpenRegion := @definition_6_3_2 -- 415:3-5
abbrev RegularOnArbitraryRegion := @p415_l05 -- 415:3-5
abbrev DifferentiateLeftIdentity := @p417_l46 -- 417:46-418:6
abbrev InvertRegularMapOnItsWholeImage := @theorem_6_3_3 -- 415:64-419:30
abbrev HigherOrderRegularInverse := @exercise_6_3_11 -- 425:42-47
abbrev BranchOfInverseOnAnOpenImage := @p419_l32 -- 419:32-41
abbrev CriterionForBranchExistence := @p419_l34 -- 419:32-41
abbrev DistinctRestrictionsGiveDifferentBranches := @p419_l39 -- 419:38-40
abbrev InvertAtOneRegularPoint := @corollary_6_3_5 -- 423:7-12
abbrev LocalInverseTheorem := @theorem_6_3_4 -- 422:64-423:6
abbrev LocalInverseIncrementBound := @p417_l24 -- 417:24-45
abbrev InverseRemainderAtTheImagePoint := @p418_l07 -- 418:7-419:20
abbrev PullBackTheForwardRemainder := @p418_l46_corrected -- 418:39-419:15
abbrev QuadraticRemainderIsNotItsLimit := @p418_l46_counterexample -- 418:45-56
abbrev ReciprocalJacobiansAtCorrespondingPoints := @exercise_6_3_18_corrected -- 426:50-56
abbrev FrontierOfImageByCompactness := @p427_l89 -- 427:89-92
abbrev CompactFrontierTransport := @exercise_6_3_23 -- 427:88-92

end Trench.IntroductionToRealAnalysis.Chapter06

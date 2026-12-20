import Trench.IntroductionToRealAnalysis.Chapter06.Cuts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Function Filter Real Matrix
open scoped Topology
open Chapter05 (E ray)
open Lebl.BasicAnalysis2.Chapter08 (coord axis polarLength polarRepresentation
  normSquarePlane complexSquare)
variable {F G : E 2 → E 2} {T : Set (E 2)} {x : E 2}

lemma rightBranch (o : IsOpen T) (c : ContDiff ℝ 1 F) (d : ContDiffOn ℝ 1 G T)
    (l : ∀ y ∈ T, F (G y) = y) : p419_l32 F G T ∧
    ∀ y ∈ T, D G y = (D F (G y))⁻¹ := by
  have e (y) (m : y ∈ T) := p417_l46 ((d.contDiffAt (o.mem_nhds m)).differentiableAt one_ne_zero)
    (c.differentiable one_ne_zero (G y)) ((o.eventually_mem m).mono l)
  have r : Regular G T := by
    refine ⟨o,(show LeftInvOn F G T from fun _ h => l _ h).injOn,d,fun y m => ?_⟩
    exact (unit_det _).mp ((p380_l57 _).mpr ⟨_,mul_eq_one_comm.mp (e y m),e y m⟩)
  refine ⟨⟨G '' T,(theorem_6_3_3 r (G := F) (fun _ h => l _ h)).1,?_,?_⟩,fun y m =>
    (Matrix.inv_eq_right_inv (e y m)).symm⟩
  · ext y; constructor
    · rintro ⟨_,⟨v,m,rfl⟩,rfl⟩; rwa [l v m]
    · intro m; exact ⟨_,mem_image_of_mem G m,l y m⟩
  · rintro _ ⟨y,m,rfl⟩; rw [l y m]

theorem p420_l83_counterexample :
    (∃ G, ArgChart G ∅) ∧ ∀ G H : E 2 → E 2, EqOn G H ∅ := by
  have e : wedge 0 0 = ∅ := by ext z; simp [wedge]
  have a := wedgeChart (a := 0) (b := 0) (by linarith [pi_pos])
  rw [e,image_empty] at a
  exact ⟨⟨_,a⟩,fun _ _ _ h => h.elim⟩

theorem p420_l83_corrected (h : ArgChart G T) (m : x ∈ T) :
    ∃ H : ℤ → E 2 → E 2, Injective (fun j => H j x 1) ∧
      ∀ j, ArgChart (H j) T ∧ ∀ z ∈ T, D (H j) z = D G z := by
  let H := fun (j : ℤ) (z : E 2) => G z + (!₂[0,j*(2*π)] : E 2)
  obtain ⟨r,p⟩ := argProperties h
  refine ⟨H,?_,fun j => ?_⟩
  · intro j k e
    have t : (j:ℝ)*(2*π) = k*(2*π) := add_left_cancel (a := G x 1) e
    exact_mod_cast mul_right_cancel₀ two_pi_pos.ne' t
  have l (z) (hz : z ∈ T) : polar (H j z) = z := by
    refine Eq.trans ?_ (p z hz).1
    ext i; fin_cases i <;> simp [H,polar,sin_add_int_mul_two_pi,cos_add_int_mul_two_pi]
  have c : ContDiffOn ℝ 1 (H j) T := r.2.2.1.add contDiffOn_const
  have u : ArgChart (H j) T :=
    ⟨(rightBranch r.1 (Lebl.BasicAnalysis2.Chapter08.exercise_8_5_8_a 1) c l).1,
      fun z hz => by simpa [H] using h.2 z hz⟩
  exact ⟨u,fun _ hz => (valueOfDerivative (p420_l39 u hz)).trans
    (valueOfDerivative (p420_l39 h hz)).symm⟩

lemma squareSmooth : ContDiff ℝ 1 complexSquare := by
  rw [contDiff_piLp]; intro i; fin_cases i <;>
    simp [complexSquare,Lebl.BasicAnalysis2.Chapter08.plane] <;> fun_prop

lemma squareD (x : E 2) : D complexSquare x = !![2*x 0,-2*x 1;2*x 1,2*x 0] := by
  apply valueOfDerivative; apply byRows (squareSmooth.differentiable one_ne_zero x)
  intro i j; have r := ray x (axis j)
  change HasDerivAt (fun t : ℝ => complexSquare (x+t • axis j) i) _ 0
  fin_cases i
  · convert! ((r 0).pow 2).sub ((r 1).pow 2) using 1 <;>
      fin_cases j <;> norm_num [complexSquare,Lebl.BasicAnalysis2.Chapter08.plane,axis,EuclideanSpace.single_apply,Pi.sub_def,Pi.add_def,Pi.mul_def,Pi.pow_def] <;> ring!
  · convert! (((r 0).const_mul 2).mul (r 1)) using 1 <;>
      fin_cases j <;> norm_num [complexSquare,Lebl.BasicAnalysis2.Chapter08.plane,axis,EuclideanSpace.single_apply,Pi.sub_def,Pi.add_def,Pi.mul_def,Pi.pow_def] <;> ring!

theorem example_6_3_6_counterexample : J complexSquare !₂[1,0] ≠ 2 := by
  norm_num [J,p394_l40,squareD,det_fin_two]

theorem example_6_3_6_corrected :
    Regular (act !![1,-1;1,1]) univ ∧
    (∀ S : Set (E 2), S.Nonempty → ¬p415_l05 (act !![1,1;2,2]) S) ∧
    (∀ z, J complexSquare z = 4*‖z‖^2) ∧
    (∀ S, IsOpen S → InjOn complexSquare S → (0:E 2) ∉ S → Regular complexSquare S) ∧
    ∀ S, IsOpen S → InjOn spiral S → Regular spiral S := by
  have a (z) : J complexSquare z = 4*‖z‖^2 := by
    simp [J,p394_l40,squareD,det_fin_two,normSquarePlane]; ring
  refine ⟨⟨isOpen_univ,example_6_3_2.1.injective.injOn,(act _).contDiff.contDiffOn,
    fun z _ => by norm_num [J,p394_l40,example_6_2_3,det_fin_two]⟩,?_,a,?_,?_⟩
  · rintro S ⟨z,m⟩ ⟨U,s,r⟩
    exact r.2.2.2 z (s m) (by norm_num [J,p394_l40,example_6_2_3,det_fin_two])
  · intro S o i n; refine ⟨o,i,squareSmooth.contDiffOn,fun z m => ?_⟩
    rw [a]; have h := norm_pos_iff.mpr (show z ≠ 0 by rintro rfl; contradiction); positivity
  · intro S o i
    have c : ContDiff ℝ 1 spiral := by
      rw [contDiff_piLp]; intro j; fin_cases j <;> simp [spiral] <;> fun_prop
    exact ⟨o,i,c.contDiffOn,fun z _ => (p414_l63.1 z).2⟩

theorem p419_l40 :
    ∃ T : Set (E 2), ∃ G H : E 2 → E 2,
      p419_l32 complexSquare G T ∧ p419_l32 complexSquare H T ∧ ¬EqOn G H T := by
  let v := polar !₂[1,0]
  have r (w : E 2) : Regular complexSquare (half w) :=
    example_6_3_6_corrected.2.2.2.1 _ (half_open w) ((example_6_3_4 univ).2.2 w)
      (by simp [half])
  obtain ⟨a,b,l,k,_⟩ := exercise_6_3_7 (r := 1) (β := 0) one_pos
  refine ⟨_,_,_,⟨half v,r v,a,l⟩,⟨half (-v),r (-v),b,k⟩,p419_l39 a b l k ?_⟩
  intro e
  have m : v ∈ half v := by norm_num [v,half,polar]
  change half v = half (-v) at e
  rw [e] at m
  norm_num [v,half,polar] at m

theorem p411_l03 : p410_l03 complexSquare x ↔ x ≠ 0 := by
  constructor
  · rintro ⟨S,m,i⟩ rfl
    obtain ⟨r,p,k⟩ := Metric.mem_nhds_iff.mp m
    let z : E 2 := !₂[r/2,0]
    have n : ‖z‖ = r/2 := by
      have a := normSquarePlane z; simp [z] at a
      nlinarith [norm_nonneg z]
    have a := (example_6_3_4 S).2.1.mp i z
      (k (by simp [Metric.mem_ball,n]; linarith)) (k (by simp [Metric.mem_ball,n]; linarith))
    rw [a,norm_zero] at n; linarith
  · intro h
    refine ⟨half x,(half_open x).mem_nhds ?_,(example_6_3_4 univ).2.2 x⟩
    simp [half]; nlinarith [normSquarePlane x,norm_pos_iff.mpr h]

def halve (z : E 2) : E 2 := !₂[√(z 0),z 1/2]
def takeRoot (G : E 2 → E 2) := polar ∘ halve ∘ G
def rootMatrix (x : E 2) : Mat 2 2 :=
  !![x 0/(2*‖x‖^2),x 1/(2*‖x‖^2);-x 1/(2*‖x‖^2),x 0/(2*‖x‖^2)]

lemma halveSmooth (p : 0 < x 0) : ContDiffAt ℝ 1 halve x := by
  rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [halve] <;> fun_prop (disch := exact p.ne')

lemma rightRoot (h : ArgChart G T) (m : x ∈ T) : complexSquare (takeRoot G x) = x := by
  have e := ((argProperties h).2 _ m).1
  unfold takeRoot; simp only [Function.comp_apply,p411_l30,halve]
  refine Eq.trans (congrArg polar ?_) e
  exact samePair (sq_sqrt (h.2 _ m).le) (by simp; ring)

theorem example_6_3_8 (h : ArgChart G T) :
    p419_l32 complexSquare (takeRoot G) T ∧
    ∀ z ∈ T, D (takeRoot G) z = (D complexSquare (takeRoot G z))⁻¹ ∧
      D (takeRoot G) z = rootMatrix (takeRoot G z) := by
  have r := (argProperties h).1
  have c : ContDiffOn ℝ 1 (takeRoot G) T := by
    intro y m
    exact ((Lebl.BasicAnalysis2.Chapter08.exercise_8_5_8_a 1).contDiffAt.comp y
      ((halveSmooth (h.2 _ m)).comp y (r.2.2.1.contDiffAt (r.1.mem_nhds m)))).contDiffWithinAt
  obtain ⟨b,q⟩ := rightBranch r.1 squareSmooth c (fun _ m => rightRoot h m)
  refine ⟨b,fun z m => ⟨q z m,?_⟩⟩
  rw [q z m,squareD]
  have n : takeRoot G z ≠ 0 := by
    intro e; have t := rightRoot h m
    rw [e] at t
    apply norm_pos_iff.mp (((argProperties h).2 z m).2.2)
    rw [← t]; ext i; fin_cases i <;> simp [complexSquare,Lebl.BasicAnalysis2.Chapter08.plane]
  have p := norm_pos_iff.mpr n
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rootMatrix,mul_apply,Fin.sum_univ_two,one_apply] <;>
    field_simp <;> nlinarith [normSquarePlane (takeRoot G z)]

theorem p421_l46 {u v z : E 2} (p : z ≠ 0) (a : complexSquare u = z)
    (b : complexSquare v = z) : u = v ∨ u = -v := by
  obtain ⟨w,_,q⟩ := Lebl.BasicAnalysis2.Chapter08.example_8_5_4.2 _ p
  rcases (q u).mp a with e|e <;> rcases (q v).mp b with f|f <;> simp [e,f]

theorem p421_l47_counterexample :
    ∃ T : Set (E 2), ∃ G H, p419_l32 complexSquare G T ∧ p419_l32 complexSquare H T ∧
      ¬EqOn G H T ∧ ¬EqOn G (fun z => -H z) T := by
  let T := {z : E 2 | z 1 ≠ 0}
  let A := principal (2*π*(0 : ℤ))
  let S := {z : E 2 | ¬(0 ≤ z 0 ∧ z 1 = 0)}
  have a : ArgChart A S := (example_6_3_7 0 0).1
  let G := takeRoot A
  let H := fun z : E 2 => if 0 < z 1 then G z else -G z
  have o : IsOpen T := isOpen_ne_fun (coord 1).continuous continuous_const
  have sub : T ⊆ S := fun _ h e => h e.2
  have l (z) (m : z ∈ T) : complexSquare (G z) = z := rightRoot a (sub m)
  have c (z) (m : z ∈ T) : ContDiffAt ℝ 1 G z := by
    obtain ⟨U,r,e,w⟩ := (example_6_3_8 a).1
    have h := (theorem_6_3_3 r w).1
    exact h.2.2.1.contDiffAt (h.1.mem_nhds (by rw [e]; exact sub m))
  have d : ContDiffOn ℝ 1 H T := by
    intro z m
    apply ContDiffAt.contDiffWithinAt
    rcases lt_or_gt_of_ne (show z 1 ≠ 0 from m) with h|h
    · apply (c z m).neg.congr_of_eventuallyEq
      filter_upwards [(coord 1).continuous.continuousAt.eventually (gt_mem_nhds h)] with w hw
      exact if_neg (not_lt_of_ge (le_of_lt hw))
    · apply (c z m).congr_of_eventuallyEq
      filter_upwards [(coord 1).continuous.continuousAt.eventually (lt_mem_nhds h)] with w hw
      exact if_pos hw
  have k (z) (m : z ∈ T) : complexSquare (H z) = z := by
    unfold H; split <;> simp [(example_6_3_4 univ).1,l z m]
  have ne (z) (m : z ∈ T) : G z ≠ -G z := by
    intro e
    have u : G z = 0 := by
      ext i; have b := congrArg (fun v : E 2 => v i) e; simp at b ⊢; linarith
    have t := congrArg (fun v : E 2 => v 1) (l z m)
    exact m (by simpa [u,complexSquare,Lebl.BasicAnalysis2.Chapter08.plane] using t.symm)
  refine ⟨T,G,H,(rightBranch o squareSmooth
    (fun z m => (c z m).contDiffWithinAt) l).1,(rightBranch o squareSmooth d k).1,?_,?_⟩
  · intro e
    have m : (!₂[0,-1] : E 2) ∈ T := by norm_num [T]
    exact ne _ m (by simpa [H] using e m)
  · intro e
    have m : (!₂[0,1] : E 2) ∈ T := by norm_num [T]
    exact ne _ m (by simpa [H] using e m)

theorem p421_l47_corrected {H : E 2 → E 2} (c : IsPreconnected T)
    (g : p419_l32 complexSquare G T) (h : p419_l32 complexSquare H T) :
    EqOn G H T ∨ EqOn G (fun z => -H z) T := by
  have prop {V : E 2 → E 2} (b : p419_l32 complexSquare V T) :
      ContinuousOn V T ∧ ∀ z ∈ T, complexSquare (V z) = z ∧ z ≠ 0 := by
    obtain ⟨S,r,rfl,l⟩ := b
    refine ⟨(theorem_6_3_3 r l).1.2.2.1.continuousOn,?_⟩
    rintro _ ⟨v,m,rfl⟩
    rw [l m]
    refine ⟨rfl,fun e => ?_⟩
    have a : v ≠ 0 := by
      intro t; subst v
      exact r.2.2.2 0 m (by norm_num [J,p394_l40,squareD,det_fin_two])
    exact (Lebl.BasicAnalysis2.Chapter08.example_8_5_4.1 v a).1 e
  obtain ⟨cg,pg⟩ := prop g
  obtain ⟨ch,ph⟩ := prop h
  have t (y) (m : y ∈ T) := p421_l46 (pg y m).2 (pg y m).1 (ph y m).1
  by_cases b : EqOn G H T
  · exact Or.inl b
  right
  unfold EqOn at b
  push Not at b
  obtain ⟨u,mu,ne⟩ := b
  intro v mv
  rcases t v mv with d|d
  · have a := (t u mu).resolve_left ne
    let f := fun z => ‖G z+H z‖-‖G z-H z‖
    have k : ContinuousOn f T := (cg.add ch).norm.sub (cg.sub ch).norm
    obtain ⟨z,mz,e⟩ := c.intermediate_value mu mv k
      (show (0:ℝ) ∈ Icc (f u) (f v) from ⟨by simp [f,a],by simp [f,d]⟩)
    have n : H z ≠ 0 := by
      intro p
      have w := (ph z mz).1
      rw [p] at w
      exact (ph z mz).2 (by rw [← w]; ext i; fin_cases i <;>
        simp [complexSquare,Lebl.BasicAnalysis2.Chapter08.plane])
    have q : H z + H z ≠ 0 := by rw [← two_smul ℝ]; exact smul_ne_zero two_ne_zero n
    rcases t z mz with y|y
    · simp [f,y,q] at e
    · simp [f,y,sub_eq_add_neg] at e
      exfalso; exact q (neg_eq_zero.mp (by rw [neg_add]; exact e))
  · exact d

theorem p421_l65 (h : ArgChart G T) (m : x ∈ T) :
    let t := G x 1/2
    let r := √‖x‖
    D (takeRoot G) x = !![cos t/(2*r),sin t/(2*r);-sin t/(2*r),cos t/(2*r)] := by
  intro t r
  have b := ((argProperties h).2 x m).2
  have p : 0 < r := sqrt_pos.mpr b.2
  have e : takeRoot G x = polar !₂[r,t] := by simp [takeRoot,halve,r,t,b.1]
  have l : ‖takeRoot G x‖ = r := by rw [e]; exact (polarLength _).trans (abs_of_pos p)
  rw [((example_6_3_8 h).2 x m).2,rootMatrix,l,e]
  ext i j; fin_cases i <;> fin_cases j <;> simp [polar] <;> field_simp

theorem p422_l03 (h : ArgChart G T) (m : x ∈ T) :
    let r := √(G x 0); let t := G x 1/2
    let A := !![cos t,-r*sin t;sin t,r*cos t]
    let B := !![1/(2*r),0;0,1/2]
    HasFDerivAt (takeRoot G) (act (A*(B*angularMatrix x))) x ∧
      A*(B*angularMatrix x) = rootMatrix (takeRoot G x) := by
  intro r t A B
  have p := h.2 x m
  have d : HasFDerivAt halve (act B) (G x) := by
    apply byRows ((halveSmooth p).differentiableAt one_ne_zero)
    intro i j; have q := ray (G x) (axis j)
    change HasDerivAt (fun s : ℝ => halve (G x+s • axis j) i) _ 0
    fin_cases i
    · convert! (q 0).sqrt (by simpa using p.ne') using 1 <;>
        fin_cases j <;> norm_num [halve,axis,EuclideanSpace.single_apply,B,r]
    · convert! (q 1).div_const 2 using 1 <;>
        fin_cases j <;> norm_num [halve,axis,EuclideanSpace.single_apply,B,r]
  have f : HasFDerivAt (takeRoot G) (act (A*(B*angularMatrix x))) x := by
    rw [theorem_6_1_7_c,theorem_6_1_7_c]
    exact (exercise_6_2_14_a (halve (G x))).1.comp x (d.comp x (p420_l39 h m))
  exact ⟨f,(valueOfDerivative f).symm.trans ((example_6_3_8 h).2 x m).2⟩

theorem exercise_6_3_16 {r β : ℝ} (p : 0 < r) :
    let G := principal (β-π/2); let T := half (polar !₂[r,β])
    ArgChart G T ∧ p419_l32 complexSquare (takeRoot G) T ∧
    ∀ z ∈ T, G z 1 ∈ Ioo (β-π/2) (β+π/2) ∧
      D (takeRoot G) z = (D complexSquare (takeRoot G z))⁻¹ ∧
      HasFDerivAt (takeRoot G) (act (rootMatrix (takeRoot G z))) z := by
  intro G T
  have e : T = polar '' wedge (β-π/2) (β+π/2) := sectorHalf p
  have h : ArgChart G T := by rw [e]; exact wedgeChart (by linarith [pi_pos])
  refine ⟨h,(example_6_3_8 h).1,fun z m => ⟨?_,((example_6_3_8 h).2 z m).1,?_⟩⟩
  · rw [e] at m; obtain ⟨v,a,rfl⟩ := m
    have b : G (polar v) = v := (p408_l13 _).injOn.leftInvOn_invFunOn
      ⟨a.1,a.2.1.le,by linarith [a.2.2,pi_pos]⟩
    rw [b]; exact a.2
  · rw [← (p422_l03 h m).2]; exact (p422_l03 h m).1

theorem p426_l29 : half 0 = ∅ ∧ p419_l32 complexSquare (fun _ => 0) (half 0) := by
  have e : half 0 = ∅ := by ext z; simp [half]
  refine ⟨e,∅,⟨isOpen_empty,?_,squareSmooth.contDiffOn,?_⟩,by simp [e],?_⟩ <;>
    simp [InjOn,LeftInvOn]

abbrev OppositeRegularSquareRootBranches := @p419_l40 -- 419:40-41
abbrev NoDistinctChartsOnTheEmptySet := @p420_l83_counterexample -- 420:82-84
abbrev TranslatedChartsHaveTheSameDerivative := @p420_l83_corrected -- 420:82-84
abbrev SquareJacobianAtOne := @example_6_3_6_counterexample -- 415:35-47
abbrev FourRegularityTests := @example_6_3_6_corrected -- 415:6-63
abbrev LocalSquareInjectionExactlyOffOrigin := @p411_l03 -- 411:3-11
abbrev SquareRootOnAnyArgumentChart := @example_6_3_8 -- 421:23-83
abbrev PointwiseSignAmbiguity := @p421_l46 -- 421:46-47
abbrev IndependentRootChoicesAboveAndBelow := @p421_l47_counterexample -- 421:46-47
abbrev OneRootSignOnEachConnectedDomain := @p421_l47_corrected -- 421:46-47
abbrev TrigonometricRootEntriesOnTheChosenSheet := @p421_l65 -- 421:65-83
abbrev DirectChainRuleThroughHalfRadiusAndAngle := @p422_l03 -- 422:3-4
abbrev HalfPlaneRootByTwoDifferentiations := @exercise_6_3_16 -- 426:20-36
abbrev EmptyHalfPlaneAtZeroNormal := @p426_l29 -- 426:29-34

end Trench.IntroductionToRealAnalysis.Chapter06

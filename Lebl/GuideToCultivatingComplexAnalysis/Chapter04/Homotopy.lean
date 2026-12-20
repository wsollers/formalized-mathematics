import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Arguments

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Filter Chapter01 Chapter02 Chapter03
open scoped Real
open scoped Topology
variable {U V : Set ℂ} {a b : ℝ} {p : ℂ} {f : ℂ → ℂ} {γ η : ℝ → ℂ}

abbrev startAt (l : a ≤ b) : Icc a b := ⟨a,left_mem_Icc.mpr l⟩
abbrev stopAt (l : a ≤ b) : Icc a b := ⟨b,right_mem_Icc.mpr l⟩
def LoopIn (U : Set ℂ) (l : a ≤ b) (g : C(Icc a b,ℂ)) :=
  g (startAt l) = g (stopAt l) ∧ ∀ t, g t ∈ U
def definition_4_5_1 (U : Set ℂ) (l : a ≤ b) (g h : C(Icc a b,ℂ)) :=
  ContinuousMap.HomotopicWith g h (LoopIn U l)
abbrev FreeHomotopy {a b : ℝ} := @definition_4_5_1 a b
def onInterval (c : ContinuousOn γ (Icc a b)) : C(Icc a b,ℂ) :=
  ⟨_,continuousOn_iff_continuous_restrict.mp c⟩

theorem exercise_4_5_1 (U : Set ℂ) (l : a ≤ b) :
    Equivalence (fun g h : {g // LoopIn U l g} => FreeHomotopy U l g.val h.val) :=
  ⟨fun g => ContinuousMap.HomotopicWith.refl _ g.property,
    fun h => ContinuousMap.HomotopicWith.symm h,fun h k => ContinuousMap.HomotopicWith.trans h k⟩
abbrev FreeHomotopyEquivalence := @exercise_4_5_1

lemma contraction {l : a ≤ b} {g : C(Icc a b,ℂ)} (k : LoopIn U l g)
    (s : StarConvex ℝ p U) : FreeHomotopy U l g (.const _ p) := by
  refine ⟨{ toFun := fun x => (x.1:ℝ) • p + (1-(x.1:ℝ)) • g x.2
            continuous_toFun := by fun_prop
            map_zero_left := by simp
            map_one_left := by simp
            prop' := ?_ }⟩
  intro t
  exact ⟨by simp [k.1],fun x => s (k.2 x) t.property.1 (sub_nonneg.mpr t.property.2)
    (by ring)⟩

theorem example_4_5_2 {l : a ≤ b} {g : C(Icc a b,ℂ)} (k : LoopIn (ball 0 1) l g) :
    FreeHomotopy (ball 0 1) l g (.const _ 0) :=
  contraction k ((convex_ball _ _).starConvex (mem_ball_self one_pos))
abbrev RadialContraction := @example_4_5_2

def logChange (l : a ≤ b) (p : ℂ) (g : C(Icc a b,ℂ)) (v : ℂ) :=
  ∃ G : C(Icc a b,ℂ), (∀ x, exp (G x) = g x-p) ∧ G (stopAt l) - G (startAt l) = v

lemma uniqueChange {l : a ≤ b} {g : C(Icc a b,ℂ)} {v w : ℂ}
    (k : logChange l p g v) (j : logChange l p g w) : v = w := by
  letI := (convex_Icc a b).contractibleSpace (nonempty_Icc.mpr l)
  obtain ⟨A,i,rfl⟩ := k
  obtain ⟨B,t,rfl⟩ := j
  have h := differenceConstant isPreconnected_univ A.continuous.continuousOn
    B.continuous.continuousOn (fun x _ => (i x).trans (t x).symm)
    (mem_univ (stopAt l)) (mem_univ (startAt l))
  linear_combination h

lemma transportChange {l : a ≤ b} {g h : C(Icc a b,ℂ)} {v w : ℂ}
    (H : FreeHomotopy U l g h) (n : p ∉ U) (i : logChange l p g v) (j : logChange l p h w) :
    v = w := by
  letI := (convex_Icc a b).contractibleSpace (nonempty_Icc.mpr l)
  letI := (convex_Icc a b).locallyPathConnectedSpace
  letI : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace (nonempty_Icc.mpr zero_le_one)
  letI := ((convex_Icc (0:ℝ) 1).prod (convex_Icc a b)).locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace (unitInterval × Icc a b) :=
    (Homeomorph.Set.prod (Icc (0:ℝ) 1) (Icc a b)).isQuotientMap.locallyPathConnectedSpace
  obtain ⟨H⟩ := H
  let Q : C(unitInterval × Icc a b,ℂ) := ⟨fun x => H x - p,H.continuous.sub continuous_const⟩
  have m (x : unitInterval × Icc a b) : Q x ≠ 0 :=
    sub_ne_zero.mpr (ne_of_mem_of_not_mem ((H.prop' x.1).2 x.2) n)
  obtain ⟨F,⟨_,e⟩,_⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts Q
    (a₀ := (0,startAt l)) (exp_log (m _)) m
  have eq (s : unitInterval) (x : Icc a b) : exp (F (s,x)) = H (s,x) - p := congrFun e _
  let A := fun s : unitInterval => F (s,stopAt l)
  let B := fun s : unitInterval => F (s,startAt l)
  have d := differenceConstant isPreconnected_univ
    (show ContinuousOn A univ by unfold A; fun_prop)
    (show ContinuousOn B univ by unfold B; fun_prop) (fun s _ => by
      have u : H (s,startAt l) = H (s,stopAt l) := (H.prop' s).1
      unfold A B; rw [eq,eq,u]) (mem_univ 0) (mem_univ 1)
  refine (uniqueChange i (v := v) (w := A 0-B 0) ?_).trans (d.trans
    (uniqueChange (v := A 1-B 1) ?_ j))
  · exact ⟨⟨fun x => F (0,x),by fun_prop⟩,fun x => by simpa using eq 0 x,rfl⟩
  · exact ⟨⟨fun x => F (1,x),by fun_prop⟩,fun x => by simpa using eq 1 x,rfl⟩

theorem proposition_4_5_6 (l : a ≤ b) (c : ContinuousOn γ (Icc a b))
    (d : ContinuousOn η (Icc a b)) (H : FreeHomotopy U l (onInterval c) (onInterval d))
    (n : p ∉ U) {θ φ : ℝ → ℝ} (i : liftArg γ p a b θ) (j : liftArg η p a b φ) :
    AngleIndex θ a b = AngleIndex φ a b := by
  have A := i.complex c
  have B := j.complex d
  have w := transportChange H n
    ⟨onInterval A.1,fun t => A.2 t t.property,rfl⟩
    ⟨onInterval B.1,fun t => B.2 t t.property,rfl⟩
  change logPath γ p θ b - logPath γ p θ a = logPath η p φ b - logPath η p φ a at w
  have e := congrArg Complex.im w
  simp [logPath] at e
  unfold AngleIndex definition_4_5_4
  rw [e]
abbrev HomotopyPreservesIndex := @proposition_4_5_6

lemma regularChange (l : a ≤ b) (k : RegularPath γ a b)
    (n : p ∉ γ '' Icc a b) :
    logChange l p (onInterval (p052_l28 k)) (Line γ a b (poleAt p)) := by
  obtain ⟨F,h,_⟩ := p093_l32 l (p052_l28 k) n (exp_log
    (sub_ne_zero.mpr (ne_of_mem_of_not_mem (mem_image_of_mem γ (left_mem_Icc.mpr l)) n)))
  exact ⟨onInterval h.1,fun t => h.2 t t.property,(p095_l03 k n h).symm⟩

def singleTrack (t : Track U) : List (ℤ × Track U) := [(1,t)]
lemma singleCycle {t : Track U} (c : t.closed) : Cycle (singleTrack t) :=
  ⟨_,fun _ _ => rfl,fun w hw => by simp [singleTrack] at hw; subst w; exact c⟩
lemma singleRun (t : Track U) (f : ℂ → ℂ) : Along (singleTrack t) f = t.run f := by
  simp [singleTrack,Along,p058_l90]

theorem p111_l75 (k : ClosedPath γ a b) (j : ClosedPath η a b)
    (H : FreeHomotopy U k.1.lt.le (onInterval (p052_l28 k.1)) (onInterval (p052_l28 j.1)))
    (u : MapsTo γ (Icc a b) U) (v : MapsTo η (Icc a b) U) :
    Homologous (singleTrack ⟨a,b,γ,k.1,u⟩) (singleTrack ⟨a,b,η,j.1,v⟩) U := by
  intro z hz
  simp only [Winding,definition_4_1_1,singleRun,Track.run]
  rw [transportChange H hz (regularChange _ k.1 (fun h => hz (u.image_subset h)))
    (regularChange _ j.1 (fun h => hz (v.image_subset h)))]
abbrev HomotopyImpliesHomology := @p111_l75

theorem corollary_4_5_7 (o : IsOpen U) (d : Holomorphic f U)
    (k : ClosedPath γ a b) (j : ClosedPath η a b)
    (H : FreeHomotopy U k.1.lt.le (onInterval (p052_l28 k.1)) (onInterval (p052_l28 j.1))) :
    Line γ a b f = Line η a b f := by
  have u : MapsTo γ (Icc a b) U := fun t ht => by
    have h := (H.some.prop' 0).2 ⟨t,ht⟩
    simpa [onInterval] using h
  have v : MapsTo η (Icc a b) U := fun t ht => by
    have h := (H.some.prop' 1).2 ⟨t,ht⟩
    simpa [onInterval] using h
  have e := corollary_4_2_5 o d (A := singleTrack ⟨a,b,γ,k.1,u⟩)
    (B := singleTrack ⟨a,b,η,j.1,v⟩) (singleCycle k.2) (singleCycle j.2)
    (traceSubset _) (traceSubset _) (p111_l75 k j H u v)
  simpa only [singleRun,Track.run] using e
abbrev HomotopicIntegrals := @corollary_4_5_7

theorem p112_l18 (p : ℂ) (a b : ℝ) (f : ℂ → ℂ) : Line (fun _ => p) a b f = 0 := by
  simp [Line,definition_3_1_3]
abbrev ConstantCurveIntegral := p112_l18

theorem theorem_4_5_8 (o : IsOpen U) (d : Holomorphic f U) (k : ClosedPath γ a b)
    (H : FreeHomotopy U k.1.lt.le (onInterval (p052_l28 k.1)) (.const _ p)) :
    Line γ a b f = 0 := by
  have u : MapsTo γ (Icc a b) U := fun t ht => by
    have h := (H.some.prop' 0).2 ⟨t,ht⟩
    simpa [onInterval] using h
  let T : Track U := ⟨a,b,γ,k.1,u⟩
  have n : NullIn (singleTrack T) U := by
    intro z hz
    have v : p ∈ U := by simpa using (H.some.prop' 1).2 (startAt k.1.lt.le)
    have e := transportChange H hz (regularChange _ k.1 (fun h => hz (u.image_subset h)))
      (w := 0) ⟨.const _ (log (p-z)),fun _ => exp_log
        (sub_ne_zero.mpr (ne_of_mem_of_not_mem v hz)),sub_self _⟩
    rw [Winding,definition_4_1_1,singleRun]
    exact mul_eq_zero_of_right _ e
  simpa only [T,singleRun,Track.run] using theorem_4_2_3 o d
    (singleCycle (t := T) k.2) (traceSubset _) n
abbrev NullHomotopyCauchy := @theorem_4_5_8

def definition_4_5_9 (U : Set ℂ) :=
  PlaneDomain U ∧ ∀ {a b : ℝ} (l : a ≤ b) (g : C(Icc a b,ℂ)), LoopIn U l g →
    ∃ p ∈ U, FreeHomotopy U l g (.const _ p)
abbrev ContractsLoops := definition_4_5_9

theorem theorem_4_5_12 (h : ContractsLoops U) (d : Holomorphic f U)
    (k : ClosedPath γ a b) (u : MapsTo γ (Icc a b) U) : Line γ a b f = 0 := by
  obtain ⟨_,_,H⟩ := h.2 k.1.lt.le (onInterval (p052_l28 k.1)) ⟨k.2,fun t => u t.property⟩
  exact theorem_4_5_8 h.1.1 d k H
abbrev ContractingDomainCauchy := @theorem_4_5_12

theorem proposition_4_5_10 (h : ContractsLoops U) : Simply U := by
  apply (proposition_4_3_6 h.1).2.2.2.1.mpr
  intro f d A a
  obtain ⟨B,e,j⟩ := a
  rw [e _ (((p027_l15 h.1.1).mp d).continuousOn)]
  unfold Along p058_l90
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  rw [Track.run,theorem_4_5_12 h d ⟨w.2.path,j w hw⟩ w.2.inside,mul_zero]
abbrev ContractsImpliesSimply := @proposition_4_5_10

theorem exercise_4_5_5 (o : IsOpen U) (s : StarLike U) : ContractsLoops U := by
  refine ⟨⟨o,exercise_3_2_15 s⟩,?_⟩
  obtain ⟨p,hp,k⟩ := s
  exact fun _ _ h => ⟨p,hp,contraction h k⟩
abbrev StarContraction := @exercise_4_5_5

theorem example_4_5_11 : ContractsLoops univ ∧ ContractsLoops (ball 0 1) ∧
    ContractsLoops UpperPlane := by
  refine ⟨exercise_4_5_5 isOpen_univ ⟨0,trivial,convex_univ.starConvex trivial⟩,
    exercise_4_5_5 isOpen_ball ⟨0,mem_ball_self one_pos,
      (convex_ball _ _).starConvex (mem_ball_self one_pos)⟩,
    exercise_4_5_5 p099_l31.2.2.1.1 ⟨I,by simp [UpperPlane,p011_l63],?_⟩⟩
  intro z hz s t hs ht e
  change 0 < z.im at hz
  simp only [UpperPlane,p011_l63,mem_setOf,real_smul,add_im,mul_im,ofReal_re,ofReal_im,
    I_im,zero_mul,add_zero,mul_one]
  rcases hs.eq_or_lt with h|h
  · nlinarith
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg ht hz.le)
abbrev StandardContractions := example_4_5_11

theorem p103_l20 :
    Topology.IsOpenEmbedding finPt ∧ Topology.IsOpenEmbedding (Reciprocal ∘ finPt) ∧
    ContractsLoops univ ∧
    range finPt ∩ range (Reciprocal ∘ finPt) = finPt '' Punctured ∧
    PlaneDomain Punctured ∧ ¬ ContractsLoops Punctured := by
  have h : Topology.IsOpenEmbedding finPt := OnePoint.isOpenEmbedding_coe
  refine ⟨h,reciprocalHomeo.isOpenEmbedding.comp h,example_4_5_11.1,?_,?_,
    fun c => exercise_4_3_1_b (proposition_4_5_10 c)⟩
  · ext z
    constructor
    · rintro ⟨⟨x,rfl⟩,⟨y,e⟩⟩
      refine ⟨x,?_,rfl⟩
      intro i
      change x = 0 at i
      subst x
      have j := congrArg Reciprocal e
      rw [Function.comp_apply,recipTwice _,recipZero] at j
      exact OnePoint.coe_ne_infty y j
    · rintro ⟨x,hx,rfl⟩
      exact ⟨mem_range_self _,x⁻¹,by rw [Function.comp_apply,recipFin (inv_ne_zero
        (show x ≠ 0 from hx)),inv_inv]⟩
  · have c := outerConnected 0 (le_refl 0)
    rw [closedBall_zero] at c
    exact ⟨isClosed_singleton.isOpen_compl,⟨⟨1,one_ne_zero⟩,c⟩⟩
abbrev SphericalChartIntersection := p103_l20

lemma transportContraction (h : ContractsLoops U) (o : PlaneDomain V) (e : U ≃ₜ V) :
    ContractsLoops V := by
  refine ⟨o,?_⟩
  intro a b l g k
  let G : C(Icc a b,ℂ) := ⟨fun t => (e.symm ⟨g t,k.2 t⟩).val,by fun_prop⟩
  have j : LoopIn U l G := ⟨by
    exact congrArg (fun y : V => (e.symm y).val) (Subtype.ext k.1),fun t => (e.symm _).property⟩
  obtain ⟨q,m,⟨H⟩⟩ := h.2 l G j
  let T : unitInterval × Icc a b → U := fun x => ⟨H x,(H.prop' x.1).2 x.2⟩
  have t : Continuous T := H.continuous.subtype_mk _
  refine ⟨_,(e ⟨q,m⟩).property,⟨{
    toFun := fun x => (e (T x)).val
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩⟩
  · intro x
    rw [show T (0,x) = e.symm ⟨g x,k.2 x⟩ from Subtype.ext (H.apply_zero x),e.apply_symm_apply]
  · intro x
    rw [show T (1,x) = ⟨q,m⟩ from Subtype.ext (H.apply_one x)]; rfl
  · intro s
    exact ⟨congrArg (fun y => (e y).val) (Subtype.ext (H.prop' s).1),fun _ => (e _).property⟩

theorem exercise_4_5_6 (u : PlaneDomain U) (v : PlaneDomain V) (e : U ≃ₜ V) :
    ContractsLoops U ↔ ContractsLoops V :=
  ⟨fun h => transportContraction h v e,fun h => transportContraction h u e.symm⟩
abbrev HomeomorphicContractions := @exercise_4_5_6

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04

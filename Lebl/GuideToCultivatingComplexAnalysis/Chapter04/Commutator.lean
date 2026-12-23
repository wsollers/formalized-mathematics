import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Homotopy

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Filter Chapter01 Chapter02 Chapter03
open scoped Real Topology

namespace Commutator
def base : Set ℂ := ({-1,1} : Set ℂ)ᶜ
def upstairs : Set ℂ := {z | z ≠ 0 ∧ z ≠ 2 ∧ z ≠ -2}

variable {a b : ℝ}

def project (z : ℂ) := z ^ 2 / 2 - 1

lemma projectMem {z : ℂ} (hz : z ∈ upstairs) : project z ∈ base := by
  have sq : z ^ 2 ≠ (2 : ℂ)^2 := mt sq_eq_sq_iff_eq_or_eq_neg.mp (not_or.mpr hz.2)
  simp only [base,mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or,project]
  constructor
  · intro e; apply pow_ne_zero 2 hz.1; linear_combination 2 * e
  intro e; apply sq; linear_combination 2 * e

private lemma sameRoot {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f g : X → ℂ) (cf : Continuous f) (cg : Continuous g)
    (x : X) (atStart : f x = g x)
    (sq : ∀ y, f y ^ 2 = g y ^ 2) (nz : ∀ y, f y ^ 2 ≠ 0) : ∀ y, f y = g y := by
  let q : C(X,ℂ) := ⟨fun y => f y ^ 2,cf.pow 2⟩
  have unique := (isCoveringMapOn_npow (𝕜 := ℂ) 2 (by norm_num)).existsUnique_continuousMap_lifts
    q (a₀ := x) (e₀ := f x) rfl nz
  have eq := unique.unique (y₁ := (⟨f,cf⟩ : C(X,ℂ))) (y₂ := (⟨g,cg⟩ : C(X,ℂ)))
    ⟨rfl,rfl⟩ ⟨atStart.symm,funext fun y => (sq y).symm⟩
  exact fun y => DFunLike.congr_fun eq y

-- Lift the entire deformation. Uniqueness first identifies the bottom edge,
-- then matches the two sides, and finally makes the top edge constant.
lemma liftContraction (l : a ≤ b) (g : C(Icc a b,ℂ)) (closed : g (startAt l) = g (stopAt l))
    (p : ℂ) (H : FreeHomotopy base l
      (⟨fun t => project (g t),by unfold project; fun_prop⟩) (.const _ p)) :
    ∃ q, FreeHomotopy upstairs l g (.const _ q) := by
  letI := (convex_Icc a b).contractibleSpace (nonempty_Icc.mpr l)
  letI := (convex_Icc a b).locallyPathConnectedSpace
  letI : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace (nonempty_Icc.mpr zero_le_one)
  letI := ((convex_Icc (0:ℝ) 1).prod (convex_Icc a b)).locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace (unitInterval × Icc a b) :=
    (Homeomorph.Set.prod (Icc (0:ℝ) 1) (Icc a b)).isQuotientMap.locallyPathConnectedSpace
  obtain ⟨H⟩ := H
  let Q : C(unitInterval × Icc a b,ℂ) := ⟨fun x => 2 * (H x + 1),by fun_prop⟩
  have away (x : unitInterval × Icc a b) : H x ≠ -1 ∧ H x ≠ 1 := by
    have h : H x ∈ base := (H.prop' x.1).2 x.2
    simpa [base] using h
  have nonzero (x) : Q x ≠ 0 := by
    change 2 * (H x + 1) ≠ 0
    exact mul_ne_zero (by norm_num) (mt eq_neg_of_add_eq_zero_left (away x).1)
  have bottom (x : Icc a b) : Q (0,x) = g x ^ 2 := by
    change 2 * (H (0,x) + 1) = _
    rw [show H (0,x) = project (g x) from H.map_zero_left x]
    unfold project; ring
  have top (x : Icc a b) : Q (1,x) = 2 * (p + 1) := by
    change 2 * (H (1,x) + 1) = _
    rw [show H (1,x) = p from H.map_one_left x]
  obtain ⟨F,⟨start,square⟩,_⟩ :=
    (isCoveringMapOn_npow (𝕜 := ℂ) 2 (by norm_num)).existsUnique_continuousMap_lifts
      Q (a₀ := (0,startAt l)) (e₀ := g (startAt l)) (bottom _).symm nonzero
  have sq (s t) : F (s,t) ^ 2 = Q (s,t) := congrFun square _
  have nz (s t) : F (s,t) ^ 2 ≠ 0 := (sq s t).trans_ne (nonzero _)
  have initial := sameRoot (fun t => F (0,t)) g (by fun_prop) g.continuous (startAt l) start
    (fun t => (sq 0 t).trans (bottom t)) (nz 0)
  letI : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  have seam := sameRoot (fun s => F (s,startAt l)) (fun s => F (s,stopAt l))
    (by fun_prop) (by fun_prop) 0 (by rw [initial,initial,closed]) (by
      intro s
      have edge : H (s,startAt l) = H (s,stopAt l) := (H.prop' s).1
      rw [sq,sq]; simp [Q,edge]) (fun s => nz s _)
  have finish := sameRoot (fun t => F (1,t)) (fun _ => F (1,startAt l))
    (by fun_prop) continuous_const (startAt l) rfl (by intro t; rw [sq,sq,top,top]) (nz 1)
  refine ⟨F (1,startAt l),⟨{ toFun := F
                             continuous_toFun := F.continuous
                             map_zero_left := initial
                             map_one_left := finish
                             prop' := ?_ }⟩⟩
  intro s
  refine ⟨seam s,fun t => ?_⟩
  have value : F (s,t) ^ 2 = 2 * (H (s,t) + 1) := sq s t
  have avoid : F (s,t) ^ 2 ≠ (2:ℂ)^2 := by
    intro h; apply (away (s,t)).2; linear_combination (h - value) / 2
  change F (s,t) ∈ upstairs
  exact ⟨fun h => nz s t (by rw [h]; norm_num),not_or.mp (mt sq_eq_sq_iff_eq_or_eq_neg.mpr avoid)⟩

lemma leftCircle : sphere (-2 : ℂ) 1 ⊆ upstairs := by
  intro z hz
  rw [mem_sphere,dist_eq_norm] at hz
  refine ⟨?_,?_,?_⟩ <;> intro e <;> subst z <;> norm_num [show (2:ℂ) - -2 = 4 by norm_num] at hz

lemma complementary : (2 : ℂ) ∉ closedBall (-2 : ℂ) 1 := by
  norm_num [mem_closedBall,dist_eq_norm,show (2:ℂ) - -2 = 4 by norm_num]

def loop : Track upstairs := circleTrack one_pos leftCircle

def reflection (T : Track upstairs) : Track upstairs where
  start := T.start
  stop := T.stop
  curve := fun t => -T.curve t
  path := by
    have negHolo : Holomorphic (fun z => -z) univ := fun z _ => (hasDerivAt_neg z).differentiableAt
    exact (proposition_3_1_7 T.path isOpen_univ isOpen_univ (mapsTo_univ _ _) negHolo
      (by rw [deriv_neg']; exact continuousOn_const) (mapsTo_univ _ _)
      (continuousOn_const (c := (0:ℂ)))).2.2.2 (by simp)
  inside := by
    intro t ht
    obtain ⟨n,l,r⟩ := T.inside ht
    exact ⟨neg_ne_zero.mpr n, fun e => r (neg_eq_iff_eq_neg.mp e),
      fun e => l (neg_injective e)⟩

lemma reflectedRun (T : Track upstairs) {f g : ℂ → ℂ} (relation : ∀ z, f (-z) = -g z) :
    (reflection T).run f = T.run g := by
  simp only [reflection,Track.run,Line,definition_3_1_3,relation,deriv.fun_neg,neg_mul_neg]

-- The semicircle changes sheets. Its projection makes one full turn about -1.
def bridge : Track upstairs where
  start := 0
  stop := π
  curve := circleMap 0 1
  path := ((p056_l47 0 one_pos).1.1.1).sub le_rfl Real.pi_pos (by linarith [Real.pi_pos])
  inside := by
    intro t _
    have hz := circleMap_mem_sphere (0:ℂ) (show (0:ℝ) ≤ 1 from zero_le_one) t
    rw [mem_sphere,dist_zero_right] at hz
    refine ⟨?_,?_,?_⟩ <;> intro e <;> rw [e] at hz <;> norm_num at hz

lemma fourPieces : ∃ T : Track upstairs, T.closed ∧ T.run (poleAt (-2)) ≠ 0 ∧
    ∀ f : ℂ → ℂ, ContinuousOn f upstairs → (∀ z, f (-z) = -f z) → T.run f = 0 := by
  have first : bridge.curve bridge.start = 1 := by simp [bridge,circleMap_zero]
  have last : bridge.curve bridge.stop = -1 := by simp [bridge,circleMap_zero,exp_pi_mul_I]
  have enter : loop.curve loop.start = -1 := by norm_num [loop,circleTrack,circleMap]
  have leave : loop.curve loop.stop = -1 := ((p056_l47 (-2) one_pos).1.1.2).symm.trans enter
  have across : Linked upstairs 1 (-1) [(1,bridge)] := by
    simpa only [first,last] using Linked.single bridge
  have around : Linked upstairs (-1) (-1) [(1,loop)] := by
    simpa only [enter,leave] using Linked.single loop
  have back : Linked upstairs (-1) 1 [(1,bridge.back)] := by
    simpa only [Track.back,neg_neg,first,last] using Linked.single bridge.back
  have reverse : Linked upstairs 1 1 [(1,(reflection loop).back)] := by
    have r : (reflection loop).back.curve (reflection loop).back.start = 1 := by
      simp [Track.back,reflection,leave]
    have s : (reflection loop).back.curve (reflection loop).back.stop = 1 := by
      simp [Track.back,reflection,enter]
    simpa only [r,s] using Linked.single (reflection loop).back
  obtain ⟨T,start,finish,equal⟩ := p059_l45 (((across.append around).append back).append reverse)
  have run (f : ℂ → ℂ) (cf : ContinuousOn f upstairs) :
      T.run f = loop.run f - (reflection loop).run f := by
    have e := (equal f cf).symm
    simp only [List.cons_append,List.nil_append,Along,p058_l90,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Int.cast_one,one_mul,(p060_l44 bridge f).1,
      (p060_l44 (reflection loop) f).1,add_zero] at e
    rw [e]; ring
  refine ⟨T,start.trans finish.symm,?_,?_⟩
  · have inner : τ⁻¹ * loop.run (poleAt (-2)) = 1 := by
      simpa [Winding,definition_4_1_1,roundChain,loop,Along,p058_l90] using
        (exercise_4_1_6 one_pos leftCircle).1 (mem_ball_self one_pos)
    have outer : τ⁻¹ * loop.run (poleAt 2) = 0 := by
      simpa [Winding,definition_4_1_1,roundChain,loop,Along,p058_l90] using
        (exercise_4_1_6 one_pos leftCircle).2 complementary
    rw [run _ (poleContinuous (by simp [upstairs])),
      reflectedRun loop (g := poleAt 2) (by intro z; unfold poleAt; rw [show -z - -2 = -(z - 2) by ring,inv_neg])]
    intro e
    rw [sub_eq_zero.mp e,outer] at inner
    exact zero_ne_one inner
  intro f cf odd
  rw [run _ cf,reflectedRun loop odd,sub_self]

lemma projectD (z : ℂ) : HasDerivAt project z z := by
  convert (((hasDerivAt_id' z).pow 2).div_const 2).sub_const 1 using 1 <;>
    first | rfl | norm_num

lemma projection (T : Track upstairs) (closed : T.closed)
    (cancel : ∀ f : ℂ → ℂ, ContinuousOn f upstairs → (∀ z, f (-z) = -f z) → T.run f = 0) :
    ∃ P : Track base, P.curve = project ∘ T.curve ∧ P.start = T.start ∧
      P.stop = T.stop ∧ P.closed ∧ NullIn (singleTrack P) base := by
  have openBase : IsOpen base := (show ({-1,1} : Set ℂ).Finite by simp).isClosed.isOpen_compl
  have openUp : IsOpen upstairs := by
    unfold upstairs
    exact (isOpen_ne_fun continuous_id continuous_const).inter
      ((isOpen_ne_fun continuous_id continuous_const).inter (isOpen_ne_fun continuous_id continuous_const))
  have derivative : deriv project = id := funext fun z => (projectD z).deriv
  have change := fun (f : ℂ → ℂ) (cf : ContinuousOn f base) =>
    proposition_3_1_7 T.path openUp openBase T.inside
      (show Holomorphic project upstairs from fun z _ => (projectD z).differentiableAt)
      (by rw [derivative]; exact continuousOn_id) (fun _ h => projectMem h) cf
  have result := change _ (continuousOn_const (c := (0:ℂ)))
  have regular := result.2.2.2 (by rw [derivative]; exact fun t ht => (T.inside ht).1)
  let P : Track base := ⟨_,_,_,regular,result.2.1⟩
  refine ⟨P,rfl,rfl,rfl,congrArg project closed,?_⟩
  intro z hz
  have continuous := poleContinuous hz
  have pullback := (change _ continuous).2.2.1
  rw [derivative] at pullback
  have cp : ContinuousOn project upstairs :=
    fun z _ => (projectD z).continuousAt.continuousWithinAt
  have zero := cancel (fun w => poleAt z (project w) * w)
    ((continuous.comp cp (fun _ h => projectMem h)).mul continuousOn_id)
    (by intro w; simp [project])
  simp only [Winding,definition_4_1_1,singleRun,Track.run,P,← pullback,id_eq]
  exact mul_eq_zero_of_right _ zero

end Commutator

open Commutator in
/-- A regular commutator in the twice-punctured plane, as in Figure 4.7. -/
theorem p111_l76 : ∃ P : Track ({-1,1} : Set ℂ)ᶜ, P.closed ∧
    NullIn (singleTrack P) ({-1,1} : Set ℂ)ᶜ ∧
    ∀ p, ¬ FreeHomotopy ({-1,1} : Set ℂ)ᶜ P.path.lt.le
      (onInterval (p052_l28 P.path)) (.const _ p) := by
  obtain ⟨T,closed,nonzero,cancel⟩ := fourPieces
  obtain ⟨P,curve,start,finish,loop,null⟩ := projection T closed cancel
  refine ⟨P,loop,null,?_⟩
  intro p H
  have contraction : FreeHomotopy base T.path.lt.le
      (⟨fun t => project ((onInterval (p052_l28 T.path)) t),by unfold project; fun_prop⟩)
      (.const _ p) := by
    rcases P with ⟨s,t,γ,path,maps⟩
    change γ = _ at curve
    change s = _ at start
    change t = _ at finish
    subst γ s t
    exact H
  obtain ⟨q,lift⟩ := liftContraction T.path.lt.le (onInterval (p052_l28 T.path)) closed p contraction
  have outside : (-2 : ℂ) ∉ upstairs := by simp [upstairs]
  have logOnLoop := regularChange T.path.lt.le T.path
    (fun h => outside (T.inside.image_subset h))
  have avoid : q ≠ -2 := by
    obtain ⟨L⟩ := lift
    have mem : L (1,startAt T.path.lt.le) ∈ upstairs := (L.prop' 1).2 _
    rw [show L (1,startAt T.path.lt.le) = q from L.map_one_left _] at mem
    exact ne_of_mem_of_not_mem mem outside
  have constant : logChange T.path.lt.le (-2) (.const _ q) 0 :=
    ⟨.const _ (log (q - -2)), fun _ => exp_log (sub_ne_zero.mpr avoid), sub_self _⟩
  exact nonzero (transportChange lift outside logOnLoop constant)

abbrev NullHomologousCommutator := p111_l76

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04

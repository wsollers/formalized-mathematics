import Kinsey.TopologyOfSurfaces.Chapter07.Involutions
import Kinsey.TopologyOfSurfaces.Chapter07.Sheets
import Mathlib.Topology.Homotopy.Lifting

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter03 Chapter04 Set Function Topology Metric
noncomputable section

def spinHalf (s : unitInterval) := Circle.exp (Real.pi * s.val)

lemma spin_square (s : unitInterval) : spinHalf s ^ 2 = loopMap s := by
  unfold spinHalf loopMap Wrap p057_l14
  rw [pow_two,← Circle.exp_add]
  congr 1; ring

lemma reflectLoop (s : unitInterval) : loopMap (unitInterval.symm s) = (loopMap s)⁻¹ := by
  change Wrap (unitInterval.symm s).val = (Wrap s.val)⁻¹
  rw [unitInterval.coe_symm_eq,show 1 - s.val = -s.val + ((1:ℤ):ℝ) by push_cast; ring,
    p059_l17]
  simp [Wrap,p057_l14]

def tile (p : Square) := bottleCover (spinHalf p.2,loopMap p.1)

lemma tileSurj : Surjective tile := by
  intro b
  obtain ⟨⟨z,w⟩,rfl⟩ := exercise_7_10_cover.1.2.1 b
  obtain ⟨s,hs⟩ := loop_surj (z^2)
  obtain ⟨t,ht⟩ := loop_surj w
  rcases (double_fiber _ _).mp ((spin_square s).trans hs) with e|e
  · exact ⟨(t,s),(exercise_7_10_cover.2 _ _).mpr (.inl (Prod.ext e ht))⟩
  · exact ⟨(unitInterval.symm t,s),(exercise_7_10_cover.2 _ _).mpr
      (.inr (Prod.ext e (by change loopMap _ = w⁻¹; rw [reflectLoop,ht])))⟩

lemma tileFiber (p q : Square) : tile p = tile q ↔ KleinSeams p q := by
  have h0 : spinHalf 0 = 1 := by simp [spinHalf]
  have h1 : spinHalf 1 = -1 := by
    apply Circle.coe_injective
    simp [spinHalf,Circle.coe_exp,Complex.exp_pi_mul_I]
  have rev (s t : unitInterval) :
      loopMap s = (loopMap t)⁻¹ ↔ ends (unitInterval.symm s) t := by
    rw [← loop_ker,reflectLoop,inv_eq_iff_eq_inv]
  rw [tile,tile,exercise_7_10_cover.2]
  rcases p with ⟨a,b⟩
  rcases q with ⟨x,y⟩
  simp only [Prod.mk.injEq,glide,KleinSeams,p073_l06,rev,loop_ker]
  constructor
  · rintro (⟨e,h⟩|⟨e,h⟩)
    · have hs : ends b y := (loop_ker _ _).mp (by rw [← spin_square,← spin_square,e])
      rcases hs with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl ⟨h,rfl⟩
      · exact False.elim (Circle.neg_ne_self 1 (by rwa [h0,h1,eq_comm] at e))
      · exact False.elim (Circle.neg_ne_self 1 (by rwa [h0,h1] at e))
    · have hs : ends b y := (loop_ker _ _).mp (by simp [← spin_square,e])
      rcases hs with rfl|hs
      · exact False.elim (Circle.neg_ne_self _ e.symm)
      · exact .inr ⟨hs,h⟩
  · rintro (⟨h,rfl⟩|⟨h,e⟩)
    · exact .inl ⟨rfl,h⟩
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact .inr ⟨by simp [h0,h1],e⟩

theorem exercise_7_10_model : Nonempty (KleinBottle ≃ₜ Bottle) := by
  have e : Relation.EqvGen.setoid KleinSeams = Setoid.ker tile := by
    refine le_antisymm (Setoid.eqvGen_le fun x y h => (tileFiber x y).mpr h) ?_
    exact fun x y h => Relation.EqvGen.rel x y ((tileFiber x y).mp h)
  unfold KleinBottle figure_4_21
  rw [e]
  exact ⟨compactModel (exercise_7_10_cover.1.1.continuous.comp
    (show Continuous (fun p : Square => (spinHalf p.2,loopMap p.1)) from
      (by unfold spinHalf; exact Continuous.prodMk (by fun_prop) (loop_cont.comp continuous_fst))))
    tileSurj⟩
abbrev ReflectedTorusIsKleinBottle := exercise_7_10_model

lemma liftSky (p : Sky → Circle) (hp : Continuous p) :
    ∃ a : Sky → ℝ, Continuous a ∧ Wrap ∘ a = p := by
  letI : ContractibleSpace Chapter01.Disc :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0,mem_closedBall_self zero_le_one⟩
  letI : LocallyPathConnectedSpace Chapter01.Disc :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let f : C(Chapter01.Disc,Circle) := ⟨p ∘ collapse,hp.comp collapse_cont⟩
  obtain ⟨t,ht⟩ := figure_3_7.2.surjective (f (Chapter01.rim 1))
  obtain ⟨b,⟨_,hb⟩,_⟩ := wrapCover.existsUnique_continuousMap_lifts f (Chapter01.rim 1) t ht
  have val (x) : Wrap (b x) = p (collapse x) := congrFun hb x
  have same (x y) (e : collapse x = collapse y) : b x = b y := by
    rcases (collapse_fiber x y).mp e with rfl|⟨hx,hy⟩
    · rfl
    rw [Complex.normSq_eq_norm_sq] at hx hy
    have xOnRim : ‖x.val‖ = 1 := by nlinarith [norm_nonneg x.val]
    have yOnRim : ‖y.val‖ = 1 := by nlinarith [norm_nonneg y.val]
    let u : Circle := ⟨x.val,mem_sphere_zero_iff_norm.mpr xOnRim⟩
    let v : Circle := ⟨y.val,mem_sphere_zero_iff_norm.mpr yOnRim⟩
    exact wrapCover.const_of_comp (b.continuous.comp Chapter01.rim_continuous)
      (fun i j => by
        simp only [comp_apply,val]
        exact congrArg p ((collapse_fiber _ _).mpr (.inr (by simp [Chapter01.rim])))) u v
  let a := b ∘ surjInv collapse_surj
  have eq : a ∘ collapse = b := funext fun x => same _ _ (rightInverse_surjInv collapse_surj _)
  refine ⟨a,(IsQuotientMap.of_surjective_continuous collapse_surj collapse_cont).continuous_iff.mpr
    (by rw [eq]; exact b.continuous),?_⟩
  funext z
  exact (val _).trans (congrArg p (rightInverse_surjInv collapse_surj z))

lemma noOpenSky (p : Sky → Circle) (hp : Continuous p) (ho : IsOpenMap p) : False := by
  letI : CompactSpace Sky := exercise_4_4_sphere.1
  obtain ⟨a,ha,rfl⟩ := liftSky p hp
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set Sky).Nonempty from ⟨Chapter01.equator 1,trivial⟩) ha.continuousOn
  let U := {y | a x - 1/2 < a y}
  have hu : Wrap (a x) ∈ (Wrap ∘ a) '' U := ⟨x,by change a x - 1/2 < a x; linarith,rfl⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp
    ((ho U (isOpen_lt continuous_const ha)).preimage wrapCover.continuous) (a x) hu
  let s := min r 1 / 4
  have h : 0 < s := by unfold s; positivity
  have ht : s ≤ 1/4 := by unfold s; linarith [min_le_right r 1]
  obtain ⟨y,hy,e⟩ := hs (show a x + s ∈ ball (a x) r by
    rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos h]
    unfold s; linarith [min_le_left r 1])
  obtain ⟨k,hk⟩ := (p059_l08 (a y) (a x+s)).mp e
  change a x - 1/2 < a y at hy
  have maximum : a y ≤ a x := isMaxOn_univ_iff.mp hm y
  have pos : (0:ℝ) < k := by linarith only [maximum,h,hk]
  have small : (k:ℝ) < 1 := by linarith
  norm_cast at pos small
  omega

theorem exercise_7_11_1 : ¬ ∃ p : ProjectivePlane → KleinBottle, IsCoveringMap p := by
  rintro ⟨p,hp⟩
  obtain ⟨e⟩ := exercise_7_10_model
  let b := fun y : Bottle => y.val.1
  have ho : IsOpenMap b := IsOpenMap.of_comp exercise_7_10_cover.1.1.continuous
    exercise_7_10_cover.1.2.1 ((powerCover 2).isOpenMap.comp isOpenMap_fst)
  exact noOpenSky (b ∘ e ∘ p ∘ lines)
    (continuous_subtype_val.fst.comp (e.continuous.comp (hp.continuous.comp figure_7_20.1)))
    (ho.comp (e.isOpenMap.comp (hp.isOpenMap.comp example_7_17_cover.1.isOpenMap)))
abbrev NoProjectiveCoverOfKlein := exercise_7_11_1

end
end Kinsey.TopologyOfSurfaces.Chapter07

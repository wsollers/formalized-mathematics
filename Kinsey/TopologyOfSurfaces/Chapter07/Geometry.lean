import Kinsey.TopologyOfSurfaces.Chapter07.Bottle
import Kinsey.TopologyOfSurfaces.Chapter07.Band
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter03 Chapter04 Chapter06 Set Topology
noncomputable section

def rightTurn : Square ≃ₜ Square where
  toFun p := (p.2,unitInterval.symm p.1)
  invFun p := (unitInterval.symm p.2,p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst)
  continuous_invFun := (unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst

theorem figure_7_9 (t : unitInterval) :
    rightTurn (t,1) = (1,unitInterval.symm t) ∧
    rightTurn (1,unitInterval.symm t) = (unitInterval.symm t,0) ∧
    rightTurn (unitInterval.symm t,0) = (0,t) ∧
    rightTurn (0,t) = (t,1) ∧
    rightTurn '' ((Ioo 0 1 : Set unitInterval) ×ˢ Ioo 0 1) = Ioo 0 1 ×ˢ Ioo 0 1 := by
  refine ⟨rfl,by simp [rightTurn],by simp [rightTurn],by simp [rightTurn],?_⟩
  rw [Homeomorph.image_eq_preimage_symm]
  have lower (x : unitInterval) : 0 < unitInterval.symm x ↔ x < 1 := by
    rw [unitInterval.lt_symm_comm,unitInterval.symm_zero]
  have upper (x : unitInterval) : unitInterval.symm x < 1 ↔ 0 < x := by
    rw [unitInterval.symm_lt_comm,unitInterval.symm_one]
  ext p
  simp [rightTurn,lower,upper,and_comm,and_left_comm,and_assoc]
abbrev ClockwiseBoundaryParametrizations := figure_7_9

/-- Following the vertical seam of a fundamental square forces two
different limits at a single point of the torus. -/
theorem figure_7_7 :
    ∃ u : unitInterval, ¬ ∃ p : Torus → Bottle, Continuous p ∧
      ∀ t : unitInterval, t < 1 → p (loopMap t,loopMap u) = tile (u,t) := by
  let u : unitInterval := ⟨1/4,by constructor <;> norm_num⟩
  refine ⟨u,?_⟩
  rintro ⟨p,hp,h⟩
  have ht : Continuous tile := exercise_7_10_cover.1.1.continuous.comp
    (show Continuous (fun p : Square => (spinHalf p.2,loopMap p.1)) from
      Continuous.prodMk (by unfold spinHalf; fun_prop) (loop_cont.comp continuous_fst))
  have closed : IsClosed {t : unitInterval | p (loopMap t,loopMap u) = tile (u,t)} :=
    isClosed_eq (hp.comp (loop_cont.prodMk continuous_const))
      (ht.comp (continuous_const.prodMk continuous_id))
  have endpt : (1 : unitInterval) ∈ closure (Ico (0 : unitInterval) 1) := by
    rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one,le_rfl⟩
  have he : p (loopMap 1,loopMap u) = tile (u,1) :=
    closure_minimal (fun t ht => h t ht.2) closed endpt
  rw [show loopMap 1 = loopMap 0 from (loop_ker _ _).mpr (.inr (.inr ⟨rfl,rfl⟩)),
    h _ zero_lt_one] at he
  have e := (tileFiber _ _).mp he
  norm_num [KleinSeams,p073_l06,Chapter03.ends,Subtype.ext_iff,u,unitInterval.coe_symm_eq] at e
abbrev TwistedSeamPreventsContinuity := figure_7_7

def flattenCap (p : ProjectivePlane) : Chapter01.Disc :=
  ⟨p.val.1,by
    obtain ⟨z,hz⟩ := p.property
    rw [← hz,Metric.mem_closedBall,dist_zero_right]
    have h : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    change ‖z.val^2‖ ≤ 1
    rw [norm_pow]; nlinarith [norm_nonneg z.val]⟩

theorem p163_l04_counterexample :
    Continuous flattenCap ∧
    (∀ z : Chapter01.Disc, (flattenCap (project z)).val = z.val^2) ∧
    Function.Surjective flattenCap ∧
    (∀ z : Chapter01.Disc, ‖(flattenCap (project z)).val‖ = 1 ↔ ‖z.val‖ = 1) ∧
    (∀ z w : Circle, flattenCap (project (Chapter01.rim z)) =
      flattenCap (project (Chapter01.rim w)) ↔ project (Chapter01.rim z) = project (Chapter01.rim w)) ∧
    ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      (LinearMap.id : ℤ →ₗ[ℤ] ℤ) a ≠ b * winding 2 1 := by
  refine ⟨continuous_subtype_val.fst.subtype_mk _,fun _ => rfl,?_,?_,?_,?_⟩
  · intro u
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq u.val (show 0 < 2 by decide)
    have h : ‖u.val‖ ≤ 1 := mem_closedBall_zero_iff.mp u.property
    rw [← hz,norm_pow] at h
    refine ⟨project ⟨z,?_⟩,Subtype.ext hz⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith
  · intro z
    change ‖z.val^2‖ = 1 ↔ _
    rw [norm_pow]
    constructor <;> intro h <;> nlinarith [norm_nonneg z.val]
  · intro z w
    refine ⟨fun h => (figure_4_29.1 _ _).mpr ?_,congrArg flattenCap⟩
    have h' : (z : ℂ)^2 = (w : ℂ)^2 := congrArg Subtype.val h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with he|he
    · exact .inl (Subtype.ext he)
    · exact .inr ⟨Circle.norm_coe _,he⟩
  · rintro a b (rfl|rfl) (rfl|rfl) <;> norm_num [winding]
abbrev CellImagesNeedDegreesNotJustSigns := p163_l04_counterexample

-- `hf` and `hg` (cells follow the subdivision) added because of Errata Kinsey-020
theorem p163_l04_corrected {A B C D P Q R S : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [AddCommGroup P] [AddCommGroup Q] [AddCommGroup R] [AddCommGroup S]
    (d : A →ₗ[ℤ] B) (e : C →ₗ[ℤ] D) (f : A →ₗ[ℤ] C) (g : B →ₗ[ℤ] D)
    (d' : P →ₗ[ℤ] Q) (e' : R →ₗ[ℤ] S) (f' : P →ₗ[ℤ] R) (g' : Q →ₗ[ℤ] S)
    (i : A →ₗ[ℤ] P) (j : B →ₗ[ℤ] Q) (k : C →ₗ[ℤ] R) (l : D →ₗ[ℤ] S)
    (hl : Function.Injective l) (hd : ∀ a, j (d a) = d' (i a))
    (he : ∀ c, l (e c) = e' (k c)) (hf : ∀ a, k (f a) = f' (i a))
    (hg : ∀ b, l (g b) = g' (j b)) (simplex : ∀ p, e' (f' p) = g' (d' p)) :
    ∀ a, e (f a) = g (d a) := by
  intro a; apply hl; rw [he,hf,simplex,hg,hd]
abbrev CompatibleSubdivisionDetectsNaturality := @p163_l04_corrected

def contractLoop (x : Torus) : Circle × ℂ := (x.1,((x.1:ℂ)-1)*(x.2:ℂ))

theorem figure_7_13 :
    Continuous contractLoop ∧
    (∀ x y, contractLoop x = contractLoop y ↔ x = y ∨ x.1 = 1 ∧ y.1 = 1) ∧
    IsQuotientMap (rangeFactorization contractLoop) := by
  have h : Continuous contractLoop := by unfold contractLoop; fun_prop
  refine ⟨h,?_,IsQuotientMap.of_surjective_continuous rangeFactorization_surjective
    h.rangeFactorization⟩
  rintro ⟨x,y⟩ ⟨u,v⟩
  simp only [contractLoop,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,he⟩
    by_cases hx : x = 1
    · exact .inr ⟨hx,hx⟩
    · have hn : (x:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (fun e => hx (Circle.coe_injective e))
      exact .inl ⟨rfl,Circle.coe_injective (mul_left_cancel₀ hn he)⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
abbrev TorusQuotientByOneMeridian := figure_7_13

theorem p166_l10 (z w : Circle) :
    contractLoop (1,w) = (1,0) ∧
    (contractLoop (z,w)).1 = z ∧
    (z ≠ 1 → ∀ u, contractLoop (z,u) = contractLoop (z,w) → u = w) := by
  refine ⟨by simp [contractLoop],rfl,?_⟩
  intro hz u hu
  rcases (figure_7_13.2.1 _ _).mp hu with e|e
  · exact congrArg Prod.snd e
  · exact (hz e.1).elim
abbrev PinchOnlyCollapsesChosenDirection := p166_l10

theorem figure_7_10 (s : Set Circle) (t : Set unitInterval) (ht : t.Nonempty) :
    Prod.fst '' (s ×ˢ t) = s := by
  ext z
  exact ⟨fun ⟨x,hx,e⟩ => e ▸ hx.1,fun hz => ⟨(z,ht.some),⟨hz,ht.some_mem⟩,rfl⟩⟩
abbrev EachCylinderStripProjectsToItsBase := figure_7_10

theorem example_7_13 (i : Fin 4) :
    let q := fun t : ℝ => Wrap ((i.val + t)/4)
    (∀ t, (q t)^4 = Wrap t) ∧
    (fun z : Circle => z^4) '' (q '' Ioo 0 1) = {1}ᶜ ∧
    InjOn (fun z : Circle => z^4) (q '' Ioo 0 1) := by
  let q := fun t : ℝ => Wrap ((i.val + t)/4)
  have law (t) : (q t)^4 = Wrap t := by
    rw [← p059_l17 t (i.val:ℤ)]
    unfold q Wrap p057_l14
    rw [← Circle.exp_natCast_mul]
    congr 1; push_cast; ring
  have cell : Wrap '' Ioo 0 1 = {1}ᶜ ∧ InjOn Wrap (Ioo 0 1) := by
    simpa using (exercise_7_6_cells 0).2
  refine ⟨law,?_,?_⟩
  · change (fun z : Circle => z^4) '' (q '' Ioo 0 1) = _
    rw [image_image]
    simpa only [law] using cell.1
  · rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ h
    exact congrArg q (cell.2 hs ht ((law s).symm.trans (h.trans (law t))))
abbrev EveryQuarterMakesOneTurn := example_7_13

theorem exercise_7_4_cells (s t : Set unitInterval) (ht : t.Nonempty) :
    retract '' (mobiusMap '' (s ×ˢ t)) = loopMap '' s ∧
    (∀ x, coreCount (stripFace x) = 0) ∧ ∀ x, sumThree (stripEdge x) = 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [image_image]
    change (loopMap ∘ Prod.fst) '' (s ×ˢ t) = _
    refine (image_image loopMap Prod.fst (s ×ˢ t)).symm.trans ?_
    ext z
    exact ⟨fun ⟨x,⟨p,hp,e⟩,h⟩ => ⟨x,e ▸ hp.1,h⟩,fun ⟨x,hx,h⟩ =>
      ⟨x,⟨(x,ht.some),⟨hx,ht.some_mem⟩,rfl⟩,h⟩⟩
  · intro x; simp [coreCount,stripFace]
  · intro x; simp [sumThree,stripEdge]; omega
abbrev HorizontalBandCellsAndBoundarySquares := exercise_7_4_cells

theorem exercise_7_5_cells (s : Set unitInterval) :
    mobiusMap '' (s ×ˢ {1}) = freeEdge '' (spinHalf '' s) ∧
    mobiusMap '' (s ×ˢ {0}) = freeEdge '' ((fun t => -spinHalf t) '' s) := by
  have h (t : unitInterval) :
      mobiusMap (t,1) = freeEdge (spinHalf t) ∧ mobiusMap (t,0) = freeEdge (-spinHalf t) := by
    constructor <;> apply Subtype.ext <;> apply Prod.ext
    · exact (spin_square t).symm
    · simp [mobiusMap,sweep,freeEdge,band,foldBand,spinHalf,height] <;> norm_num
    · change loopMap t = (-spinHalf t)^2
      simp [spin_square]
    · simp [mobiusMap,sweep,freeEdge,band,foldBand,spinHalf,height]
  constructor <;> rw [image_image] <;> ext z <;> constructor
  · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
    change u = 1 at hu; subst u; exact ⟨t,ht,(h t).1.symm⟩
  · rintro ⟨t,ht,rfl⟩; exact ⟨(t,1),⟨ht,rfl⟩,(h t).1⟩
  · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
    change u = 0 at hu; subst u; exact ⟨t,ht,(h t).2.symm⟩
  · rintro ⟨t,ht,rfl⟩; exact ⟨(t,0),⟨ht,rfl⟩,(h t).2⟩
abbrev RimHalvesMatchFreeEdges := exercise_7_5_cells

theorem exercise_7_7_cells :
    ∃ f : MobiusBand → ProjectivePlane, IsEmbedding f ∧
      (∀ z, filling (Chapter01.rim z) = f (freeEdge z)) ∧
      ∀ p, p ∈ range filling ∪ range f := by
  obtain ⟨f,hf,e⟩ := p077_l08
  refine ⟨f,hf,fun z => (fill_seam e _ _).mpr ⟨z,rfl,rfl⟩,fun p => ?_⟩
  obtain ⟨x|x,rfl⟩ := cap_cover e p
  · exact .inl ⟨x,rfl⟩
  · exact .inr ⟨x,rfl⟩
abbrev BandInclusionAndCapSeam := exercise_7_7_cells

theorem p172_l22 :
    ∃ c : unitInterval → Sky, Continuous c ∧ c 1 = anti (c 0) ∧
      lines (c 0) = lines (c 1) ∧
      ∀ d : unitInterval → Sky, Continuous d → lines ∘ d = lines ∘ c → d 0 ≠ d 1 := by
  let c := fun t => Chapter01.equator (spinHalf t)
  have h : Continuous c := by unfold c Chapter01.equator spinHalf; fun_prop
  have h1 : spinHalf 1 = -1 := by
    apply Circle.coe_injective
    simp [spinHalf,Circle.coe_exp,Complex.exp_pi_mul_I]
  have endpt : c 1 = anti (c 0) := by
    apply Subtype.ext
    simp [c,Chapter01.equator,anti,Chapter01.opposite,h1,show spinHalf 0 = 1 by simp [spinHalf]]
  have pair (x : Sky) : lines (anti x) = lines x := (figure_7_20.2.2 _ _).mpr (.inr rfl)
  refine ⟨c,h,endpt,by rw [endpt,pair],?_⟩
  intro d hd eq hclose
  rcases (figure_7_20.2.2 (d 0) (c 0)).mp (congrFun eq 0) with he|he
  · have e := example_7_17_cover.1.eq_of_comp_eq hd h eq 0 he
    rw [e,endpt] at hclose
    exact Chapter01.opposite_ne _ hclose.symm
  · have e := example_7_17_cover.1.eq_of_comp_eq hd (anti_cont.comp h)
      (eq.trans (funext fun t => (pair (c t)).symm)) 0 he
    rw [e,Function.comp_apply,Function.comp_apply,endpt,anti_twice] at hclose
    exact Chapter01.opposite_ne _ hclose
abbrev ProjectiveGeneratorHasNoClosedLift := p172_l22

theorem p170_l06 (s : unitInterval) (w : Circle) :
    (w,doubleAngle (spinHalf s)) = (w,loopMap s) ∧
    (w,doubleAngle (-spinHalf s)) = (w,loopMap s) ∧
    (∀ z : Circle, doubleAngle z = loopMap s ↔ z = spinHalf s ∨ z = -spinHalf s) := by
  refine ⟨Prod.ext rfl (spin_square s),Prod.ext rfl ?_,?_⟩
  · simp [doubleAngle,spin_square]
  · intro z
    rw [← spin_square]
    exact double_fiber z (spinHalf s)
abbrev BothTorusHalvesProjectOnce := p170_l06

theorem p172_l27 (s t : unitInterval) :
    bandCover (spinHalf s,t) = mobiusMap (s,t) ∧
    bandCover (-spinHalf s,unitInterval.symm t) = mobiusMap (s,t) := by
  constructor <;> apply Subtype.ext <;> apply Prod.ext
  · exact spin_square s
  · rfl
  · change (-spinHalf s)^2 = loopMap s
    simp [spin_square]
  · change height (unitInterval.symm t) * ↑(-spinHalf s) = height t * ↑(spinHalf s)
    simp [height,unitInterval.coe_symm_eq] <;> push_cast <;> ring
abbrev CylinderHalvesGiveBandTiles := p172_l27

theorem exercise_7_10_tiles (s t : unitInterval) :
    bottleCover (spinHalf t,loopMap s) = tile (s,t) ∧
    bottleCover (-spinHalf t,loopMap (unitInterval.symm s)) = tile (s,t) := by
  refine ⟨rfl,(exercise_7_10_cover.2 _ _).mpr (.inr ?_)⟩
  exact Prod.ext rfl (reflectLoop s)
abbrev SecondBottleTileReversesTransverseDirection := exercise_7_10_tiles

end
end Kinsey.TopologyOfSurfaces.Chapter07

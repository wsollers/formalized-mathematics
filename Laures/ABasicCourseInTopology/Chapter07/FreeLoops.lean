import Laures.ABasicCourseInTopology.Chapter07.Functors
import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.SemidirectProduct

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06
open scoped unitInterval
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

def closeLoop (p : Path x x) : FreeLoops X := ((exercise_6_1_99_fiber x).symm p).val

lemma close_turn (p : Path x x) (t : I) : closeLoop p (turn t) = p t :=
  congrArg (fun q : Path x x => q t) ((exercise_6_1_99_fiber x).apply_symm_apply p)

lemma close_unique (p : Path x x) (f : FreeLoops X) (h : ∀ t, f (turn t) = p t) :
    closeLoop p = f := by
  ext z
  obtain ⟨t,rfl⟩ := turn_identification.surjective z
  exact (close_turn p t).trans (h t).symm

def forgetPoint (x : X) : FundamentalGroup X x → Classes Circle X :=
  Quotient.lift (fun p => classOf (closeLoop p)) (by
    intro p q h
    apply (p121_l23 _ _).mpr
    apply (joinedMaps _ _).mpr
    have hc : Continuous (closeLoop (x := x)) :=
      continuous_subtype_val.comp (exercise_6_1_99_fiber x).symm.continuous
    obtain ⟨path⟩ := (figure_7_1 p q).mp h
    exact ⟨path.map hc⟩)

private def stem (a : Path x y) (s : I) : Path x (a s) where
  toFun t := a (s*t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private theorem slide (a : Path x y) (p : Path x x) :
    forgetPoint y ⟦a.symm.trans (p.trans a)⟧ = forgetPoint x ⟦p⟧ := by
  let w (s : I) := (stem a s).symm.trans (p.trans (stem a s))
  have hs : Continuous ↿(stem a) := by
    change Continuous (fun t : I × I => a (t.1 * t.2))
    fun_prop
  let F : C(I,Paths X) := ⟨fun s => (w s).toContinuousMap,
    ContinuousMap.continuous_of_continuous_uncurry _
      (Path.trans_continuous_family _ (Path.symm_continuous_family _ hs)
        _ (Path.trans_continuous_family (fun _ => p) (p.continuous.comp continuous_snd) _ hs))⟩
  obtain ⟨L,hL,_⟩ := descendCircle F fun s => (w s).source.trans (w s).target.symm
  have h0 : closeLoop ((Path.refl x).trans (p.trans (Path.refl x))) = L 0 := by
    apply close_unique
    intro t
    rw [hL]
    change w 0 t = _
    simp [w,stem,Path.trans_apply,Path.symm]
  have h1 : closeLoop (a.symm.trans (p.trans a)) = L 1 := by
    apply close_unique
    intro t
    rw [hL]
    change w 1 t = _
    simp [w,stem,Path.trans_apply,Path.symm]
  have he : ((Path.refl x).trans (p.trans (Path.refl x))).Homotopic p :=
    (Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl _)
  refine Eq.trans ?_ (congrArg (forgetPoint x) (Path.Homotopic.Quotient.eq.mpr he))
  change classOf (closeLoop _) = classOf (closeLoop _)
  rw [h1,h0]
  exact (p121_l23 _ _).mpr ((joinedMaps _ _).mpr ⟨(⟨L,rfl,rfl⟩ : Path (L 0) (L 1)).symm⟩)

theorem exercise_7_1_115_surjective (h : PairwiseJoined X) (x : X) :
    Function.Surjective (forgetPoint x) := by
  rintro ⟨f⟩
  let p : Path (f 1) (f 1) := ⟨f.comp around,congrArg f p041_l30.1,congrArg f p041_l30.2⟩
  obtain ⟨a⟩ := h (f 1) x
  exact ⟨_,(slide a p).trans (congrArg classOf (close_unique p f fun _ => rfl))⟩
abbrev ForgetPointOnto := @exercise_7_1_115_surjective

theorem exercise_7_1_115_conjugate (x : X) (u v : FundamentalGroup X x) :
    forgetPoint x u = forgetPoint x v ↔ IsConj u v := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective u
  obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective v
  rw [isConj_iff]
  constructor
  · intro e
    obtain ⟨H⟩ := (p121_l23 (closeLoop p) (closeLoop q)).mp e
    let T : p.toContinuousMap.Homotopy q.toContinuousMap := {
      toFun := fun z => H (z.1,turn z.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk
        (turn_identification.continuous.comp continuous_snd))
      map_zero_left := fun t => (H.apply_zero _).trans (close_turn p t)
      map_one_left := fun t => (H.apply_one _).trans (close_turn q t) }
    let a : Path x x := (T.evalAt 0).cast p.source.symm q.source.symm
    have ea : a = (T.evalAt 1).cast p.target.symm q.target.symm := by
      ext s
      change H (s,turn 0) = H (s,turn 1)
      rw [p041_l30.1,p041_l30.2]
    have eq : (p.trans a).Homotopic (a.trans q) := by
      have b := (p139_l18 T Path.id).pathCast p.source.symm q.target.symm
      convert b using 1
      · rw [ea]
        ext t
        simp [Path.trans_apply,Path.id]
      · ext t
        simp [a,Path.trans_apply,Path.id]
    exact ⟨⟦a⟧,mul_inv_eq_iff_eq_mul.mpr (Path.Homotopic.Quotient.eq.mpr eq)⟩
  · rintro ⟨u,e⟩
    obtain ⟨a,rfl⟩ := Path.Homotopic.Quotient.mk_surjective u
    rw [← e]
    exact (slide a p).symm
abbrev ForgetPointFibers := @exercise_7_1_115_conjugate

private lemma trackCentral (H : (ContinuousMap.id X).Homotopy (.id X)) (x : X)
    (u : FundamentalGroup X x) : FundamentalGroup.fromPath (x := x) ⟦H.evalAt x⟧ * u =
      u * FundamentalGroup.fromPath (x := x) ⟦H.evalAt x⟧ := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective u
  exact Path.Homotopic.Quotient.eq.mpr (p139_l18 H p)

theorem exercise_7_1_113 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (a b : FundamentalGroup G 1) : a * b = b * a := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  let H : (ContinuousMap.id G).Homotopy (.id G) :=
    ⟨⟨fun z => p z.1 * z.2,by fun_prop⟩,by simp,by simp⟩
  rw [show p = H.evalAt 1 from Path.ext (funext fun t => (mul_one (p t)).symm)]
  exact trackCentral H 1 b
abbrev TopologicalGroupLoopsCommute := @exercise_7_1_113

def exercise_7_1_116_map [LocallyCompactSpace X] (x : X) :
    FundamentalGroup C(X,X) (ContinuousMap.id X) →* FundamentalGroup X x :=
  FundamentalGroup.map (⟨fun f => f x,continuous_eval_const _⟩ : C(C(X,X),X)) _
abbrev EvaluateLoops := @exercise_7_1_116_map

theorem exercise_7_1_116 [LocallyCompactSpace X] (x : X) :
    (exercise_7_1_116_map x).range ≤ Subgroup.center (FundamentalGroup X x) := by
  rintro _ ⟨a,rfl⟩
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  let H : (ContinuousMap.id X).Homotopy (.id X) := ⟨p.toContinuousMap.uncurry,
    fun y => DFunLike.congr_fun p.source y,fun y => DFunLike.congr_fun p.target y⟩
  exact Subgroup.mem_center_iff.mpr fun u => (trackCentral H x u).symm
abbrev EvaluationHasCentralImage := @exercise_7_1_116

private theorem split {G H : Type*} [Group G] [Group H] (s : G →* H) (r : H →* G)
    (h : Function.LeftInverse r s) :
    ∃ φ : G →* MulAut r.ker, Nonempty (r.ker ⋊[φ] G ≃* H) := by
  have hc : r.ker.IsComplement' s.range := by
    rw [Subgroup.isComplement'_def,Subgroup.isComplement_iff_existsUnique]
    intro b
    refine ⟨(⟨b * (s (r b))⁻¹,by simp [MonoidHom.mem_ker,h (r b)]⟩,
      ⟨s (r b),r b,rfl⟩),inv_mul_cancel_right b (s (r b)),?_⟩
    rintro ⟨⟨a,ha⟩,⟨_,c,rfl⟩⟩ e
    change a * s c = b at e
    change r a = 1 at ha
    subst b
    apply Prod.ext <;> apply Subtype.ext <;> simp [ha,h c]
  let e := MonoidHom.ofLeftInverse (f := s) (g := r) h
  let φ := r.ker.normalizerMonoidHom.comp
    (Subgroup.inclusion (show s.range ≤ Subgroup.normalizer (r.ker : Set H) from
      r.ker.normalizer_eq_top ▸ le_top))
  exact ⟨φ.comp e.toMonoidHom,⟨(SemidirectProduct.congr (φ₂ := φ)
    (MulEquiv.refl _) e (fun _ => rfl)).trans (SemidirectProduct.mulEquivSubgroup hc)⟩⟩

theorem exercise_7_1_117 (s : C(X,Y)) (r : C(Y,X)) (h : r.comp s = ContinuousMap.id X)
    (x : X) :
    let R := FundamentalGroup.mapOfEq r (show r (s x) = x from DFunLike.congr_fun h x)
    ∃ φ : FundamentalGroup X x →* MulAut R.ker,
      Nonempty (R.ker ⋊[φ] FundamentalGroup X x ≃* FundamentalGroup Y (s x)) := by
  apply split (FundamentalGroup.map s x)
  intro u
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective u
  rw [FundamentalGroup.mapOfEq_apply]
  exact congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => DFunLike.congr_fun h (p t)))
abbrev RetractSemidirectProduct := @exercise_7_1_117

end Laures.ABasicCourseInTopology.Chapter07

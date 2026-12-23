import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Definers

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Function Filter Chapter01
open scoped Topology ContDiff

section Real
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : E → F} {g : F → E} {M U : Set E} {V : Set F}

private lemma inverse_jet (o : IsOpen U) (w : IsOpen V)
    (a : ContDiffOn ℝ ∞ f U) (b : ContDiffOn ℝ ∞ g V) (m : MapsTo f U V)
    (l : LeftInvOn g f U) {x : E} (hx : x ∈ U) :
    LeftInverse (fderiv ℝ g (f x)) (fderiv ℝ f x) := by
  have eq : g ∘ f =ᶠ[𝓝 x] id := (eventually_mem_set.mpr (o.mem_nhds hx)).mono fun _ hy => l hy
  intro v
  rw [← ContinuousLinearMap.comp_apply,← fderiv_comp x
    ((b.contDiffAt (w.mem_nhds (m hx))).differentiableAt (by simp))
    ((a.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)),eq.fderiv_eq]
  simp

private lemma push_equation (o : IsOpen U) (w : IsOpen V)
    (a : ContDiffOn ℝ ∞ f U) (b : ContDiffOn ℝ ∞ g V)
    (m : MapsTo f U V) (n : MapsTo g V U) (l : LeftInvOn g f U) (j : LeftInvOn f g V)
    (s : M ⊆ U) {p : E} {r : E → ℝ} (h : p054_l20 ∞ M p r) :
    p054_l20 ∞ (f '' M) (f p) (r ∘ g) := by
  obtain ⟨hp,D,hd,op,dr,k⟩ := h
  have ov := b.continuousOn.isOpen_inter_preimage w op
  have inV : f p ∈ V ∩ g ⁻¹' D :=
    ⟨m (s hp),by rw [mem_preimage,l (s hp)]; exact mem_of_mem_nhds hd⟩
  refine ⟨mem_image_of_mem _ hp,_,ov.mem_nhds inV,ov,
    dr.comp (b.mono inter_subset_left) (fun _ hy => hy.2),?_⟩
  rintro y ⟨hy,yd⟩
  obtain ⟨ne,eq⟩ := k _ yd
  refine ⟨?_,?_⟩
  · have inv := inverse_jet o w a b m l (n hy)
    rw [j hy] at inv
    rw [fderiv_comp y ((dr.contDiffAt (op.mem_nhds yd)).differentiableAt (by simp))
      ((b.contDiffAt (w.mem_nhds hy)).differentiableAt (by simp))]
    intro bad
    apply ne
    ext v
    have t := DFunLike.congr_fun bad (fderiv ℝ f (g y) v)
    simpa only [ContinuousLinearMap.comp_apply,inv v,ContinuousLinearMap.zero_apply] using t
  · rw [comp_apply,← eq]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [l (s hx)]
    · exact fun e => ⟨_,e,j hy⟩

theorem proposition_2_2_6 (o : IsOpen U) (w : IsOpen V)
    (a : ContDiffOn ℝ ∞ f U) (b : ContDiffOn ℝ ∞ g V)
    (m : MapsTo f U V) (n : MapsTo g V U) (l : LeftInvOn g f U) (j : LeftInvOn f g V)
    (s : M ⊆ U) (h : definition_2_2_1 ∞ M) :
    definition_2_2_1 ∞ (f '' M) ∧ ∀ p ∈ M, Bijective (fderiv ℝ f p) ∧
      ∀ r, p054_l20 ∞ M p r → p054_l20 ∞ (f '' M) (f p) (r ∘ g) ∧
        ∀ t, p054_l20 ∞ (f '' M) (f p) t →
          BijOn (fderiv ℝ f p) (definition_2_2_3 r p) (definition_2_2_3 t (f p)) := by
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨r,hr⟩ := h p hp
    exact ⟨_,push_equation o w a b m n l j s hr⟩
  intro p hp
  have left := inverse_jet o w a b m l (s hp)
  have right := inverse_jet w o b a n j (m (s hp))
  rw [l (s hp)] at right
  refine ⟨⟨left.injective,right.surjective⟩,fun r hr =>
    ⟨push_equation o w a b m n l j s hr,fun t ht => ?_⟩⟩
  have back : MapsTo g (f '' M) M := by rintro _ ⟨x,hx,rfl⟩; rwa [l (s hx)]
  have inv := proposition_2_2_6_inclusion ht (show p054_l20 ∞ M (g (f p)) r by
    rwa [l (s hp)]) ((b.contDiffAt (w.mem_nhds (m (s hp)))).differentiableAt (by simp)) back
  rw [l (s hp)] at inv
  exact ⟨proposition_2_2_6_inclusion hr ht
    ((a.contDiffAt (o.mem_nhds (s hp))).differentiableAt (by simp)) (mapsTo_image _ _),
    left.injective.injOn,fun v hv => ⟨_,inv hv,right v⟩⟩
abbrev DiffeomorphicTangents := @proposition_2_2_6
end Real

section Complex
variable {n : ℕ} {U V M : Set (Space n)} {f g : Space n → Space n}

private lemma real_smooth (o : IsOpen U) (d : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ ∞ f U := by
  apply contDiffOn_pi.mpr
  intro i
  exact (proposition_1_1_3 o (of_joint o (differentiableOn_pi.mp d i))).1

theorem proposition_2_3_2 (o : IsOpen U) (w : IsOpen V) (d : definition_1_4_1 U V f g)
    (s : M ⊆ U) (h : definition_2_2_1 ∞ M) :
    definition_2_2_1 ∞ (f '' M) ∧ ∀ p ∈ M, Bijective (p063_l60 f p) ∧
      ∀ r t, p054_l20 ∞ M p r → p054_l20 ∞ (f '' M) (f p) t → ∀ anti,
        BijOn (p063_l60 f p) (p063_l03 anti '' p064_l110 r p)
          (p063_l03 anti '' p064_l110 t (f p)) := by
  obtain ⟨df,dg,m,n,l,j⟩ := d
  have a := (map_iff o).mp df
  have b := (map_iff w).mp dg
  have k := proposition_2_2_6 o w (real_smooth o a) (real_smooth w b) m n l j s h
  refine ⟨k.1,fun p hp => ?_⟩
  have b₀ := (k.2 p hp).1
  have bij : Bijective (p063_l60 f p) := by
    constructor
    · intro x y e
      exact Prod.ext (b₀.1 (congrArg Prod.fst e)) (b₀.1 (congrArg Prod.snd e))
    · rintro ⟨x,y⟩
      obtain ⟨u,hu⟩ := b₀.2 x
      obtain ⟨v,hv⟩ := b₀.2 y
      exact ⟨(u,v),Prod.ext hu hv⟩
  refine ⟨bij,fun r t hr ht anti => ?_⟩
  have dp := a.differentiableAt (o.mem_nhds (s hp))
  have dq := b.differentiableAt (w.mem_nhds (m (s hp)))
  have back : MapsTo g (f '' M) M := by rintro _ ⟨x,hx,rfl⟩; rwa [l (s hx)]
  have inv := proposition_2_3_2_inclusion ht
    (show p054_l20 ∞ M (g (f p)) r by rwa [l (s hp)]) dq back
  rw [l (s hp)] at inv
  have right := inverse_jet w o (real_smooth w b) (real_smooth o a) n j (m (s hp))
  rw [l (s hp),dp.fderiv_restrictScalars ℝ,dq.fderiv_restrictScalars ℝ] at right
  refine ⟨?_,bij.1.injOn,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,proposition_2_3_2_inclusion hr ht dp (mapsTo_image _ _) hv,
      (proposition_2_3_1 dp anti v).symm⟩
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨_,⟨_,inv hv,rfl⟩,?_⟩
    rw [proposition_2_3_1 dp]
    exact congrArg (p063_l03 anti) (right v)
abbrev BiholomorphicTypeTangents := @proposition_2_3_2

theorem p072_l10 (o : IsOpen U) (w : IsOpen V) (d : definition_1_4_1 U V f g)
    (s : M ⊆ V) (h : definition_2_2_1 ∞ M) :
    definition_2_2_1 ∞ (U ∩ f ⁻¹' M) ∧ ∀ p ∈ U ∩ f ⁻¹' M, ∀ r,
      p054_l20 ∞ M (f p) r → p054_l20 ∞ (U ∩ f ⁻¹' M) p (r ∘ f) ∧
        BijOn (p063_l60 f p) (p063_l03 false '' p064_l110 (r ∘ f) p)
          (p063_l03 false '' p064_l110 r (f p)) := by
  obtain ⟨df,dg,m,n,l,j⟩ := d
  have a := real_smooth o ((map_iff o).mp df)
  have b := real_smooth w ((map_iff w).mp dg)
  have eq : g '' M = U ∩ f ⁻¹' M := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨n (s hy),by rwa [mem_preimage,j (s hy)]⟩
    · exact fun t => ⟨_,t.2,l t.1⟩
  have smooth := (proposition_2_2_6 w o b a n m j l s h).1
  rw [eq] at smooth
  have image : f '' (U ∩ f ⁻¹' M) = M := by
    rw [← eq,image_image]
    exact Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; dsimp only; rw [j (s hx)]; exact hx)
      fun x hx => ⟨x,hx,j (s hx)⟩
  refine ⟨smooth,fun p hp r hr => ?_⟩
  have t := push_equation w o b a n m j l s hr
  rw [eq,l hp.1] at t
  have k := (proposition_2_3_2 o w ⟨df,dg,m,n,l,j⟩ inter_subset_left smooth).2 p hp
  exact ⟨t,k.2 _ _ t (by rwa [image]) false⟩
abbrev BiholomorphicLevelPullback := @p072_l10

-- A defining equation only uses the germ of its zero set.
private lemma sameLocalEquation {p : Space n} {M N : Set (Space n)} {r : Space n → ℝ}
    (h : p054_l20 ∞ M p r) (near : ∀ᶠ x in 𝓝 p, x ∈ M ↔ x ∈ N) :
    p054_l20 ∞ N p r := by
  obtain ⟨hp,B,hB,op,d,eq⟩ := h
  obtain ⟨C,hC,oc,pc⟩ := mem_nhds_iff.mp near
  refine ⟨near.self_of_nhds.mp hp,B ∩ C,inter_mem hB (oc.mem_nhds pc),op.inter oc,
    d.mono inter_subset_left,?_⟩
  rintro x ⟨xb,xc⟩
  exact ⟨(eq x xb).1,(show x ∈ M ↔ x ∈ N from hC xc).symm.trans (eq x xb).2⟩

private lemma orientedPullback {A B : Set (Space n)} {p : Space n} {s : Space n → ℝ}
    (a : IsOpen A) (b : p054_l25 B) (o : IsOpen U) (w : IsOpen V)
    (d : definition_1_4_1 U V f g) (hp : p ∈ U)
    (image : f '' (A ∩ U) = B ∩ V) (hs : oriented ∞ B (f p) s) :
    oriented ∞ A p (s ∘ f) := by
  have df := (map_iff o).mp d.1
  have dg := (map_iff w).mp d.2.1
  have m := d.2.2.1
  have l := d.2.2.2.2.1
  have j := d.2.2.2.2.2
  have inside (x) (hx : x ∈ U) : x ∈ A ↔ f x ∈ B := by
    constructor
    · intro h
      exact (image ▸ mem_image_of_mem f (show x ∈ A ∩ U from ⟨h,hx⟩) : f x ∈ B ∩ V).1
    · intro h
      obtain ⟨y,⟨hy,yu⟩,eq⟩ := (show f x ∈ f '' (A ∩ U) by rw [image]; exact ⟨h,m hx⟩)
      have same : y = x := by rw [← l yu,eq,l hx]
      rwa [← same]
  have closed (x) (hx : x ∈ U) : x ∈ closure A ↔ f x ∈ closure B := by
    rw [mem_closure_iff_nhds, mem_closure_iff_nhds]
    constructor
    · intro hxA C hc
      have pull := (df.continuousOn.continuousAt (o.mem_nhds hx)).preimage_mem_nhds hc
      obtain ⟨y,⟨hy,yu⟩,ya⟩ := hxA _ (inter_mem pull (o.mem_nhds hx))
      exact ⟨f y,hy,(inside y yu).mp ya⟩
    · intro hxB C hc
      have pre := dg.continuousOn.continuousAt (w.mem_nhds (m hx))
      have hc' : C ∈ 𝓝 (g (f x)) := by rwa [l hx]
      obtain ⟨y,⟨hy,yv⟩,yb⟩ := hxB _ (inter_mem (pre.preimage_mem_nhds hc') (w.mem_nhds (m hx)))
      obtain ⟨z,⟨za,zu⟩,rfl⟩ := (show y ∈ f '' (A ∩ U) by rw [image]; exact ⟨yb,yv⟩)
      exact ⟨z,by simpa only [mem_preimage,l zu] using hy,za⟩
  have restrictBoundary (y) (hy : y ∈ V) (r) (hr : oriented ∞ B y r) :
      p054_l20 ∞ (V ∩ frontier B) y r := by
    apply sameLocalEquation hr.1
    filter_upwards [w.mem_nhds hy] with z hz
    simp [hz]
  have localSmooth : definition_2_2_1 ∞ (V ∩ frontier B) := by
    rintro y ⟨hy,yb⟩
    obtain ⟨r,hr⟩ := b.2 y yb
    exact ⟨r,restrictBoundary y hy r hr⟩
  have pull := (p072_l10 o w d inter_subset_left localSmooth).2 p
    ⟨hp,m hp,hs.1.1⟩ s (restrictBoundary _ (m hp) s hs)
  constructor
  · apply sameLocalEquation pull.1
    filter_upwards [o.mem_nhds hp] with x hx
    simp [hx,m hx,frontier,a.interior_eq,b.1.interior_eq,closed x hx,inside x hx]
  · filter_upwards [o.mem_nhds hp,
      (df.continuousOn.continuousAt (o.mem_nhds hp)).eventually hs.2] with x hx h
    exact ⟨(inside x hx).trans h.1,(not_congr (closed x hx)).trans h.2⟩

-- This part of the invariance argument needs only the target
-- equation. It also works on a local coordinate patch.
private lemma chartLevi {B : Set (Space n)} {p : Space n} {s : Space n → ℝ}
    (o : IsOpen U) (w : IsOpen V) (hp : p ∈ U) (d : definition_1_4_1 U V f g)
    (hs : oriented ∞ B (f p) s) :
    leviIndex (s ∘ f) p = leviIndex s (f p) ∧
    ∀ strict, leviTest strict (s ∘ f) p ↔ leviTest strict s (f p) := by
  obtain ⟨df,dg,m,k,l,j⟩ := d
  have fhol := (map_iff o).mp df
  have ghol := (map_iff w).mp dg
  have fp := fhol.differentiableAt (o.mem_nhds hp)
  have gp := ghol.differentiableAt (w.mem_nhds (m hp))
  have left := inverse_jet o w (real_smooth o fhol) (real_smooth w ghol) m l hp
  have right := inverse_jet w o (real_smooth w ghol) (real_smooth o fhol) k j (m hp)
  rw [l hp] at right
  rw [fp.fderiv_restrictScalars ℝ,gp.fderiv_restrictScalars ℝ] at left right
  let D : Space n ≃ₗ[ℂ] Space n :=
    { (fderiv ℂ f p).toLinearMap with
      invFun := fderiv ℂ g (f p)
      left_inv := left
      right_inv := right }
  obtain ⟨_,W,hw,_,smooth,_⟩ := hs.1
  have regular : ContDiffOn ℂ ∞ f U :=
    contDiffOn_pi.mpr fun i => complex_smooth o (of_joint o (differentiableOn_pi.mp fhol i))
  have order : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hol : ContDiffAt ℂ 2 f p := (regular.contDiffAt (o.mem_nhds hp)).of_le order
  have twice : ContDiffAt ℝ 2 s (f p) := (smooth.contDiffAt hw).of_le order
  exact ((p071_l207 hol twice).2 D (fun _ => rfl)).2

-- Theorem 2.3.8. The coordinates need agree only on the indicated
-- neighborhoods. Both defining equations may be chosen independently.
theorem theorem_2_3_8 {A B : Set (Space n)} {p : Space n}
    (a : p054_l25 A) (b : p054_l25 B) (pa : p ∈ frontier A) (pb : f p ∈ frontier B)
    (o : IsOpen U) (w : IsOpen V) (hp : p ∈ U) (d : definition_1_4_1 U V f g)
    (image : f '' (A ∩ U) = B ∩ V) :
    (∀ r s, oriented ∞ A p r → oriented ∞ B (f p) s → leviIndex r p = leviIndex s (f p)) ∧
    ∀ strict, definition_2_3_5 strict A p ↔ definition_2_3_5 strict B (f p) := by
  have compare (r s) (hr : oriented ∞ A p r) (hs : oriented ∞ B (f p) s) :
      leviIndex r p = leviIndex s (f p) ∧ ∀ strict, leviTest strict r p ↔ leviTest strict s (f p) := by
    have pulled := orientedPullback a.1 b o w d hp image hs
    have intrinsic := (proposition_2_3_6 hr pulled).2.2
    have chain := chartLevi o w hp d hs
    exact ⟨intrinsic.1.trans chain.1,fun strict => (intrinsic.2 strict).trans (chain.2 strict)⟩
  refine ⟨fun r s hr hs => (compare r s hr hs).1,fun strict => ?_⟩
  constructor
  · rintro ⟨_,r,hr,test⟩
    obtain ⟨s,hs⟩ := b.2 _ pb
    exact ⟨b,s,hs,((compare r s hr hs).2 strict).mp test⟩
  · rintro ⟨_,s,hs,test⟩
    obtain ⟨r,hr⟩ := a.2 _ pa
    exact ⟨a,r,hr,((compare r s hr hs).2 strict).mpr test⟩

abbrev BiholomorphicLeviInvariance := @theorem_2_3_8

end Complex
section ShearedBall

open Metric

-- Apply the boundary pullback argument of Theorem 2.3.8 to a global
-- coordinate change on a Euclidean space. The radial equation gives
-- a particularly simple Levi test, even before restricting to tangents.
private lemma ballPullback {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (h : E ≃ₜ E)
    (forward : ContDiff ℂ ∞ h) (backward : ContDiff ℂ ∞ h.symm) :
    Bornology.IsBounded (h ⁻¹' ball 0 1) ∧ p066_l69 false (h ⁻¹' ball 0 1) := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have bounded : Bornology.IsBounded (h ⁻¹' ball 0 1) := by
    rw [← h.image_symm]
    exact ((isCompact_closedBall (0 : E) 1).image h.symm.continuous).isBounded.subset
      (image_mono ball_subset_closedBall)
  have equation (p) (hp : p ∈ frontier (h ⁻¹' ball 0 1)) :
      oriented ∞ (h ⁻¹' ball 0 1) p (radial ∘ h) := by
    rw [← h.preimage_frontier] at hp
    have target := p055_l11 (h p) hp
    have pull := push_equation isOpen_univ isOpen_univ (backward.restrict_scalars ℝ).contDiffOn
      (forward.restrict_scalars ℝ).contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _)
      (fun z _ => h.apply_symm_apply z) (fun z _ => h.symm_apply_apply z)
      (subset_univ _) target.1
    rw [h.symm_apply_apply,h.image_symm,h.preimage_frontier] at pull
    refine ⟨pull,?_⟩
    rw [← h.preimage_closure]
    exact h.continuous.continuousAt.eventually target.2
  have boundary : p054_l25 (h ⁻¹' ball 0 1) :=
    ⟨isOpen_ball.preimage h.continuous,fun p hp => ⟨_,equation p hp⟩⟩
  have connected : IsConnected (h ⁻¹' ball 0 1) :=
    h.isConnected_preimage.mpr ((convex_ball _ _).isConnected ⟨_,mem_ball_self one_pos⟩)
  refine ⟨bounded,⟨boundary.1,connected⟩,boundary,fun _ => bounded,fun p hp =>
    ⟨boundary,_,equation p hp,?_⟩⟩
  intro v _
  have order : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have radialSmooth : ContDiffAt ℝ 2 radial (h p) :=
    ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffAt
  rw [p066_l71,mixedHessianChain (forward.contDiffAt.of_le order) radialSmooth,p067_l03.2]
  exact sq_nonneg _

-- Write the shear as x ↦ x − 4a(x)²w with a(w) = 0. The first
-- coordinate is unchanged, so adding the same term is the inverse.
private def shear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : E →L[ℂ] ℂ) (w : E) (hw : a w = 0) : E ≃ₜ E where
  toFun x := x - (4 * a x ^ 2) • w
  invFun x := x + (4 * a x ^ 2) • w
  left_inv x := by simp [hw]
  right_inv x := by simp [hw]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma shearNonconvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : E →L[ℂ] ℂ) (v w : E) (av : a v = 1) (aw : a w = 0)
    (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) :
    ¬ Convex ℝ ((shear a w aw) ⁻¹' ball 0 1) := by
  let h := shear a w aw
  let u := (2 : ℂ)⁻¹ • v
  have coefficient : 4 * a u ^ 2 = 1 := by simp [u,av]; norm_num
  have small : ‖u‖ < 1 := by simp [u,norm_smul,nv]; norm_num
  have plus : u + w ∈ h ⁻¹' ball 0 1 := by
    change u + w - (4 * a (u + w) ^ 2) • w ∈ ball 0 1
    rw [map_add,aw,add_zero,coefficient,one_smul,add_sub_cancel_right,mem_ball,dist_zero_right]
    exact small
  have minus : -u + w ∈ h ⁻¹' ball 0 1 := by
    change -u + w - (4 * a (-u + w) ^ 2) • w ∈ ball 0 1
    rw [map_add,aw,add_zero,map_neg,neg_sq,coefficient,one_smul,add_sub_cancel_right,
      mem_ball,dist_zero_right,norm_neg]
    exact small
  intro convex
  have middle := convex plus minus (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have midpoint : (1/2 : ℝ) • (u + w) + (1/2 : ℝ) • (-u + w) = w := by module
  rw [midpoint] at middle
  change w - (4 * a w ^ 2) • w ∈ ball 0 1 at middle
  simp [aw,nw,mem_ball] at middle

theorem exercise_2_3_13 (n : ℕ) (hn : 2 ≤ n) :
    ∃ U : Set (EuclideanSpace ℂ (Fin n)),
      Bornology.IsBounded U ∧ p066_l69 false U ∧ ¬ Convex ℝ U := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have different : i ≠ j := by simp [i,j]
  let a : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := EuclideanSpace.proj i
  let v : EuclideanSpace ℂ (Fin n) := PiLp.single 2 i 1
  let w : EuclideanSpace ℂ (Fin n) := PiLp.single 2 j 1
  have av : a v = 1 := by change v i = 1; simp [v]
  have aw : a w = 0 := by change w i = 0; simp [w,different]
  have nv : ‖v‖ = 1 := by simp [v]
  have nw : ‖w‖ = 1 := by simp [w]
  let h := shear a w aw
  have forward : ContDiff ℂ ∞ h := by
    change ContDiff ℂ ∞ (fun x => x - (4 * a x ^ 2) • w)
    fun_prop
  have backward : ContDiff ℂ ∞ h.symm := by
    change ContDiff ℂ ∞ (fun x => x + (4 * a x ^ 2) • w)
    fun_prop
  obtain ⟨bounded,domain⟩ := ballPullback h forward backward
  exact ⟨_,bounded,domain,shearNonconvex a v w av aw nv nw⟩

abbrev NonconvexPseudoconvexShear := exercise_2_3_13

end ShearedBall

section ConvexCoordinates

variable {n : ℕ} {A U V : Set (Space n)} {p : Space n} {f g : Space n → Space n}

-- The domain in the new coordinates is a patch. The edges of the
-- coordinate neighborhood are irrelevant to its boundary germ at p.
private lemma coordinateDefiner {r : Space n → ℝ} (a : p054_l25 A)
    (o : IsOpen U) (w : IsOpen V) (hp : p ∈ U) (d : definition_1_4_1 U V f g)
    (hr : oriented ∞ A (f p) r) :
    oriented ∞ (U ∩ f ⁻¹' A) p (r ∘ f) := by
  have patch := ((map_iff o).mp d.1).continuousOn.isOpen_inter_preimage o a.1
  apply orientedPullback patch a o w d hp _ hr
  obtain ⟨_,_,m,k,_,right⟩ := d
  ext y
  constructor
  · rintro ⟨x,⟨⟨xu,xa⟩,_⟩,rfl⟩
    exact ⟨xa,m xu⟩
  · rintro ⟨ya,yv⟩
    exact ⟨g y,⟨⟨k yv,by rwa [mem_preimage,right yv]⟩,k yv⟩,right yv⟩

private lemma convexCoordinates {strict : Bool} (h : definition_2_3_5 strict A p) :
    ∃ U V f g r, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ definition_1_4_1 U V f g ∧
      f p = p ∧ oriented ∞ (U ∩ f ⁻¹' A) p r ∧ curvature strict r p := by
  obtain ⟨a,r,hr,positive⟩ := h
  obtain ⟨_,W,hw,_,smooth,regular⟩ := hr.1
  have order : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  obtain ⟨f,hol,fixed,first,bend⟩ := convexifyingCorrection ((smooth.contDiffAt hw).of_le order)
    (regular p (mem_of_mem_nhds hw)).1 positive
  have map : definition_1_3_4 univ f :=
    (map_iff isOpen_univ).mpr (hol.differentiable (by norm_num)).differentiableOn
  have jacobian : p031_l21 f p ≠ 0 := by
    rw [p031_l21,matrix_eq isOpen_univ map (mem_univ p),LinearMap.det_toMatrix', first]
    change LinearMap.det (LinearMap.id : Space n →ₗ[ℂ] Space n) ≠ 0
    simp
  obtain ⟨U,V,g,o,w,hp,_,_,chart⟩ := exercise_1_3_6 isOpen_univ map (mem_univ p) jacobian
  exact ⟨U,V,f,g,r ∘ f,o,w,hp,chart,fixed,coordinateDefiner a o w hp chart (by rwa [fixed]),bend⟩

-- Narasimhan's lemma. Retaining the last real square gives strict
-- curvature, and the unit-sphere argument keeps it strict nearby.
theorem lemma_2_3_10 (h : definition_2_3_5 true A p) :
    ∃ U V f g r, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ definition_1_4_1 U V f g ∧ f p = p ∧
      oriented ∞ (U ∩ f ⁻¹' A) p r ∧ curvature true r p ∧
      ∀ᶠ x in 𝓝 p, x ∈ frontier (U ∩ f ⁻¹' A) →
        oriented ∞ (U ∩ f ⁻¹' A) x r ∧ curvature true r x := by
  obtain ⟨U,V,f,g,r,o,w,hp,chart,fixed,definer,bend⟩ := convexCoordinates h
  exact ⟨U,V,f,g,r,o,w,hp,chart,fixed,definer,bend,orientedCurvatureOpen definer bend⟩

abbrev NarasimhanConvexification := @lemma_2_3_10

-- The exercise asks for the proof supplied above, including the
-- positive last square in the local second-order normal form.
abbrev exercise_2_3_15 := @lemma_2_3_10
abbrev StrongConvexifyingCoordinates := @exercise_2_3_15

-- The coordinate center q can be arbitrary. In the forward direction
-- we can even take q = p. Only the curvature at q is requested here.
theorem exercise_2_3_16 (a : p054_l25 A) (pa : p ∈ frontier A) :
    definition_2_3_5 false A p ↔
      ∃ U V f g r q, IsOpen U ∧ IsOpen V ∧ q ∈ U ∧ definition_1_4_1 U V f g ∧
        f q = p ∧ oriented ∞ (U ∩ f ⁻¹' A) q r ∧ curvature false r q := by
  constructor
  · intro positive
    obtain ⟨U,V,f,g,r,o,w,hp,d,fixed,hr,bend⟩ := convexCoordinates positive
    exact ⟨U,V,f,g,r,p,o,w,hp,d,fixed,hr,bend⟩
  · rintro ⟨U,V,f,g,r,q,o,w,hq,d,rfl,hr,bend⟩
    obtain ⟨s,hs⟩ := a.2 _ pa
    have pulled := coordinateDefiner a o w hq d hs
    have nonnegative := (exercise_2_2_4 hr pulled false).mp bend
    refine ⟨a,s,hs,((chartLevi o w hq d hs).2 false).mp ?_⟩
    intro v ne
    rw [p066_l71,p068_l03]
    exact mean_test (nonnegative _ v.property.1 ne) (nonnegative _ v.property.2 (J_ne ne))

abbrev PointwiseConvexCoordinates := @exercise_2_3_16

end ConvexCoordinates

section Peak

open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : Set E} {p : E} {r : E → ℝ}

-- On the unit sphere, an outward direction keeps positive slope and
-- a tangent direction keeps positive second derivative. The two tests
-- are uniform even if evaluated at different nearby points.
private lemma uniformSupport (h : oriented ∞ A p r) (hc : curvature true r p) :
    ∀ᶠ yz : E × E in 𝓝 (p,p), ∀ v ∈ sphere (0 : E) 1,
      fderiv ℝ r p v < 0 ∨ 0 < fderiv ℝ r yz.1 v ∨ 0 < p058_l58 r yz.2 v v := by
  obtain ⟨_,W,hw,_,d,_⟩ := h.1
  have dc : ContDiffAt ℝ 1 (fderiv ℝ r) p :=
    (d.contDiffAt hw).fderiv_right (WithTop.coe_le_coe.mpr le_top)
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro v hv
  rcases lt_trichotomy (fderiv ℝ r p v) 0 with neg | zero | pos
  · have c : ContinuousAt (fun z : (E × E) × E => fderiv ℝ r p z.2) ((p,p),v) := by fun_prop
    exact (c.eventually (gt_mem_nhds neg)).mono fun _ hz => Or.inl hz
  · have positive : 0 < p058_l58 r p v v := hc v zero (by intro e; simp [e] at hv)
    have c : ContinuousAt (fun z : (E × E) × E => p058_l58 r z.1.2 z.2 z.2) ((p,p),v) :=
      (((dc.continuousAt_fderiv (by simp)).comp
        (continuousAt_snd.comp continuousAt_fst)).clm_apply continuousAt_snd).clm_apply continuousAt_snd
    exact (c.eventually (lt_mem_nhds positive)).mono fun _ hz => Or.inr (Or.inr hz)
  · have c : ContinuousAt (fun z : (E × E) × E => fderiv ℝ r z.1.1 z.2) ((p,p),v) :=
      (dc.continuousAt.comp (continuousAt_fst.comp continuousAt_fst)).clm_apply continuousAt_snd
    exact (c.eventually (lt_mem_nhds pos)).mono fun _ hz => Or.inr (Or.inl hz)

-- If the segment ends in the closure, the mean value theorem first
-- finds a nonpositive slope. A second application rules out an
-- initially nonnegative slope, by the preceding uniform alternative.
private lemma strictSupport (h : oriented ∞ A p r) (hc : curvature true r p) :
    ∀ᶠ x in 𝓝 p, x ∈ closure A → x ≠ p → fderiv ℝ r p (x - p) < 0 := by
  obtain ⟨Y,hy,Z,hz,both⟩ := mem_nhds_prod_iff.mp (uniformSupport h hc)
  obtain ⟨⟨front,W,hw,op,d,eq⟩,side⟩ := h
  have base := (eq p (mem_of_mem_nhds hw)).2.mp front
  obtain ⟨ε,positive,inside⟩ := Metric.mem_nhds_iff.mp (inter_mem hw (inter_mem hy hz))
  filter_upwards [ball_mem_nhds p positive,side] with x hx sign
  intro closed ne
  let s := ‖x - p‖
  have hs : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let v := s⁻¹ • (x - p)
  have unit : ‖v‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]; exact inv_mul_cancel₀ hs.ne'
  let L (t : ℝ) := p + t • v
  have origin : L 0 = p := by simp [L]
  have endpoint : L s = x := by simp [L,v,smul_smul,hs.ne']
  have small (t) (ht : t ∈ Icc 0 s) : L t ∈ W ∩ (Y ∩ Z) := by
    apply inside
    rw [mem_ball,dist_eq_norm,show L t - p = t • v by simp [L],norm_smul,unit,mul_one,
      Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by simpa only [mem_ball,dist_eq_norm,s] using hx)
  have velocity (t : ℝ) : HasDerivAt L v t := by
    simpa [L] using ((hasDerivAt_id' t).smul_const v).const_add p
  let slope (t : ℝ) := fderiv ℝ r (L t) v
  have first (t) (ht : t ∈ Icc 0 s) : HasDerivAt (r ∘ L) (slope t) t :=
    ((d.contDiffAt (op.mem_nhds (small t ht).1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (velocity t)
  have second (t) (ht : t ∈ Icc 0 s) : HasDerivAt slope (p058_l58 r (L t) v v) t := by
    have grad : ContDiffAt ℝ 1 (fderiv ℝ r) (L t) :=
      (d.contDiffAt (op.mem_nhds (small t ht).1)).fderiv_right (WithTop.coe_le_coe.mpr le_top)
    have along := grad.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t (velocity t)
    simpa [slope,Function.comp_def,p058_l58] using along.clm_apply (hasDerivAt_const t v)
  obtain ⟨t,ht,step⟩ := exists_hasDerivAt_eq_slope (r ∘ L) slope hs
    (fun y hy => (first y hy).continuousAt.continuousWithinAt)
    (fun y hy => first y (Ioo_subset_Icc_self hy))
  have nonpos : slope t ≤ 0 := by
    rw [step,comp_apply,comp_apply,origin,endpoint,base,sub_zero,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt fun e => sign.2.mpr e closed) hs.le
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2.le
  obtain ⟨u,hu,next⟩ := exists_hasDerivAt_eq_slope slope (fun y => p058_l58 r (L y) v v) ht.1
    (fun y hy => (second y (sub hy)).continuousAt.continuousWithinAt)
    (fun y hy => second y (sub (Ioo_subset_Icc_self hy)))
  have pair : (L t,L u) ∈ Y ×ˢ Z :=
    ⟨(small _ (Ioo_subset_Icc_self ht)).2.1,(small _ (sub (Ioo_subset_Icc_self hu))).2.2⟩
  have outward : fderiv ℝ r p v < 0 := by
    rcases both pair v (by simpa using unit) with inward | pos | bend
    · exact inward
    · exact False.elim (nonpos.not_gt pos)
    · have increase : 0 < (slope t - slope 0) / (t - 0) := next ▸ bend
      rw [lt_div_iff₀ (by linarith [ht.1]),zero_mul] at increase
      have less := sub_pos.mp increase
      have start := less.trans_le nonpos
      simpa only [slope,origin] using start
  rw [show x - p = s • v by simp [v,smul_smul,hs.ne'],map_smul,smul_eq_mul]
  exact mul_neg_of_pos_of_neg hs outward

-- Exercise 2.3.18. Exponentiate the complex extension of the supporting
-- covector and compose with the inverse of the convexifying chart.
theorem exercise_2_3_18 {n : ℕ} {U : Set (Space n)} {p : Space n}
    (positive : definition_2_3_5 true U p) : p077_l33 U p := by
  obtain ⟨V,W,f,g,r,o,w,hp,chart,fixed,definer,bend,_⟩ := lemma_2_3_10 positive
  obtain ⟨_,dg,m,k,left,right⟩ := chart
  have pw : p ∈ W := fixed ▸ m hp
  have gp : g p = p := by simpa only [fixed] using left hp
  have hol := (map_iff w).mp dg
  have near := strictSupport definer bend
  have hg := hol.continuousOn.continuousAt (w.mem_nhds pw)
  have support := hg.eventually (show ∀ᶠ x in 𝓝 (g p), _ from by rw [gp]; exact near)
  obtain ⟨B,sub,op,pb⟩ := _root_.mem_nhds_iff.mp (inter_mem (w.mem_nhds pw) support)
  have localHol : DifferentiableOn ℂ g B := hol.mono (fun _ hy => (sub hy).1)
  let D : Space n →L[ℂ] ℂ := StrongDual.extendRCLike (fderiv ℝ r p)
  refine ⟨B,op.mem_nhds pb,op,fun z => Complex.exp (D (g z - p)),by fun_prop,by simp [gp],?_⟩
  rintro z ⟨⟨zb,closed⟩,ne⟩
  obtain ⟨zw,s⟩ := sub zb
  have image : g z ∈ closure (V ∩ f ⁻¹' U) := by
    rw [mem_closure_iff_nhds]
    intro C hc
    have pre := (hol.continuousOn.continuousAt (w.mem_nhds zw)).preimage_mem_nhds hc
    obtain ⟨y,⟨yc,yw⟩,yu⟩ := mem_closure_iff_nhds.mp closed _ (inter_mem pre (w.mem_nhds zw))
    exact ⟨g y,yc,k yw,by rwa [mem_preimage,right yw]⟩
  have different : g z ≠ p := by
    intro e
    apply ne
    rw [← right zw,e,fixed]
    rfl
  rw [Complex.norm_exp,Real.exp_lt_one_iff]
  have real (v) : (D v).re = fderiv ℝ r p v := by
    change ((fderiv ℝ r p v : ℂ) - Complex.I * (fderiv ℝ r p (Complex.I • v) : ℂ)).re = _
    simp
  rw [real]
  exact s image different

abbrev StrongLeviPeak := @exercise_2_3_18

end Peak

section SimpleSupport

open Complex
variable {n : ℕ} {U W : Set (Space n)} {p : Space n} {r : Space n → ℝ}

-- At a local minimum along a real line, the first variation vanishes
-- and the second is nonnegative.
private lemma minimumOnLine (smooth : ContDiffAt ℝ 2 r p) (v : Space n)
    (minimum : ∀ᶠ t : ℝ in 𝓝 0, r p ≤ r (p + t • v)) :
    fderiv ℝ r p v = 0 ∧ 0 ≤ p058_l58 r p v v := by
  let line (t : ℝ) := p + t • v
  have origin : line 0 = p := by simp [line]
  have velocity (t : ℝ) : HasDerivAt line v t := by
    simpa [line] using ((hasDerivAt_id' t).smul_const v).const_add p
  have approaches : Tendsto line (𝓝 0) (𝓝 p) := origin ▸ (velocity 0).continuousAt
  have first : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (r ∘ line) (fderiv ℝ r (line t) v) t := by
    filter_upwards [approaches.eventually (smooth.eventually (by simp))] with t ht
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (velocity t)
  have localMin : IsLocalMin (r ∘ line) 0 := by simpa [IsLocalMin,IsMinFilter,line] using minimum
  have stationary := localMin.deriv_eq_zero
  constructor
  · simpa only [origin,stationary] using first.self_of_nhds.deriv.symm
  · have grad : ContDiffAt ℝ 1 (fderiv ℝ r) (line 0) := by
      rw [origin]
      exact smooth.fderiv_right (by norm_num)
    have along := grad.differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 (velocity 0)
    have evaluated : HasDerivAt (fun t => fderiv ℝ r (line t) v) (p058_l58 r p v v) 0 := by
      simpa [Function.comp_def,p058_l58,origin] using along.clm_apply (hasDerivAt_const 0 v)
    have second : HasDerivAt (deriv (r ∘ line)) (p058_l58 r p v v) 0 :=
      evaluated.congr_of_eventuallyEq (first.mono fun _ ht => ht.deriv)
    by_contra! neg
    have upper := isLocalMax_of_deriv_deriv_neg (second.deriv.trans_lt neg) stationary
      first.self_of_nhds.continuousAt
    have constant : r ∘ line =ᶠ[𝓝 0] fun _ => (r ∘ line) 0 :=
      (upper.and localMin).mono fun _ h => h.1.antisymm h.2
    have zero := constant.deriv.deriv_eq
    rw [second.deriv] at zero
    simp at zero
    exact neg.ne zero

-- A rank-one change of coordinates straightens the simple zero.
-- It replaces the linear functional D by f and fixes the other
-- coordinates. Its inverse parametrizes the level set on ker D.
private lemma straightenSupport {f : Space n → ℂ} (hol : ContDiffAt ℂ 2 f p)
    (zero : f p = 0) (regular : fderiv ℂ f p ≠ 0) :
    ∃ G : Space n → Space n, G p = p ∧ ContDiffAt ℂ 2 G p ∧
      fderiv ℂ G p = ContinuousLinearMap.id ℂ (Space n) ∧
      ∀ᶠ x in 𝓝 p, f (G x) = fderiv ℂ f p (x - p) := by
  let D := fderiv ℂ f p
  have nonzero : D.toLinearMap ≠ 0 := fun e => regular
    (ContinuousLinearMap.ext fun x => DFunLike.congr_fun e x)
  obtain ⟨b,unit⟩ := LinearMap.surjective nonzero 1
  change D b = 1 at unit
  let F (x : Space n) := x + (f x - D (x - p)) • b
  have fixed : F p = p := by simp [F,zero]
  have projection (x) : D (F x - p) = f x := by simp [F,unit]; ring
  have smooth : ContDiffAt ℂ 2 F p := by unfold F; fun_prop
  let identity := ContinuousLinearEquiv.refl ℂ (Space n)
  have first : HasFDerivAt F (identity : Space n →L[ℂ] Space n) p := by
    have df : HasFDerivAt f D p := (hol.differentiableAt (by norm_num)).hasFDerivAt
    have dl : HasFDerivAt (fun x => D (x-p)) D p := by
      simpa only [map_sub] using (D.hasFDerivAt (x := p)).sub_const (D p)
    simpa [F,Pi.add_def,identity] using!
      (hasFDerivAt_id p (𝕜 := ℂ)).add ((df.sub dl).smul_const b)
  have strict := smooth.hasStrictFDerivAt' first (by norm_num)
  let G := smooth.localInverse first (by norm_num)
  have fixedG : G p = p := by simpa [G,fixed] using! strict.localInverse_apply_image
  have regularG : ContDiffAt ℂ 2 G p := by
    simpa only [fixed] using smooth.to_localInverse first (by norm_num)
  have firstG : HasFDerivAt G (ContinuousLinearMap.id ℂ (Space n)) p := by
    simpa [G,fixed,identity] using! strict.to_localInverse.hasFDerivAt
  have inverse : ∀ᶠ x in 𝓝 p, F (G x) = x := by
    simpa only [fixed] using! strict.eventually_right_inverse
  refine ⟨G,fixedG,regularG,firstG.fderiv,?_⟩
  filter_upwards [inverse] with x hx
  rw [← projection,hx]

-- A complex hyperplane in the real tangent is the whole complex
-- tangent. Otherwise that hyperplane and one complex tangent vector
-- would already span the ambient space.
private lemma kernelContainsTangents (D : Space n →L[ℂ] ℂ) (regular : fderiv ℝ r p ≠ 0)
    (included : ∀ v, D v = 0 → fderiv ℝ r p v = 0)
    (v) (hv : v ∈ p064_l110 r p) : D v = 0 := by
  by_contra ne
  apply regular
  ext x
  let c := D x / D v
  have inKernel : D (x - c • v) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne,sub_self]
  have split : c • v = c.re • v + c.im • I • v := by
    rw [← Complex.coe_smul,← Complex.coe_smul,← mul_smul,← add_smul,re_add_im]
  have vanish := included _ inKernel
  rw [map_sub,split,map_add,map_smul,map_smul,hv.1,hv.2] at vanish
  simpa using vanish

theorem exercise_2_3_19 (smooth : p054_l25 U) (boundary : p ∈ frontier U)
    {f : Space n → ℂ} (near : W ∈ 𝓝 p) (hol : DifferentiableOn ℂ f W)
    (regular : fderiv ℂ f p ≠ 0) (zero : f p = 0)
    (avoids : ∀ x ∈ W ∩ U, f x ≠ 0) : definition_2_3_5 false U p := by
  obtain ⟨r,definer⟩ := smooth.2 p boundary
  obtain ⟨d,nonzero,vanish,_⟩ := local_data definer.1
  obtain ⟨B,sub,op,pb⟩ := mem_nhds_iff.mp near
  have order : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have twice : ContDiffAt ℂ 2 f p :=
    ((complex_smooth op (of_joint op (hol.mono sub))).contDiffAt (op.mem_nhds pb)).of_le order
  obtain ⟨G,fixed,chart,first,straight⟩ := straightenSupport twice zero regular
  have atImage : ContDiffAt ℝ 2 r (G p) := by rw [fixed]; exact d.of_le order
  have pull : ContDiffAt ℝ 2 (r ∘ G) p := atImage.comp p (chart.restrict_scalars ℝ)
  have variation (v : Space n) (ker : fderiv ℂ f p v = 0) :
      fderiv ℝ r p v = 0 ∧ 0 ≤ p058_l58 (r ∘ G) p v v := by
    have line : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
      simpa using (show Continuous (fun t : ℝ => p + t • v) by fun_prop).continuousAt (x := 0)
        |>.tendsto
    have image : Tendsto (fun t : ℝ => G (p + t • v)) (𝓝 0) (𝓝 p) :=
      (show Tendsto G (𝓝 p) (𝓝 p) by simpa only [fixed] using chart.continuousAt.tendsto).comp line
    have minimum : ∀ᶠ t : ℝ in 𝓝 0, (r ∘ G) p ≤ (r ∘ G) (p + t • v) := by
      filter_upwards [line.eventually straight,image.eventually definer.2,
        image.eventually (eventually_mem_set.mpr near)] with t eq side inside
      rw [comp_apply,comp_apply,fixed,vanish]
      apply le_of_not_gt
      intro neg
      apply avoids _ ⟨inside,side.1.mpr neg⟩
      rw [eq,add_sub_cancel_left,← Complex.coe_smul,map_smul,ker,smul_zero]
    obtain ⟨tangent,nonnegative⟩ := minimumOnLine pull v minimum
    rw [((atImage.differentiableAt (by norm_num)).hasFDerivAt.comp p
      ((chart.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ)).fderiv,
      fixed,first] at tangent
    exact ⟨tangent,nonnegative⟩
  refine ⟨smooth,r,definer,?_⟩
  intro v _
  have ker := kernelContainsTangents (fderiv ℂ f p) nonzero
    (fun x hx => (variation x hx).1) v.val v.property
  have nonnegative : 0 ≤ (p066_l90 (r ∘ G) p v.val v.val).re := by
    rw [p068_l03]
    exact div_nonneg (add_nonneg (variation _ ker).2
      (variation _ (by rw [map_smul,ker,smul_zero])).2) (by norm_num)
  rw [mixedHessianChain chart atImage,fixed,first] at nonnegative
  exact nonnegative

abbrev SimpleHolomorphicSupport := @exercise_2_3_19

end SimpleSupport

section NegativeDirection

open Complex Metric
variable {n : ℕ} {A : Set (Space n)} {p v : Space n} {r : Space n → ℝ}

-- Once the pure terms vanish, the quadratic part on this line is
-- a negative multiple of |z|². Check real and imaginary parts of
-- the pure block separately.
private lemma negativeRotations (smooth : ContDiffAt ℝ 2 r p)
    (tangent : v ∈ p064_l110 r p) (pure : pureHessian r p v v = 0)
    (negative : (p066_l90 r p v v).re < 0) :
    ∀ z ∈ sphere (0 : ℂ) 1, fderiv ℝ r p (z • v) = 0 ∧
      p058_l58 r p (z • v) (z • v) < 0 := by
  have symm : p058_l58 r p v (I • v) = p058_l58 r p (I • v) v :=
    smooth.isSymmSndFDerivAt (by simp) v (I • v)
  have re := congrArg Complex.re pure
  have im := congrArg Complex.im pure
  simp [pureHessian,p067_l08,p063_l03,symm] at re im
  rw [p068_l03] at negative
  have same : p058_l58 r p (I • v) (I • v) = p058_l58 r p v v := by linarith
  have off : p058_l58 r p (I • v) v = 0 := by linarith
  intro z hz
  have split : z • v = z.re • v + z.im • I • v := by
    rw [← Complex.coe_smul,← Complex.coe_smul,← mul_smul,← add_smul,re_add_im]
  have unit : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply,normSq_eq_norm_sq,show ‖z‖ = 1 by simpa using hz,one_pow]
  rw [split]
  constructor
  · rw [map_add,map_smul,map_smul,tangent.1,tangent.2,smul_zero,smul_zero,add_zero]
  · have neg : p058_l58 r p v v < 0 := by linarith
    simp [smul_eq_mul,symm,off,same]
    nlinarith [congrArg (fun x => x * p058_l58 r p v v) unit]

-- A uniform second derivative test on all radial segments, including
-- their endpoints. This gives the closed disc used in the translation.
private lemma contactRadius (definer : oriented ∞ A p r) (tangent : v ∈ p064_l110 r p)
    (pure : pureHessian r p v v = 0) (negative : (p066_l90 r p v v).re < 0) :
    ∃ R > 0, ∀ z ∈ closedBall (0 : ℂ) R, z ≠ 0 → p + z • v ∈ A := by
  obtain ⟨smooth,_,base,_⟩ := local_data definer.1
  have order : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have regular := smooth.of_le order
  have rotations := negativeRotations regular tangent pure negative
  let L (t : ℝ) (z : ℂ) := p + t • (z • v)
  have uniform : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ sphere (0 : ℂ) 1,
      ContDiffAt ℝ 2 r (L t z) ∧ (L t z ∈ A ↔ r (L t z) < 0) ∧
      p058_l58 r (L t z) (z • v) (z • v) < 0 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro z hz
    let point (x : ℝ × ℂ) := L x.1 x.2
    let direction (x : ℝ × ℂ) := x.2 • v
    have origin : point (0,z) = p := by simp [point,L]
    have approach : Tendsto point (𝓝 (0,z)) (𝓝 p) := by
      rw [← origin]
      exact (show Continuous point by unfold point L; fun_prop).continuousAt.tendsto
    have grad : ContDiffAt ℝ 1 (fderiv ℝ r) p := regular.fderiv_right (by norm_num)
    have dc : ContinuousAt direction (0,z) := by unfold direction; fun_prop
    have test : ContinuousAt (fun x => p058_l58 r (point x) (direction x) (direction x)) (0,z) := by
      have H := (grad.continuousAt_fderiv (by simp)).tendsto.comp approach
      rw [← origin] at H
      exact (ContinuousAt.clm_apply H dc).clm_apply dc
    have neg : p058_l58 r (point (0,z)) (direction (0,z)) (direction (0,z)) < 0 := by
      rw [origin]; exact (rotations z hz).2
    filter_upwards [approach.eventually (regular.eventually (by simp)),
      approach.eventually definer.2,test.eventually (gt_mem_nhds neg)] with x a b c
    exact ⟨a,b.1,c⟩
  obtain ⟨R,pos,around⟩ := Metric.mem_nhds_iff.mp uniform
  refine ⟨R/2,by positivity,?_⟩
  intro x hx ne
  let t := ‖x‖
  let z : ℂ := (t : ℂ)⁻¹ * x
  have ht : 0 < t := norm_pos_iff.mpr ne
  have hz : z ∈ sphere (0 : ℂ) 1 := by
    simp [z,t,ne]
  have info (u : ℝ) (hu : u ∈ Icc 0 t) := around (show u ∈ ball (0 : ℝ) R from by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hu.1]
    have h : t ≤ R/2 := by simpa [t] using hx
    linarith [hu.2]) z hz
  let ray (u : ℝ) := L u z
  let slope (u : ℝ) := fderiv ℝ r (ray u) (z • v)
  have velocity (u) : HasDerivAt ray (z • v) u := by
    simpa [ray,L] using ((hasDerivAt_id' u).smul_const (z • v)).const_add p
  have first (u) (hu : u ∈ Icc 0 t) : HasDerivAt (r ∘ ray) (slope u) u :=
    ((info u hu).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u (velocity u)
  have second (u) (hu : u ∈ Icc 0 t) :
      HasDerivAt slope (p058_l58 r (ray u) (z • v) (z • v)) u := by
    have grad : ContDiffAt ℝ 1 (fderiv ℝ r) (ray u) := (info u hu).1.fderiv_right (by norm_num)
    have along := grad.differentiableAt_one.hasFDerivAt.comp_hasDerivAt u (velocity u)
    simpa [slope,Function.comp_def,p058_l58] using along.clm_apply (hasDerivAt_const u (z • v))
  have decreasing : StrictAntiOn slope (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) fun u hu =>
      (second u hu).continuousAt.continuousWithinAt
    intro u hu
    rw [(second u (interior_subset hu)).deriv]
    exact (info u (interior_subset hu)).2.2
  have falls : StrictAntiOn (r ∘ ray) (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) fun u hu =>
      (first u hu).continuousAt.continuousWithinAt
    intro u hu
    rw [(first u (interior_subset hu)).deriv]
    have start : slope 0 = 0 := by simpa [slope,ray,L] using (rotations z hz).1
    rw [← start]
    exact decreasing (left_mem_Icc.mpr ht.le) (interior_subset hu) (by rw [interior_Icc] at hu; exact hu.1)
  have lower := falls (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  have endpoint : L t z = p + x • v := by
    unfold L
    rw [← Complex.coe_smul,← mul_smul,show (t : ℂ) * z = x by
      unfold z; rw [← mul_assoc,mul_inv_cancel₀ (ofReal_ne_zero.mpr ht.ne'),one_mul]]
  rw [← endpoint]
  exact (info t (right_mem_Icc.mpr ht.le)).2.1.mpr (by simpa [ray,L,base] using lower)

-- For the selected line, only the pure block must be removed.
-- We may take the coordinates inside any prescribed neighborhood.
lemma contactCoordinates {W : Set (Space n)} (near : W ∈ 𝓝 p) (smooth : p054_l25 A)
    (definer : oriented ∞ A p r) (tangent : v ∈ p064_l110 r p)
    (negative : (p066_l90 r p v v).re < 0) :
    ∃ U V f g h, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ definition_1_4_1 U V f g ∧
      f p = p ∧ MapsTo f U W ∧ oriented ∞ (U ∩ f ⁻¹' A) p h ∧
      v ∈ p064_l110 h p ∧
      ∃ R > 0, ∀ z ∈ closedBall (0 : ℂ) R, z ≠ 0 → p + z • v ∈ U ∩ f ⁻¹' A := by
  obtain ⟨d,regular,_,_⟩ := local_data definer.1
  have order : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  obtain ⟨f,_,hol,fixed,first,_,_,blocks⟩ := exercise_2_3_12 (d.of_le order) regular
  obtain ⟨B,sub,op,hp⟩ := _root_.mem_nhds_iff.mp near
  have domain := op.preimage hol.continuous
  have base : p ∈ f ⁻¹' B := by rwa [mem_preimage,fixed]
  have map := (map_iff domain).mpr hol.differentiableOn
  have determinant : p031_l21 f p ≠ 0 := by
    rw [p031_l21,matrix_eq domain map base,LinearMap.det_toMatrix',first]
    change LinearMap.det (LinearMap.id : Space n →ₗ[ℂ] Space n) ≠ 0
    simp
  obtain ⟨U,V,g,o,w,pu,_,small,chart⟩ := exercise_1_3_6 domain map base determinant
  have pull := coordinateDefiner smooth o w pu chart (show oriented ∞ A (f p) r by rwa [fixed])
  have old : ContDiffAt ℝ 2 r (f p) := by rw [fixed]; exact d.of_le order
  have unchanged : fderiv ℝ (r ∘ f) p = fderiv ℝ r p := by
    rw [((old.differentiableAt (by norm_num)).hasFDerivAt.comp p
      ((hol p).hasFDerivAt.restrictScalars ℝ)).fderiv,fixed,first]
    rfl
  have ht : v ∈ p064_l110 (r ∘ f) p := by simpa [p064_l110,unchanged] using tangent
  obtain ⟨pure,_,mixed⟩ := blocks v v
  exact ⟨U,V,f,g,r ∘ f,o,w,pu,chart,fixed,fun _ hx => sub (small hx),pull,ht,
    contactRadius pull ht pure (by rwa [mixed])⟩

end NegativeDirection

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02

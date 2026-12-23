import Kinsey.TopologyOfSurfaces.Chapter10.Rooms

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter03 Chapter04 Chapter07 Set Topology Metric
open scoped Classical
noncomputable section

private def slide (t : I) (x : Solid 3) (p : Room) : Room :=
  (p.1,p.2.1,p.2.2 * unitInterval.symm (t * unitInterval.symm ⟨‖x.val‖,norm_nonneg _,bound x⟩))

private lemma ceiling (p : Room) (hp : p.2.2 = 1) : ¬ RoundAt 3 p := by
  rintro h
  obtain ⟨U,hU,hu,⟨e⟩⟩ := (p071_l04 p).mp h
  let c := e ⟨p,hu⟩
  let j (x : Solid 3) := (e.symm (c+x.val)).val
  have hj : Continuous j := continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_const.add continuous_subtype_val))
  let H (a : I × Solid 3) := slide a.1 a.2 (j a.2)
  have hc : Continuous H := by
    have h' := hj.comp (continuous_snd (X := I))
    have hn : Continuous fun a : I × Solid 3 =>
        (⟨‖a.2.val‖,norm_nonneg _,bound a.2⟩ : I) :=
      (continuous_subtype_val.comp continuous_snd).norm.subtype_mk _
    exact h'.fst.prodMk (h'.snd.fst.prodMk (h'.snd.snd.mul
      (unitInterval.continuous_symm.comp (continuous_fst.mul
        (unitInterval.continuous_symm.comp hn)))))
  letI : CompactSpace (Solid 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨V,W,hV,_,hv,hw,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:I))) (isCompact_univ (X := Solid 3)) (hU.preimage hc)
    (by
      rintro ⟨t,x⟩ ⟨ht,_⟩
      change t = 0 at ht
      subst t
      simpa [H,slide,j] using (e.symm (c+x.val)).property)
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hV 0 (hv (mem_singleton _))
  let t : I := ⟨min (δ/2) 1,by exact ⟨le_min (by positivity) zero_le_one,min_le_right _ _⟩⟩
  have ht : 0 < t.val := lt_min (by positivity) one_pos
  have htV : t ∈ V := by
    apply hball
    rw [mem_ball,Subtype.dist_eq,Real.dist_eq]
    change |t.val - 0| < δ
    rw [sub_zero,abs_of_pos ht]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let k (x : Solid 3) : U := ⟨H (t,x),hsub (show (t,x) ∈ V ×ˢ W from ⟨htV,hw trivial⟩)⟩
  have ck : Continuous k := (hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  let d (x : Solid 3) := e (k x) - c
  have cd : Continuous d := (e.continuous.comp ck).sub continuous_const
  have rim (z : Skin 3) : d (includeSkin z) = z.val := by
    have b : (⟨‖(includeSkin z).val‖,norm_nonneg _,bound _⟩ : I) = 1 :=
      Subtype.ext (unit z)
    have hk : k (includeSkin z) = e.symm (c+z.val) := by
      apply Subtype.ext
      change slide t (includeSkin z) (j _) = _
      rw [slide,b,unitInterval.symm_one,mul_zero,unitInterval.symm_zero,mul_one]
      rfl
    unfold d
    rw [hk,e.apply_symm_apply,add_sub_cancel_left]
  have nz (x : Solid 3) : d x ≠ 0 := by
    intro hz
    have eq : k x = ⟨p,hu⟩ := e.injective (sub_eq_zero.mp hz)
    have top : (k x).val.2.2 = 1 := (congrArg (fun y : U => y.val.2.2) eq).trans hp
    let r : I := ⟨‖x.val‖,norm_nonneg _,bound x⟩
    have le : (1:I) ≤ unitInterval.symm (t * unitInterval.symm r) := by
      rw [← top]
      exact unitInterval.mul_le_right
    have hr : r = 1 := by
      have h0 := unitInterval.symm_eq_one.mp (le_antisymm le_top le)
      exact unitInterval.symm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
        (fun ht0 => ht.ne' (congrArg Subtype.val ht0)))
    have norm : ‖x.val‖ = 1 := congrArg Subtype.val hr
    have hx : d x = x.val := rim ⟨x.val,mem_sphere_zero_iff_norm.mpr norm⟩
    exact norm_ne_zero_iff.mp (by rw [norm]; exact one_ne_zero) (hx.symm.trans hz)
  apply theorem_10_1 2
  refine ⟨fun x => ⟨‖d x‖⁻¹ • d x,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) (nz x))⟩,
    ((cd.norm.inv₀ fun x => norm_ne_zero_iff.mpr (nz x)).smul cd).subtype_mk _,fun z => ?_⟩
  apply Subtype.ext
  change ‖d (includeSkin z)‖⁻¹ • d (includeSkin z) = z.val
  rw [rim,unit,inv_one,one_smul]

def exposed (p : Room) := p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2.1 ≠ 0 ∧ p.2.1 ≠ 1 ∧ p.2.2 ≠ 0
abbrev Assembly (r : Room → Room → Prop) := Quotient (Relation.EqvGen.setoid r)

private lemma uncovered (r : Room → Room → Prop)
    (h : ∀ x y, r x y → ¬ exposed x ∧ ¬ exposed y) : ¬ Manifold 3 (Assembly r) := by
  intro hm
  letI : Setoid Room := Relation.EqvGen.setoid r
  let q : Room → Assembly r := Quotient.mk'
  let W := {p | exposed p}
  have hw : IsOpen W := (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun continuous_snd.fst continuous_const).inter
    ((isOpen_ne_fun continuous_snd.fst continuous_const).inter
      (isOpen_ne_fun continuous_snd.snd continuous_const))))
  let tag (p : Room) := if exposed p then some p else none
  have inc : Relation.EqvGen.setoid r ≤ Setoid.ker tag :=
    Setoid.eqvGen_le fun x y hr => by
      change tag x = tag y
      simp [tag,(h x y hr).1,(h x y hr).2]
  have only (x : W) (y : Room) (e : q x.val = q y) : x.val = y := by
    have a : tag x.val = tag y := inc (Quotient.exact e)
    by_cases hy : exposed y <;> simp [tag,show exposed x.val from x.property,hy] at a
    exact a
  let j : W → Assembly r := q ∘ Subtype.val
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have emb : IsOpenEmbedding j := by
    refine .of_continuous_injective_isOpenMap (hq.continuous.comp continuous_subtype_val)
      (fun x y e => Subtype.ext (only x y e)) ?_
    intro S hS
    have e : q ⁻¹' (j '' S) = Subtype.val '' S := by
      ext y
      exact ⟨fun ⟨x,hx,he⟩ => ⟨x,hx,only x y he⟩,
        fun ⟨x,hx,he⟩ => ⟨x,hx,congrArg q he⟩⟩
    rw [← hq.isCoinducing.isOpen_preimage,e]
    exact hw.isOpenMap_subtype_val _ hS
  let mid : I := ⟨1/2,by norm_num⟩
  have a : mid ≠ 0 := fun h => by have := congrArg Subtype.val h; norm_num [mid] at this
  have b : mid ≠ 1 := fun h => by have := congrArg Subtype.val h; norm_num [mid] at this
  let x : W := ⟨(mid,mid,1),a,b,a,b,one_ne_zero⟩
  have rx : RoundAt 3 x := by
    obtain ⟨e,he,_⟩ := emb.isLocalHomeomorph x
    exact transportChart e he (hm.2 _)
  obtain ⟨e,he,eq⟩ := hw.isOpenEmbedding_subtypeVal.isLocalHomeomorph x
  have rr := transportChart e.symm (e.map_source he) (n := 3) (by rw [e.left_inv he]; exact rx)
  rw [← eq] at rr
  exact ceiling x.val rfl rr

/-- The last generator is on the *same* lower face on both sides. -/
inductive Seams (a b c : I → I → Square) : Room → Room → Prop
  | front (y z : I) : Seams a b c (1,y,z) (0,a y z)
  | right (x z : I) : Seams a b c (x,1,z) ((b x z).1,0,(b x z).2)
  | floor (x y : I) : Seams a b c (x,y,0) ((c x y).1,(c x y).2,0)

private lemma noChart (a b c : I → I → Square) : ¬ Manifold 3 (Assembly (Seams a b c)) := by
  apply uncovered
  intro x y h
  cases h <;> simp [exposed]

def swap (x y : I) := (y,x)
def both (x y : I) := (unitInterval.symm x,unitInterval.symm y)
def first (x y : I) := (unitInterval.symm x,y)

theorem exercise_10_9_1 : ¬ Manifold 3 (Assembly (Seams swap swap swap)) :=
  noChart _ _ _
abbrev NoManifoldForThreeSwaps := exercise_10_9_1

theorem exercise_10_9_2 : ¬ Manifold 3 (Assembly (Seams both Prod.mk Prod.mk)) :=
  noChart _ _ _
abbrev NoManifoldForDoubleReflection := exercise_10_9_2

theorem exercise_10_9_3 : ¬ Manifold 3 (Assembly (Seams first Prod.mk Prod.mk)) :=
  noChart _ _ _
abbrev NoManifoldForSingleReflection := exercise_10_9_3

theorem exercise_10_9_4 : ¬ Manifold 3 (Assembly (Seams both both both)) :=
  noChart _ _ _
abbrev NoManifoldForThreeHalfTurns := exercise_10_9_4

end
end Kinsey.TopologyOfSurfaces.Chapter10

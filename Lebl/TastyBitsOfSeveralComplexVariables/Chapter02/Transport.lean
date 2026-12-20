import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Levi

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

end Complex
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02

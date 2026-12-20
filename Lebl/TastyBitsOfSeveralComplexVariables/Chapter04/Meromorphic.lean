import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cousin

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Set Filter Function
open scoped Topology
variable {n : ℕ} {U : Set (Space n)} {ι : Type*} {A : Cover U ι}
  {D : ι → Set (Space n)} {g : ι → Space n → ℂ} {h : ι → ι → Space n → ℂ}

lemma dense_identity {W E : Set (Space n)} {p q : Space n → ℂ}
    (o : IsOpen W) (a : DifferentiableOn ℂ p W) (b : DifferentiableOn ℂ q W)
    (d : W ⊆ closure E) (e : EqOn p q (W ∩ E)) : EqOn p q W := by
  intro x hx
  haveI : (𝓝[E] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (d hx)
  have eq : p =ᶠ[𝓝[E] x] q := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds hx),self_mem_nhdsWithin] with y hy he
    exact e ⟨hy,he⟩
  exact tendsto_nhds_unique (((a.differentiableAt (o.mem_nhds hx)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' eq)
    ((b.differentiableAt (o.mem_nhds hx)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

lemma dense_inter {W V E : Set (Space n)} (b : IsOpen W) (o : IsOpen V)
    (s : W ⊆ closure V) (t : W ⊆ closure E) : W ⊆ closure (V ∩ E) := by
  intro x hx
  have u := b.inter_closure ⟨hx,s hx⟩
  refine closure_minimal ?_ isClosed_closure u
  exact fun _ h => o.inter_closure ⟨h.2,t h.1⟩

theorem p152_l21 (m : ∀ i, p027_l26 (A.W i) (D i) (g i))
    (d : ∀ i j, DifferentiableOn ℂ (h i j) (A.W i ∩ A.W j))
    (e : ∀ i j, EqOn (h i j) (fun z => g i z - g j z) (D i ∩ D j)) :
    definition_4_6_1 A h := by
  have a (i) : A.W i ⊆ closure (D i) := (m i).2.2.2.1
  have b (i j) := (A.op i).inter (A.op j)
  have l (i j) : A.W i ∩ A.W j ⊆ closure (D i ∩ D j) :=
    dense_inter (b i j) (m i).2.1 (inter_subset_left.trans (a i)) (inter_subset_right.trans (a j))
  refine ⟨d,fun i j x hi hj => ?_,fun i j k x hi hj hk => ?_⟩
  · have f := (d j i).mono (show A.W i ∩ A.W j ⊆ A.W j ∩ A.W i from
      fun _ h => ⟨h.2,h.1⟩)
    apply dense_identity (b i j) ((d i j).add f) (differentiableOn_const 0) (l i j) _ ⟨hi,hj⟩
    intro y hy
    simp only [Pi.add_apply]; rw [e i j hy.2,e j i ⟨hy.2.2,hy.2.1⟩]; ring
  let W := (A.W i ∩ A.W j) ∩ A.W k
  have o := (b i j).inter (A.op k)
  have u : W ⊆ closure (D k ∩ (D i ∩ D j)) :=
    dense_inter o (m k).2.1 (inter_subset_right.trans (a k)) (inter_subset_left.trans (l i j))
  have p := ((d i j).mono (show W ⊆ _ from inter_subset_left)).add
    ((d j k).mono (fun _ h => ⟨h.1.2,h.2⟩))
  have q := p.add ((d k i).mono (fun _ h => ⟨h.2,h.1.1⟩))
  apply dense_identity o q (differentiableOn_const 0) u _ ⟨⟨hi,hj⟩,hk⟩
  rintro y ⟨_,yk,yi,yj⟩
  simp only [Pi.add_apply]; rw [e i j ⟨yi,yj⟩,e j k ⟨yj,yk⟩,e k i ⟨yk,yi⟩]; ring
abbrev ExtendedDifferencesGiveCousinIData := @p152_l21

theorem proposition_4_6_2 (o : IsOpen U) (m : ∀ i, p027_l26 (A.W i) (D i) (g i))
    (d : ∀ i j, DifferentiableOn ℂ (h i j) (A.W i ∩ A.W j))
    (e : ∀ i j, EqOn (h i j) (fun z => g i z - g j z) (D i ∩ D j))
    (solve : ∀ a, definition_4_6_1 A a → p151_l34 A a) :
    ∃ F, p027_l26 U (⋃ i, D i) F ∧ ∀ i, ∃ f, DifferentiableOn ℂ f (A.W i) ∧
      EqOn (fun z => F z - g i z) f (D i) := by
  obtain ⟨f,t,r⟩ := solve _ (p152_l21 m d e)
  have s (i) : D i ⊆ A.W i := (m i).2.2.1
  have l (i) := (m i).2.1
  obtain ⟨F,k⟩ := glue D (fun i z => g i z - f i z) (by
    intro i j z hz
    have q := (r i j ⟨s i hz.1,s j hz.2⟩).trans (e i j hz)
    linear_combination -q)
  have a : DifferentiableOn ℂ F (⋃ i, D i) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have u := (l i).mem_nhds hi
    have v := (joint (l i) (m i).2.2.2.2.1).sub ((t i).mono (s i))
    exact ((v.differentiableAt u).congr_of_eventuallyEq
      ((k i).eventuallyEq_of_mem u)).differentiableWithinAt
  refine ⟨F,⟨o,isOpen_iUnion l,iUnion_subset fun i => (s i).trans (A.sub i),?_,
    of_joint (isOpen_iUnion l) a,?_⟩,fun i => ⟨_,(t i).neg,fun x hx => by dsimp only [Pi.neg_apply]; rw [k i hx]; ring⟩⟩
  · intro x hx
    obtain ⟨i,hi⟩ := A.hit _ hx
    exact closure_mono (subset_iUnion D i) ((m i).2.2.2.1 hi)
  intro x hx
  obtain ⟨i,hi⟩ := A.hit _ hx
  obtain ⟨W,xw,sub,p,q,w,dp,dq,dense,frac⟩ := (m i).2.2.2.2.2 _ hi
  let b := fun z => p z - f i z * q z
  have db : DifferentiableOn ℂ b W :=
    (joint w dp).sub (((t i).mono sub).mul (joint w dq))
  refine ⟨W,xw,sub.trans (A.sub i),b,q,w,of_joint w db,dq,
    dense.trans (closure_mono (fun y hy => ⟨⟨hy.1.1,mem_iUnion.mpr ⟨i,hy.1.2⟩⟩,hy.2⟩)),?_⟩
  have eq : EqOn (fun z => F z * q z) b (W ∩ ⋃ i, D i) := by
    apply dense_identity (w.inter (isOpen_iUnion l)) ((a.mono inter_subset_right).mul
      ((joint w dq).mono inter_subset_left)) (db.mono inter_subset_left)
      (inter_subset_left.trans (sub.trans (m i).2.2.2.1))
    intro y hy
    unfold b
    rw [Pi.mul_apply,k i hy.2,sub_mul,frac y ⟨hy.1.1,hy.2⟩]
  exact fun _ h => eq h
abbrev MeromorphicPrincipalPartGluing := @proposition_4_6_2

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04

import Kinsey.TopologyOfSurfaces.Chapter10.PlaneArcs

/-!
Parts of arcs, and arcs joined end to end without assuming that they meet only there.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.Tiling
open Set Function Topology
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma Arc.imageOn {A : Set X} {a b : X} (h : Arc A a b) {f : X → Y} (hf : ContinuousOn f A)
    (i : InjOn f A) : Arc (f '' A) (f a) (f b) := by
  obtain ⟨γ,j,rfl,rfl,rfl⟩ := h
  exact ⟨⟨fun t => f (γ t),hf.comp_continuous γ.continuous fun t => ⟨t,rfl⟩⟩,
    fun s t e => j (i ⟨s,rfl⟩ ⟨t,rfl⟩ e),rfl,rfl,range_comp f γ⟩

lemma span_arc {s t : unitInterval} (lt : s < t) : Arc (Icc s t) s t := by
  have d : (0:ℝ) < t-s := sub_pos.mpr lt
  have lo (r : unitInterval) : (s:ℝ) ≤ s+r*(t-s) := by
    have := mul_nonneg r.2.1 d.le; linarith
  have hi (r : unitInterval) : (s:ℝ)+r*(t-s) ≤ t := by
    have := mul_le_of_le_one_left d.le r.2.2; linarith
  refine ⟨⟨fun r => ⟨s+r*(t-s),s.2.1.trans (lo r),(hi r).trans t.2.2⟩,by fun_prop⟩,?_,?_,?_,?_⟩
  · intro x y e
    have e := congrArg Subtype.val e
    change (s:ℝ)+x*(t-s) = s+y*(t-s) at e
    exact Subtype.ext (mul_right_cancel₀ d.ne' (add_left_cancel e))
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)
  · ext x
    constructor
    · rintro ⟨r,rfl⟩
      exact ⟨lo r,hi r⟩
    · rintro ⟨a,b⟩
      have a : (s:ℝ) ≤ x := a
      have b : (x:ℝ) ≤ t := b
      refine ⟨⟨(x-s)/(t-s),div_nonneg (by linarith) d.le,(div_le_one d).mpr (by linarith)⟩,
        Subtype.ext ?_⟩
      change (s:ℝ)+(x-s)/(t-s)*(t-s) = x
      rw [div_mul_cancel₀ _ d.ne']
      ring

lemma stretch {γ : C(unitInterval,X)} (i : Injective γ) {s t : unitInterval} (lt : s < t) :
    Arc (γ '' Icc s t) (γ s) (γ t) := (span_arc lt).image γ.continuous i.injOn

/-- Any two points of an arc are the ends of a smaller arc. -/
lemma Arc.between {A : Set X} {a b x y : X} (h : Arc A a b) (hx : x ∈ A) (hy : y ∈ A)
    (ne : x ≠ y) : ∃ B ⊆ A, Arc B x y := by
  obtain ⟨γ,i,rfl,rfl,rfl⟩ := h
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  rcases lt_or_gt_of_ne (fun e => ne (congrArg γ e) : s ≠ t) with h | h
  · exact ⟨_,image_subset_range _ _,stretch i h⟩
  · exact ⟨_,image_subset_range _ _,(stretch i h).symm⟩

/-- A connected part of an arc which contains both ends is the whole arc. -/
lemma Arc.whole [T2Space X] {A B : Set X} {a b : X} (h : Arc A a b) (c : IsPreconnected B)
    (sub : B ⊆ A) (ha : a ∈ B) (hb : b ∈ B) : B = A := by
  obtain ⟨γ,i,rfl,rfl,rfl⟩ := h
  have e : γ '' (γ ⁻¹' B) = B := image_preimage_eq_of_subset sub
  have k : IsPreconnected (γ ⁻¹' B) := by
    rw [← e] at c
    exact (γ.continuous.isClosedEmbedding i).isInducing.isPreconnected_image.mp c
  refine sub.antisymm ?_
  rintro _ ⟨t,rfl⟩
  exact k.Icc_subset ha hb ⟨t.2.1,t.2.2⟩

/-- An inner point cuts an arc into two. -/
lemma Arc.cut {A : Set X} {p q r : X} (h : Arc A p q) (hr : r ∈ A) (hp : r ≠ p) (hq : r ≠ q) :
    ∃ B C, Arc B p r ∧ Arc C r q ∧ B ∩ C ⊆ {r} ∧ B ∪ C = A := by
  obtain ⟨γ,i,rfl,rfl,rfl⟩ := h
  obtain ⟨t,rfl⟩ := hr
  have t0 : 0 < t := lt_of_le_of_ne t.2.1 fun e => hp (congrArg γ e.symm)
  have t1 : t < 1 := lt_of_le_of_ne t.2.2 fun e => hq (congrArg γ e)
  refine ⟨_,_,stretch i t0,stretch i t1,?_,?_⟩
  · rw [← image_inter i]
    rintro _ ⟨x,⟨a,b⟩,rfl⟩
    exact congrArg γ (le_antisymm a.2 b.1)
  · rw [← image_union,Icc_union_Icc_eq_Icc t0.le t1.le]
    have : Icc (0:unitInterval) 1 = univ := eq_univ_of_forall fun x => ⟨x.2.1,x.2.2⟩
    rw [this,image_univ]

/-- Two arcs with a common end contain an arc between their other ends. -/
lemma Arc.join [T2Space X] {A B : Set X} {p q r : X} (a : Arc A p q) (b : Arc B q r)
    (ne : p ≠ r) : ∃ C ⊆ A ∪ B, Arc C p r := by
  have cB := b.compact
  have qB := b.left
  obtain ⟨α,i,rfl,rfl,rfl⟩ := a
  obtain ⟨t,ht,least⟩ := (cB.isClosed.preimage α.continuous).isCompact.exists_isLeast ⟨1,qB⟩
  have first {x} (hx : x ∈ Icc 0 t) (m : α x ∈ B) : x = t := le_antisymm hx.2 (least m)
  by_cases h0 : t = 0
  · obtain ⟨C,sub,c⟩ := b.between (h0 ▸ ht) b.right ne
    exact ⟨C,sub.trans subset_union_right,c⟩
  have a' := stretch i (lt_of_le_of_ne t.2.1 (Ne.symm h0))
  by_cases h1 : α t = r
  · exact ⟨_,(image_subset_range _ _).trans subset_union_left,h1 ▸ a'⟩
  obtain ⟨C,sub,c⟩ := b.between ht b.right h1
  refine ⟨_,union_subset_union (image_subset_range _ _) sub,a'.append c ?_⟩
  rintro _ ⟨⟨x,hx,rfl⟩,m⟩
  exact congrArg α (first hx (sub m))

/-- An arc from one closed set to another, off their common points, contains one which meets them only in its ends. -/
lemma Arc.gap {A P Q : Set X} {p q : X} (a : Arc A p q) (hP : IsClosed P) (hQ : IsClosed Q)
    (d : ∀ x ∈ A, x ∈ P → x ∉ Q) (hp : p ∈ P) (hq : q ∈ Q) :
    ∃ B ⊆ A, ∃ p' ∈ P, ∃ q' ∈ Q, Arc B p' q' ∧ B ∩ P ⊆ {p'} ∧ B ∩ Q ⊆ {q'} := by
  obtain ⟨α,i,rfl,rfl,rfl⟩ := a
  obtain ⟨t,ht,least⟩ := (hQ.preimage α.continuous).isCompact.exists_isLeast ⟨1,hq⟩
  obtain ⟨s,⟨hs,st⟩,most⟩ := ((hP.preimage α.continuous).inter isClosed_Iic).isCompact.exists_isGreatest
    (s := α ⁻¹' P ∩ Iic t) ⟨0,hp,t.2.1⟩
  have lt : s < t := lt_of_le_of_ne st fun e => d _ ⟨s,rfl⟩ hs (e ▸ ht)
  refine ⟨_,image_subset_range _ _,_,hs,_,ht,stretch i lt,?_,?_⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,m⟩
    exact congrArg α (le_antisymm (most ⟨m,hx.2⟩) hx.1)
  · rintro _ ⟨⟨x,hx,rfl⟩,m⟩
    exact congrArg α (le_antisymm hx.2 (least m))

end
end Kinsey.TopologyOfSurfaces.Chapter10.Tiling

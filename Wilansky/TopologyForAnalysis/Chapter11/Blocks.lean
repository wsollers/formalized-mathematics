import Wilansky.TopologyForAnalysis.Chapter11.Covers

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Topology UniformSpace
open scoped Uniformity SetRel

private abbrev BlockPoint := ℕ × ℤ × Fin 3

private def block (pairs : Prop) (level : ℕ) : SetRel BlockPoint BlockPoint :=
  {p | p.1 = p.2 ∨ (p.1.1 = p.2.1 ∧ level ≤ p.1.1 ∧ p.1.2.1 = p.2.2.1 ∧
    (p.1.2.1 < 0 ∨ (pairs ∧ p.1.2.1 = 0 ∧ p.1.2.2.val < 2 ∧ p.2.2.2.val < 2)))}

private theorem blockBasis (pairs : Prop) : UniformBasisLaws (range (block pairs)) := by
  have shrink {m n : ℕ} (later : m ≤ n) : block pairs n ⊆ block pairs m := by
    rintro _ (equal | ⟨same,large,row,allowed⟩)
    · exact .inl equal
    · exact .inr ⟨same,later.trans large,row,allowed⟩
  refine ⟨⟨⟨_,mem_range_self 0⟩,?_,?_⟩,?_,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨(default,default),Or.inl rfl⟩
  · rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩
    exact ⟨_,mem_range_self (max m n),subset_inter (shrink (le_max_left _ _)) (shrink (le_max_right _ _))⟩
  · rintro _ ⟨_,rfl⟩ _
    exact Or.inl rfl
  · rintro _ ⟨n,rfl⟩
    refine ⟨_,mem_range_self n,?_⟩
    rintro ⟨x,y⟩ (same | ⟨equal,large,row,allowed⟩)
    · exact .inl same.symm
    · exact .inr ⟨equal.symm,equal ▸ large,row.symm,by
        rcases allowed with neg | ⟨yes,zero,first,last⟩
        · exact .inl (row ▸ neg)
        · exact .inr ⟨yes,row.symm.trans zero,last,first⟩⟩
  · rintro _ ⟨n,rfl⟩
    refine ⟨_,mem_range_self n,?_⟩
    rintro ⟨x,y⟩ ⟨z,first,last⟩
    rcases first with equal | ⟨left,large,row,allowed⟩
    · change x = z at equal
      subst z; exact last
    rcases last with equal | ⟨right,_,next,other⟩
    · change z = y at equal
      subst y; exact .inr ⟨left,large,row,allowed⟩
    refine .inr ⟨left.trans right,large,row.trans next,?_⟩
    rcases allowed with neg | ⟨yes,zero,start,_⟩
    · exact .inl neg
    rcases other with neg | ⟨_,_,_,finish⟩
    · exact (neg.ne (row.symm.trans zero)).elim
    exact .inr ⟨yes,zero,start,finish⟩

private def blocks (pairs : Prop) := toSpace (lemma_11_1_1 (blockBasis pairs)).1

private theorem atLevel (pairs : Prop) (n : ℕ) : block pairs n ∈ 𝓤[blocks pairs] :=
  ⟨_,mem_range_self n,Subset.rfl⟩

private theorem discreteBlocks (pairs : Prop) :
    @DiscreteTopology BlockPoint (blocks pairs).toTopologicalSpace := by
  apply (@discreteTopology_iff_forall_isOpen BlockPoint (blocks pairs).toTopologicalSpace).mpr
  intro S
  apply (@p222_l58 BlockPoint (blocks pairs) S).mpr
  intro x member
  refine ⟨_,atLevel pairs (x.1+1),?_⟩
  rintro y (same | ⟨_,large,_⟩)
  · change x = y at same
    exact same ▸ member
  · exact (Nat.not_succ_le_self _ large).elim

private def blockHomeomorph (p q : Prop) (e : BlockPoint ≃ BlockPoint) :
    @Homeomorph BlockPoint BlockPoint (blocks p).toTopologicalSpace (blocks q).toTopologicalSpace :=
  have opened (pairs : Prop) :=
    (@discreteTopology_iff_forall_isOpen BlockPoint (blocks pairs).toTopologicalSpace).mp
      (discreteBlocks pairs)
  @Homeomorph.mk BlockPoint BlockPoint (blocks p).toTopologicalSpace (blocks q).toTopologicalSpace e
    (continuous_def.2 fun U _ => opened p (e ⁻¹' U))
    (continuous_def.2 fun U _ => opened q (e.symm ⁻¹' U))

private theorem blockMap {p q : Prop} (f : BlockPoint → BlockPoint)
    (preserve : ∀ n, block p n ⊆ Prod.map f f ⁻¹' block q n) :
    UniformContinuous[blocks p,blocks q] f := by
  rintro U ⟨_,⟨n,rfl⟩,inside⟩
  exact ⟨_,mem_range_self n,(preserve n).trans (preimage_mono inside)⟩

private def shift : BlockPoint ≃ BlockPoint where
  toFun x := (x.1,x.2.1-1,x.2.2)
  invFun x := (x.1,x.2.1+1,x.2.2)
  left_inv := by rintro ⟨a,b,c⟩; simp
  right_inv := by rintro ⟨a,b,c⟩; simp

private theorem notEquivalent : ¬ Nonempty (@UniformEquiv BlockPoint BlockPoint
    (blocks True) (blocks False)) := by
  rintro ⟨⟨e,forward,backward⟩⟩
  obtain ⟨_,⟨n,rfl⟩,back⟩ := backward (atLevel True 0)
  obtain ⟨_,⟨m,rfl⟩,forth⟩ := forward (atLevel False n)
  let a : BlockPoint := (m,0,0)
  let b : BlockPoint := (m,0,1)
  have together : (e a,e b) ∈ block False n :=
    forth (show (a,b) ∈ block True m from .inr ⟨rfl,le_rfl,rfl,
      .inr ⟨trivial,rfl,show (0:ℕ) < 2 by decide,show (1:ℕ) < 2 by decide⟩⟩)
  rcases together with same | ⟨_,late,_,row | ⟨impossible,_⟩⟩
  · exact (show a ≠ b by simp [a,b]) (e.injective same)
  · let triple := fun i : Fin 3 => ((e a).1,(e a).2.1,i)
    have hit (i : Fin 3) : (a,e.symm (triple i)) ∈ block True 0 := by
      have close : (e.symm (e a),e.symm (triple i)) ∈ block True 0 :=
        back (show (e a,triple i) ∈ block False n from .inr ⟨rfl,late,rfl,.inl row⟩)
      rwa [e.symm_apply_apply] at close
    have two (i : Fin 3) : e.symm (triple i) = a ∨ e.symm (triple i) = b := by
      generalize same : e.symm (triple i) = p
      have close := hit i
      rw [same] at close
      rcases p with ⟨k,l,j⟩
      simp [a,b,block] at close ⊢
      omega
    have different (i j : Fin 3) (unequal : i ≠ j) :
        e.symm (triple i) ≠ e.symm (triple j) :=
      fun same => unequal (congrArg (fun x : BlockPoint => x.2.2) (e.symm.injective same))
    exact (by
      have first := two 0
      have middle := two 1
      have last := two 2
      have left := different 0 1 (by decide)
      have right := different 1 2 (by decide)
      have outer := different 0 2 (by decide)
      grind)
  · exact impossible

theorem problem_11_2_203 :
    ∃ u v : UniformSpace (ℕ × ℤ × Fin 3), ¬ Nonempty (@UniformEquiv _ _ u v) ∧
      (∃ f : @Homeomorph _ _ u.toTopologicalSpace v.toTopologicalSpace, UniformContinuous[u,v] f) ∧
      (∃ g : @Homeomorph _ _ v.toTopologicalSpace u.toTopologicalSpace, UniformContinuous[v,u] g) := by
  refine ⟨blocks True,blocks False,notEquivalent,
    ⟨blockHomeomorph True False shift,?_⟩,
    ⟨blockHomeomorph False True (Equiv.refl _),?_⟩⟩
  · change UniformContinuous[blocks True,blocks False] shift
    apply blockMap (p := True) (q := False) shift
    rintro n ⟨x,y⟩ (same | ⟨equal,large,row,allowed⟩)
    · exact .inl (congrArg shift same)
    · refine .inr ⟨equal,large,congrArg (fun k : ℤ => k-1) row,.inl ?_⟩
      change x.2.1 - 1 < 0
      have nonpositive : x.2.1 ≤ 0 := by
        rcases allowed with negative | ⟨_,atZero,_⟩
        · exact le_of_lt negative
        · exact le_of_eq atZero
      exact sub_neg.mpr (lt_of_le_of_lt nonpositive zero_lt_one)
  · change UniformContinuous[blocks False,blocks True] id
    apply blockMap (p := False) (q := True) id
    rintro n ⟨x,y⟩ (same | ⟨equal,large,row,allowed | ⟨impossible,_⟩⟩)
    · exact .inl same
    · exact .inr ⟨equal,large,row,.inl allowed⟩
    · exact impossible.elim
abbrev TwoUniformHomeomorphicDirectionsWithoutUniformEquivalence := problem_11_2_203 -- 232:63-233:5
end Wilansky.TopologyForAnalysis.Chapter11

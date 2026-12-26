import Wilansky.TopologyForAnalysis.Chapter08.RealTargets

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology OnePoint Chapter04 Chapter05
universe u
variable {ι : Type*} {A : ι → Type u} [∀ i, TopologicalSpace (A i)]
  [∀ i, T35Space (A i)]

def problem_8_6_118_tests (z : Upsilon (∀ i, A i)) (i : ι) : Set C(A i,ℝ) :=
  {h | ∃ f ∈ VanishingTests z, ∀ x, f x = 0 → h (x i) = 0}
abbrev ProjectedVanishingTests := @problem_8_6_118_tests

def problem_8_6_118_sets (z : Upsilon (∀ i, A i)) (i : ι) : Set (Set (A i)) :=
  {S | ∃ h ∈ ProjectedVanishingTests z i, S = {y | h y = 0}}
abbrev ProjectedZeroFamily := @problem_8_6_118_sets

theorem problem_8_6_118 (z : Upsilon (∀ i, A i)) (i : ι) :
    CountableIntersectionProperty (Subtype.val : ProjectedZeroFamily z i → Set (A i)) := by
  intro J small
  have witnesses (S : ProjectedZeroFamily z i) : ∃ F : ZeroFamily z, ∀ x ∈ F.val, x i ∈ S.val := by
    obtain ⟨h,⟨f,zero,implies⟩,equality⟩ := S.property
    exact ⟨⟨_,f,zero,rfl⟩,fun x hit => equality.symm ▸
      (show x i ∈ {y | h y = 0} from implies x hit)⟩
  choose F implies using witnesses
  obtain ⟨x,hit⟩ := lemma_8_6_1 z _ (small.image F)
  exact ⟨x i,mem_iInter₂.mpr fun S member =>
    implies _ _ (mem_iInter₂.mp hit (F S) (mem_image_of_mem _ member))⟩
abbrev ProjectedZerosMeetCountably := @problem_8_6_118

theorem problem_8_6_119 (z : Upsilon (∀ i, A i)) (outside : z ∉ range upsilonMap) :
    ∃ i, (⋂ S : ProjectedZeroFamily z i, S.val) = ∅ := by
  by_contra! nonempty
  choose x meets using nonempty
  let point : (∀ i, A i) → (∀ i, ↥(Upsilon (A i))) := fun y i => upsilonMap (y i)
  have embedding : IsEmbedding point := IsEmbedding.piMap (fun _ => upsilonEmbedding)
  choose projection agrees using fun i => extendFromUpsilon (theorem_8_6_1 (X := A i))
    (⟨fun y => upsilonMap (y i),upsilonContinuous.comp (continuous_apply i)⟩ :
      C((∀ i, A i),↥(Upsilon (A i))))
  let P (t : Upsilon (∀ i, A i)) := fun i => projection i t
  have regular : Continuous P := continuous_pi fun i => (projection i).continuous
  have agreesOnOriginal (y : ∀ i, A i) : P (upsilonMap y) = point y :=
    funext fun i => congrFun (agrees i) y
  have equal : P z = point x := by
    funext i
    by_contra different
    obtain ⟨H,zero,one,_⟩ := p081_l10.mp (inferInstanceAs (CompletelyRegularSpace (↥(Upsilon (A i)))))
      (projection i z) {upsilonMap (x i)} isClosed_singleton different
    let h : C(A i,ℝ) := ⟨H ∘ upsilonMap,H.continuous.comp upsilonContinuous⟩
    let f : C((∀ i, A i),ℝ) := ⟨fun y => h (y i),h.continuous.comp (continuous_apply i)⟩
    have vanishes : f ∈ VanishingTests z :=
      (extensionValue f (H.comp (projection i))
        (funext fun y => congrArg H (congrFun (agrees i) y)) z).trans
        (congrArg ((↑) : ℝ → OnePoint ℝ) (zero rfl))
    let S : ProjectedZeroFamily z i := ⟨{y | h y = 0},h,⟨f,vanishes,fun _ hit => hit⟩,rfl⟩
    have root : H (upsilonMap (x i)) = 0 := mem_iInter.mp (meets i) S
    exact zero_ne_one (root.symm.trans (one rfl))
  have restricted : IsEmbedding ((range upsilonMap).restrict P) := by
    have equality : (range upsilonMap).restrict P = point ∘ upsilonEmbedding.toHomeomorph.symm := by
      funext t
      obtain ⟨y,rfl⟩ := upsilonEmbedding.toHomeomorph.surjective t
      rw [Function.comp_apply,Homeomorph.symm_apply_apply]; exact agreesOnOriginal y
    rw [equality]; exact embedding.comp (Homeomorph.isEmbedding _)
  exact disjoint_left.mp (lemma_4_3_1 upsilonDense regular restricted)
    (mem_image_of_mem P outside) ⟨upsilonMap x,mem_range_self x,(agreesOnOriginal x).trans equal.symm⟩
abbrev NewProductPointMissesSomeCoordinateIntersection := @problem_8_6_119

theorem problem_8_6_120 [∀ i, LindelofSpace (A i)] : Realcompact (∀ i, A i) := by
  refine Subset.antisymm (fun point finite => ?_) p180_l43
  let z : Upsilon (∀ i, A i) := ⟨point,finite⟩
  by_contra outside
  have missing : z ∉ range upsilonMap := by
    rintro ⟨x,equal⟩
    exact outside ⟨x,congrArg Subtype.val equal⟩
  obtain ⟨i,empty⟩ := problem_8_6_119 z missing
  have closed (S : ProjectedZeroFamily z i) : IsClosed S.val := by
    obtain ⟨h,_,fiber⟩ := S.property
    rw [fiber]; exact isClosed_eq h.continuous continuous_const
  obtain ⟨x,member⟩ := problem_5_3_9.mp (inferInstanceAs (LindelofSpace (A i))) _
    closed (problem_8_6_118 z i)
  rw [empty] at member
  exact member
abbrev LindelofTychonoffProductsRealcompact := @problem_8_6_120

end Wilansky.TopologyForAnalysis.Chapter08

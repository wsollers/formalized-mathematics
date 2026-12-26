import Wilansky.TopologyForAnalysis.Chapter14.Gleason
import Wilansky.TopologyForAnalysis.Chapter11.CompactOrders
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Topology TopologicalSpace Function Real Chapter08 Filter

private theorem noLoop {f : ℝ → ℝ} (minimal : MinimalMap f) {a b : ℝ}
    (less : a < b) (equal : f a = f b) : False := by
  obtain ⟨lo,inLo,least⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr less.le)
    minimal.1.continuousOn
  obtain ⟨hi,inHi,most⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr less.le)
    minimal.1.continuousOn
  let F := (Ioo a b)ᶜ ∪ uIcc lo hi
  have full : range f ⊆ f '' F := by
    rintro _ ⟨x,rfl⟩
    by_cases member : x ∈ Ioo a b
    · have hit : x ∈ Icc a b := Ioo_subset_Icc_self member
      apply image_mono (subset_union_right (s := (Ioo a b)ᶜ))
      rcases le_total lo hi with order | order
      · rw [uIcc_of_le order]
        exact intermediate_value_Icc order minimal.1.continuousOn ⟨least hit,most hit⟩
      rw [uIcc_of_ge order]
      exact intermediate_value_Icc' order minimal.1.continuousOn ⟨least hit,most hit⟩
    exact ⟨x,.inl member,rfl⟩
  have closedInterval : IsClosed (uIcc lo hi) := isClosed_Icc
  have all := minimal.2 F (isOpen_Ioo.isClosed_compl.union closedInterval) full
  have reaches : Icc a b ⊆ uIcc lo hi := by
    rw [← closure_Ioo less.ne]
    apply closure_minimal _ closedInterval
    intro x member
    exact (show x ∈ F by rw [all]; trivial).resolve_left (not_not.mpr member)
  have endpoints : f lo = f hi := by
    have first := (mem_uIcc.mp (reaches (left_mem_Icc.mpr less.le)))
    have last := (mem_uIcc.mp (reaches (right_mem_Icc.mpr less.le)))
    rcases first with first | first <;> rcases last with last | last
    · rw [le_antisymm first.1 inLo.1,le_antisymm inHi.2 last.2]; exact equal
    · exact absurd (last.2.trans first.1) less.not_ge
    · exact absurd (last.2.trans first.1) less.not_ge
    · rw [le_antisymm inLo.2 last.2,le_antisymm first.1 inHi.1]; exact equal.symm
  have every : range f ⊆ f '' (Ioo a b)ᶜ := by
    rintro _ ⟨x,rfl⟩
    by_cases hit : x ∈ Ioo a b
    · have constant (y : ℝ) (inside : y ∈ Icc a b) := le_antisymm (most inside)
        (endpoints.symm.trans_le (least inside))
      exact ⟨a,fun member => lt_irrefl _ member.1,
        (constant a ⟨le_rfl,less.le⟩).trans (constant x (Ioo_subset_Icc_self hit)).symm⟩
    exact ⟨x,hit,rfl⟩
  exact compl_ne_univ.mpr (nonempty_Ioo.mpr less) (minimal.2 _ isOpen_Ioo.isClosed_compl every)

theorem problem_14_2_1 {f : ℝ → ℝ} (minimal : MinimalMap f) : Injective f := by
  intro a b equal
  exact le_antisymm (le_of_not_gt fun less => noLoop minimal less equal.symm)
    (le_of_not_gt fun less => noLoop minimal less equal)
abbrev MinimalRealMapInjective := @problem_14_2_1 -- 327:17 | Between repeated values a closed subinterval joining extreme points already supplies the entire image. | intermediate_value_Icc,intermediate_value_Icc'

def crossing (x : ℝ) : ℝ × ℝ := (|x|,x*(|x|-1))

theorem problem_14_2_2 : MinimalMap crossing ∧ ¬ Injective crossing := by
  refine ⟨⟨by unfold crossing; fun_prop,fun F closed full => ?_⟩,
    fun one => absurd (one (show crossing (-1) = crossing 1 by norm_num [crossing])) (by norm_num)⟩
  have dense : Dense ({(-1 : ℝ),1}ᶜ : Set ℝ) :=
    ((finite_singleton (1 : ℝ)).insert (-1)).countable.dense_compl ℝ
  refine eq_univ_of_forall fun z => closure_minimal ?_ closed (dense z)
  intro x generic
  obtain ⟨y,member,equal⟩ := full (mem_range_self x)
  obtain ⟨same,height⟩ := Prod.mk.inj equal
  have nonzero : |x| - 1 ≠ 0 := sub_ne_zero.mpr fun unit =>
    generic (by rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp unit with h | h <;> simp [h])
  rw [same] at height
  exact mul_right_cancel₀ nonzero height ▸ member
abbrev SingleCrossingMinimal := problem_14_2_2 -- 327:18-23 | The two branches intersect once and all generic fibers are singletons.

theorem problem_14_2_101 : IsClosedMap crossing ∧ MinimalMap crossing ∧ ¬ IsEmbedding crossing := by
  refine ⟨?_,problem_14_2_2.1,fun embedding => problem_14_2_2.2 embedding.injective⟩
  intro F closed
  let branch (s : ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ s*p.1 ∈ F ∧ p.2 = s*p.1*(p.1-1)}
  have closedBranch (s : ℝ) : IsClosed (branch s) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((closed.preimage (continuous_const.mul continuous_fst)).inter
        (isClosed_eq continuous_snd (by fun_prop)))
  have equality : crossing '' F = branch 1 ∪ branch (-1) := by
    ext p
    constructor
    · rintro ⟨x,hit,rfl⟩
      rcases le_total 0 x with pos | neg
      · left; simp [branch,crossing,abs_of_nonneg pos,pos,hit]
      right; simp [branch,crossing,abs_of_nonpos neg,neg,hit]
    rintro (⟨pos,member,height⟩ | ⟨pos,member,height⟩)
    · exact ⟨_,member,by ext <;> simp [crossing,abs_of_nonneg pos,height]⟩
    · exact ⟨_,member,by ext <;> simp [crossing,abs_of_nonneg pos,height]⟩
  rw [equality]
  exact (closedBranch _).union (closedBranch _)
abbrev ClosedMinimalNotEmbedding := problem_14_2_101 -- 327:29-30 | The crossing sends a closed set to the union of two closed branch traces.

theorem problem_14_2_3 :
    let F := Icc (π/2) (3*π/2)
    let f : F → Icc (-1 : ℝ) 1 := fun x => ⟨sin x,sin_mem_Icc x⟩
    F ⊆ Icc 0 (2*π) ∧ IsClosed F ∧ MinimalMap f ∧ Surjective f := by
  intro F f
  have reflected (x : F) : π - x.val ∈ Icc (-(π/2)) (π/2) :=
    ⟨by linarith [x.property.2],by linarith [x.property.1]⟩
  refine ⟨Icc_subset_Icc (by positivity) (by linarith [pi_pos]),isClosed_Icc,
    p324_l28 (by unfold f; fun_prop) ?_,?_⟩
  · intro x y equal
    apply Subtype.ext
    have same := injOn_sin (reflected x) (reflected y)
      (by rw [sin_pi_sub,sin_pi_sub]; exact congrArg Subtype.val equal)
    linarith
  intro y
  obtain ⟨z,⟨left,right⟩,equal⟩ := surjOn_sin y.property
  exact ⟨⟨π-z,by constructor <;> linarith⟩,Subtype.ext ((sin_pi_sub z).trans equal)⟩
abbrev SineMiddleHalfPeriod := problem_14_2_3 -- 327:24-26 | The middle half-period covers the target bijectively. | Real.surjOn_sin,Real.injOn_sin

def problem_14_2_106_hint : TopologicalSpace ℝ where
  IsOpen U := ∀ x ∈ U, ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ x ∈ Ioo a b ∧ Ioo a b ⊆ U
  isOpen_univ x _ := ⟨-|x|-1,|x|+1,by linarith [abs_nonneg x],by positivity,
    ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩,subset_univ _⟩
  isOpen_inter _ _ left right x member := by
    obtain ⟨a,b,neg,pos,inside,first⟩ := left x member.1
    obtain ⟨c,d,low,high,between,second⟩ := right x member.2
    exact ⟨max a c,min b d,max_lt neg low,lt_min pos high,
      ⟨max_lt inside.1 between.1,lt_min inside.2 between.2⟩,
      fun _ hit => ⟨first ⟨lt_of_le_of_lt (le_max_left _ _) hit.1,
        lt_of_lt_of_le hit.2 (min_le_left _ _)⟩,second ⟨lt_of_le_of_lt (le_max_right _ _) hit.1,
        lt_of_lt_of_le hit.2 (min_le_right _ _)⟩⟩⟩
  isOpen_sUnion _ opened x member := by
    obtain ⟨U,listed,hit⟩ := member
    obtain ⟨a,b,neg,pos,inside,small⟩ := opened U listed x hit
    exact ⟨a,b,neg,pos,inside,small.trans (subset_sUnion_of_mem listed)⟩
abbrev OriginIntervalTopology := problem_14_2_106_hint -- 327:50-54 | Use open intervals containing zero as a basis on the real line.

theorem problem_14_2_106 :
    let t := OriginIntervalTopology
    ¬ @CompactSpace ℝ t ∧
      ∀ F : Set ℝ, IsClosed[t] F → F.Nonempty →
        ¬ @MinimalMap (↥F) Unit (t.induced Subtype.val) _ (fun _ => ()) := by
  intro t
  letI : TopologicalSpace ℝ := t
  have fails (F : Set ℝ) (closed : IsClosed F) (hit : F.Nonempty) :
      ¬ MinimalMap (fun _ : F => ()) := by
    obtain ⟨x,member⟩ := hit
    let U := Ioo (-|x|-1) (|x|+1)
    have opened : IsOpen U := fun _ inside => ⟨-|x|-1,|x|+1,by linarith [abs_nonneg x],
      by positivity,inside,Subset.rfl⟩
    have inside : x ∈ U := ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩
    have escapes : ∃ y ∈ F, y ∉ U := by
      rcases le_total 0 x with pos | neg
      · refine ⟨x+2,?_,fun between => by linarith [between.2,abs_of_nonneg pos]⟩
        by_contra outside
        obtain ⟨a,b,low,_,between,small⟩ := closed.isOpen_compl (x+2) outside
        exact small (show x ∈ Ioo a b from ⟨low.trans_le pos,by linarith [between.2]⟩) member
      refine ⟨x-2,?_,fun between => by linarith [between.1,abs_of_nonpos neg]⟩
      by_contra outside
      obtain ⟨a,b,_,high,between,small⟩ := closed.isOpen_compl (x-2) outside
      exact small (show x ∈ Ioo a b from ⟨by linarith [between.1],neg.trans_lt high⟩) member
    obtain ⟨y,other,outside⟩ := escapes
    intro minimal
    have all := minimal.2 _ (opened.isClosed_compl.preimage
      (continuous_subtype_val (p := fun z => z ∈ F)))
      (by rintro _ ⟨_,rfl⟩; exact ⟨⟨y,other⟩,outside,rfl⟩)
    exact (show (⟨x,member⟩ : F) ∈ Subtype.val ⁻¹' Uᶜ by rw [all]; trivial) inside
  refine ⟨fun compact => ?_,fails⟩
  obtain ⟨F,closed,minimal,full⟩ := theorem_14_2_1 (continuous_const (X := ℝ) (y := ()))
  obtain ⟨x,member,_⟩ := (show () ∈ (fun _ : ℝ => ()) '' F by rw [full]; exact ⟨0,rfl⟩)
  exact fails F closed ⟨x,member⟩ minimal
abbrev ConstantMapWithoutMinimalRestriction := problem_14_2_106 -- 327:50-55 | Every nonempty closed set extends far enough along a ray to be shrunk while preserving the constant image.

theorem problem_14_2_202 {Y J : Type*} [UniformSpace Y] [T2Space Y] [Nontrivial Y]
    {l : Filter J} [l.NeBot] (maps : J → Y ≃ₜ Y) (y : Y) :
    ¬ TendstoUniformly (fun j => ⇑(maps j)) (fun _ => y) l := by
  intro uniform
  obtain ⟨z,different⟩ := exists_ne y
  have near : {z}ᶜ ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds different.symm
  obtain ⟨U,entourage,small⟩ := UniformSpace.mem_nhds_iff.mp near
  obtain ⟨j,all⟩ := (uniform U entourage).exists
  obtain ⟨x,equal⟩ := (maps j).surjective z
  exact small (all x) equal
abbrev NoUniformCollapseOfHomeomorphisms := @problem_14_2_202 -- 328:5-9 | Surjectivity forbids uniform collapse in any nontrivial Hausdorff uniform space.

theorem problem_14_2_202_hint {z : Beta ℕ} (outside : z ∉ range eta) :
    let S : Set (Beta ℕ) := {z}ᶜ
    let original : TopologicalSpace S := inferInstance
    Nontrivial S ∧ ∃! u : UniformSpace S, u.toTopologicalSpace = original := by
  intro S original
  obtain ⟨localCompact,separated,same⟩ := problem_8_5_8 outside
  haveI := (example_14_1_1 (X := ℕ)).1
  obtain ⟨notCompact,countable⟩ := example_14_1_2 (naturalNotIsolated outside)
  haveI : NoncompactSpace S := not_compactSpace_iff.mp
    (fun compact => notCompact (isCompact_iff_compactSpace.mpr compact))
  haveI : CountablyCompactSpace S := isCountablyCompact_iff_countablyCompactSpace.mp countable
  have member (n : ℕ) : eta n ∈ S := fun equal => outside ⟨n,equal⟩
  exact ⟨⟨⟨⟨_,member 0⟩,⟨_,member 1⟩,fun equal => Nat.zero_ne_one
    (etaEmbedding.injective (congrArg Subtype.val equal))⟩⟩,Chapter11.problem_11_5_108 same⟩
abbrev PuncturedBetaUniqueUniformity := @problem_14_2_202_hint -- 328:5-9 | The specified punctured beta is nontrivial and uniquely uniformizable.

end Wilansky.TopologyForAnalysis.Chapter14

import Wilansky.TopologyForAnalysis.Chapter04.DenseRestrictions
import Wilansky.TopologyForAnalysis.Chapter02.NaturalSpaces
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology Chapter02

theorem problem_4_2_29_hint :
    let X := insert (2:ℝ) (Icc 0 1)
    let S : Set X := Subtype.val ⁻¹' Icc (0:ℝ) 1
    ∃ r : X → S, Retraction r ∧ (r ⟨2,.inl rfl⟩).val.val = 1/2 ∧ ¬ IsOpenMap r := by
  let X := insert (2:ℝ) (Icc 0 1)
  let S : Set X := Subtype.val ⁻¹' Icc (0:ℝ) 1
  let point (t : ℝ) (member : t ∈ Icc (0:ℝ) 1) : S := ⟨⟨t,.inr member⟩,member⟩
  let g : X → ℝ := fun x => min x.val (5/2 - x.val)
  have fixes (x : S) : g x = x.val.val := min_eq_left (by
    have upper : x.val.val ≤ 1 := x.property.2
    linarith)
  have bounds (x : X) : g x ∈ Icc (0:ℝ) 1 := by
    rcases x.property with same | member
    · norm_num [g,same]
    · rw [fixes ⟨x,member⟩]; exact member
  let r : X → S := fun x => point (g x) (bounds x)
  let tip : X := ⟨2,.inl rfl⟩
  have continuous : Continuous g := continuous_subtype_val.min (continuous_const.sub continuous_subtype_val)
  have midpoint : (r tip).val.val = 1/2 := by norm_num [r,point,g,tip]
  refine ⟨r,⟨(continuous.subtype_mk _).subtype_mk _,fun x => Subtype.ext (Subtype.ext (fixes x))⟩,
    midpoint,fun opened => ?_⟩
  have isolated : IsOpen ({tip} : Set X) := by
    have equal : ({tip} : Set X) = Subtype.val ⁻¹' Ioi (1:ℝ) := by
      ext x
      constructor
      · rintro rfl; exact (by norm_num : (1:ℝ) < 2)
      · intro above
        exact Subtype.ext (x.property.resolve_right fun member => not_lt_of_ge member.2 above)
    rw [equal]; exact isOpen_Ioi.preimage continuous_subtype_val
  have image := opened _ isolated
  rw [image_singleton] at image
  obtain ⟨δ,positive,inside⟩ := Metric.isOpen_iff.1 image (r tip) rfl
  let step := min (δ/2) (1/2)
  have greater : 0 < step := lt_min (by positivity) (by norm_num)
  have small : step < δ := (min_le_left ..).trans_lt (by linarith)
  let y := point (1/2 + step) ⟨by linarith,by linarith [show step ≤ 1/2 from min_le_right ..]⟩
  have close : y ∈ Metric.ball (r tip) δ := by
    change dist (1/2 + step) (r tip).val.val < δ
    rwa [midpoint,Real.dist_eq,add_sub_cancel_left,abs_of_pos greater]
  have same : 1/2 + step = (r tip).val.val :=
    congrArg (fun z : S => z.val.val) (show y = r tip from inside close)
  linarith
abbrev IntervalWithIsolatedOutlierRetraction := problem_4_2_29_hint

theorem problem_4_3_104_hint_counterexample : (0:ℝ) ∉ range reciprocal \ {1} := by
  rintro ⟨⟨n,zero⟩,_⟩
  exact (reciprocalPositive n).ne' zero
abbrev ProposedReciprocalTargetOmitsZero := problem_4_3_104_hint_counterexample

def convergentReciprocals := insert (0:ℝ) (range reciprocal)
def positiveReciprocals : Set convergentReciprocals := Subtype.val ⁻¹' range reciprocal
def collapsedReciprocals := convergentReciprocals \ {1}
-- The target contains 0 because of Errata Wilansky-022.
theorem problem_4_3_104_hint_corrected :
    Dense positiveReciprocals ∧ ∃ f : convergentReciprocals → collapsedReciprocals,
      Continuous f ∧ InjOn f positiveReciprocals ∧
      ¬ Disjoint (f '' positiveReciprocalsᶜ) (f '' positiveReciprocals) ∧
      ∀ x, (f x).val = min x.val (1-x.val) := by
  let zero : convergentReciprocals := ⟨0,.inl rfl⟩
  let term (n : ℕ) : convergentReciprocals := ⟨reciprocal n,.inr (mem_range_self n)⟩
  have first : (term 0).val = 1 := by simp [term,reciprocal]
  have present (n : ℕ) : term n ∈ positiveReciprocals := mem_range_self n
  have absent : zero ∉ positiveReciprocals := by
    rintro ⟨n,equal⟩; exact (reciprocalPositive n).ne' equal
  have limit : Tendsto term atTop (𝓝 zero) :=
    IsEmbedding.subtypeVal.tendsto_nhds_iff.2 tendsto_one_div_add_atTop_nhds_zero_nat
  let g : convergentReciprocals → ℝ := fun x => min x.val (1-x.val)
  have atZero : g zero = 0 := by simp [g,zero]
  have atOne : g (term 0) = 0 := by simp [g,first]
  have later (n : ℕ) : g (term (n+1)) = reciprocal (n+1) := by
    have bound := reciprocalDecreases.antitone (Nat.succ_le_succ (Nat.zero_le n))
    have half : reciprocal 1 = 1/2 := by norm_num [reciprocal]
    exact min_eq_left (by change reciprocal (n+1) ≤ 1 - reciprocal (n+1); linarith)
  have into (x : convergentReciprocals) : g x ∈ collapsedReciprocals := by
    have origin : (0:ℝ) ∈ collapsedReciprocals := ⟨.inl rfl,zero_ne_one⟩
    rcases x.property with same | ⟨n,equal⟩
    · rw [show x = zero from Subtype.ext same,atZero]; exact origin
    · rw [show x = term n from Subtype.ext equal.symm]
      cases n with
      | zero => rw [atOne]; exact origin
      | succ n =>
        rw [later]
        exact ⟨.inr (mem_range_self _),fun equal =>
          (reciprocalDecreases (Nat.zero_lt_succ n)).ne (equal.trans first.symm)⟩
  let f := fun x => (⟨g x,into x⟩ : collapsedReciprocals)
  have continuous : Continuous g := continuous_subtype_val.min (continuous_const.sub continuous_subtype_val)
  refine ⟨?_,f,continuous.subtype_mk _,?_,?_,fun _ => rfl⟩
  · intro x
    rcases x.property with same | member
    · rw [show x = zero from Subtype.ext same]
      exact isClosed_closure.mem_of_tendsto limit (Eventually.of_forall fun n => subset_closure (present n))
    · exact subset_closure member
  · rintro x ⟨m,left⟩ y ⟨n,right⟩ equal
    have same : g (term m) = g (term n) := by
      rw [show term m = x from Subtype.ext left,show term n = y from Subtype.ext right]
      exact congrArg Subtype.val equal
    suffices m = n by subst n; exact Subtype.ext (left.symm.trans right)
    cases m <;> cases n
    · rfl
    · rw [atOne,later] at same; exact ((reciprocalPositive _).ne same).elim
    · rw [later,atOne] at same; exact ((reciprocalPositive _).ne' same).elim
    · rw [later,later] at same; exact reciprocalDecreases.injective same
  · exact not_disjoint_iff.2 ⟨f zero,⟨zero,absent,rfl⟩,⟨term 0,present 0,Subtype.ext (atOne.trans atZero.symm)⟩⟩
abbrev ReciprocalTipCollapse := problem_4_3_104_hint_corrected

end Wilansky.TopologyForAnalysis.Chapter04

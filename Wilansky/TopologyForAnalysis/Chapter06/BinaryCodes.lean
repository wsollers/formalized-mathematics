import Wilansky.TopologyForAnalysis.Chapter06.InfiniteProducts
import Wilansky.TopologyForAnalysis.Chapter04.FunctionalSeparation
import Wilansky.TopologyForAnalysis.Chapter03.Chains
import Wilansky.TopologyForAnalysis.Chapter02.NaturalSpaces
import Mathlib.Topology.Piecewise

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Topology Function Set Filter TopologicalSpace Chapter01 Chapter02

private theorem binaryCode {X : Type*} [TopologicalSpace X] [T1Space X]
    [SecondCountableTopology X] (zero : ZeroDimensional X) :
    ∃ code : X → ℕ → Bool, IsEmbedding code := by
  classical
  obtain ⟨B,basis,clopens⟩ := zero
  obtain ⟨S,sub,small,refines⟩ := basis.exists_countable
  obtain ⟨U,enumerates⟩ := (small.insert univ).exists_eq_range (insert_nonempty _ _)
  have both (n : ℕ) : IsClopen (U n) := by
    have listed : U n ∈ insert univ S := by rw [enumerates]; exact mem_range_self n
    rcases listed with full | selected
    · rw [full]; exact isClopen_univ
    exact clopens _ (sub selected)
  let code (x : X) (n : ℕ) := if x ∈ U n then true else false
  have regular : Continuous code := by
    refine continuous_pi fun n => Continuous.if ?_ continuous_const continuous_const
    change ∀ x ∈ frontier (U n), _
    rw [(both n).frontier_eq]; simp
  have refineAt (x : X) (V : Set X) (near : V ∈ 𝓝 x) :
      ∃ n, x ∈ U n ∧ U n ⊆ V := by
    obtain ⟨W,listed,member,inside⟩ := refines.mem_nhds_iff.mp near
    obtain ⟨n,rfl⟩ := (show W ∈ range U by rw [← enumerates]; exact Or.inr listed)
    exact ⟨n,member,inside⟩
  refine ⟨code,IsEmbedding.mk' code ?_ (fun x => le_antisymm ?_
    (map_le_iff_le_comap.mp (regular.tendsto x)))⟩
  · intro x y same
    by_contra distinct
    obtain ⟨n,member,inside⟩ := refineAt x _ (isOpen_compl_singleton.mem_nhds distinct)
    have missing : y ∉ U n := fun present => inside present rfl
    have impossible := congrFun same n
    simp [code,member,missing] at impossible
  intro V near
  obtain ⟨n,member,inside⟩ := refineAt x V near
  have cylinderOpen : IsOpen {v : ℕ → Bool | v n = true} :=
    (isOpen_discrete ({true} : Set Bool)).preimage
      (show Continuous (fun v : ℕ → Bool => v n) from continuous_apply n)
  have around := cylinderOpen.mem_nhds (show code x ∈ {v : ℕ → Bool | v n = true} by
    simp [code,member])
  exact mem_comap.mpr ⟨_,around,fun y test => inside (by simpa [code] using
    (show code y n = true from test))⟩

theorem problem_6_6_205 (X : Type*) [MetricSpace X] [Countable X] :
    ∃ f : X → ℚ, IsEmbedding f := by
  obtain ⟨bits,encoded⟩ := binaryCode (Chapter04.problem_4_3_108 (X := X))
  let realCode := (Subtype.val : cantorSet → ℝ) ∘ problem_6_4_103 ∘ bits
  have embedded : IsEmbedding realCode :=
    IsEmbedding.subtypeVal.comp (problem_6_4_103.isEmbedding.comp encoded)
  let T := range realCode ∪ range ((↑) : ℚ → ℝ)
  have small : T.Countable := (countable_range realCode).union (countable_range _)
  letI := small.to_subtype
  let rational (q : ℚ) : T := ⟨q,Or.inr (mem_range_self q)⟩
  have hits {a b : ℝ} (order : a < b) : ∃ t : T, t.val ∈ Ioo a b := by
    obtain ⟨q,lower,upper⟩ := exists_rat_btwn order
    exact ⟨rational q,lower,upper⟩
  letI : Nonempty T := ⟨rational 0⟩
  letI : DenselyOrdered T := ⟨fun x y before => by
    obtain ⟨t,left,right⟩ := hits (show x.val < y.val from before)
    exact ⟨t,left,right⟩⟩
  letI : NoMaxOrder T := ⟨fun x => by
    obtain ⟨t,left,_⟩ := hits (lt_add_one x.val)
    exact ⟨t,left⟩⟩
  letI : NoMinOrder T := ⟨fun x => by
    obtain ⟨t,_,right⟩ := hits (sub_one_lt x.val)
    exact ⟨t,right⟩⟩
  letI : OrderTopology T := induced_orderTopology (Subtype.val : T → ℝ) Iff.rfl hits
  obtain ⟨ordered⟩ := Order.iso_of_countable_dense T ℚ
  exact ⟨_,ordered.toHomeomorph.isEmbedding.comp
    (embedded.codRestrict T (fun x => Or.inl (mem_range_self x)))⟩
abbrev CountableMetricEmbedsInRationals := problem_6_6_205

theorem irrationalClopenBasis : ZeroDimensional ↥IrrationalNumbers := by
  apply clopenLocalTest.mpr
  intro x U member opened
  obtain ⟨r,positive,inside⟩ := Metric.isOpen_iff.mp opened x member
  obtain ⟨a,lower,left⟩ := exists_rat_btwn (sub_lt_self x.val positive)
  obtain ⟨b,right,upper⟩ := exists_rat_btwn (lt_add_of_pos_right x.val positive)
  let V := (Subtype.val : IrrationalNumbers → ℝ) ⁻¹' Ioo (a:ℝ) b
  have closed : V = Subtype.val ⁻¹' Icc (a:ℝ) b := by
    ext y
    exact ⟨fun bounds => ⟨bounds.1.le,bounds.2.le⟩,fun bounds =>
      ⟨lt_of_le_of_ne bounds.1 (y.property.ne_rat a).symm,
        lt_of_le_of_ne bounds.2 (y.property.ne_rat b)⟩⟩
  refine ⟨V,⟨by rw [closed]; exact isClosed_Icc.preimage continuous_subtype_val,
    isOpen_Ioo.preimage continuous_subtype_val⟩,⟨left,right⟩,fun y belongs => inside ?_⟩
  change dist y.val x.val < r
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith [belongs.1],by linarith [belongs.2]⟩

theorem problem_6_6_208 : ∃ f : IrrationalNumbers → ℕ → Bool, IsEmbedding f :=
  binaryCode irrationalClopenBasis
abbrev IrrationalLineEmbedsInBinaryPower := problem_6_6_208

end Wilansky.TopologyForAnalysis.Chapter06

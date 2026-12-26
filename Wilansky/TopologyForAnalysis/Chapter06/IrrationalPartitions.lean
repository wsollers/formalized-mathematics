import Wilansky.TopologyForAnalysis.Chapter06.BinaryCodes
import Wilansky.TopologyForAnalysis.Chapter06.Powers
import Mathlib.Order.Disjointed
import Mathlib.Logic.Denumerable
import Mathlib.Topology.MetricSpace.Cauchy

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Topology TopologicalSpace Filter Metric Chapter01 Chapter02

namespace IrrationalCoding

abbrev Region := {U : Set ↥IrrationalNumbers // IsClopen U ∧ U.Nonempty}
abbrev realImage (U : Set ↥IrrationalNumbers) := Subtype.val '' U

private theorem rationalEdge (C : Region) : ∃ r : ℚ, (r : ℝ) ∈ closure (realImage C.val) := by
  obtain ⟨G,opened,description⟩ := isOpen_induced_iff.mp C.property.1.isOpen
  obtain ⟨x,member⟩ := C.property.2
  obtain ⟨q,inG⟩ := Rat.denseRange_cast.exists_mem_open opened
    ⟨x.val,show x ∈ Subtype.val ⁻¹' G by rwa [description]⟩
  refine ⟨q,_root_.mem_closure_iff.mpr ?_⟩
  intro U openU contains
  obtain ⟨z,⟨inside,also⟩,irrational⟩ := dense_irrational.inter_open_nonempty _
    (openU.inter opened) ⟨q,contains,inG⟩
  exact ⟨z,inside,⟨z,irrational⟩,by rw [← description]; exact also,rfl⟩

structure Split (C : Region) (n : ℕ) (q : ℚ) where
  piece : ℤ → Region
  subset : ∀ k, (piece k).val ⊆ C.val
  covers : ∀ x ∈ C.val, ∃ k, x ∈ (piece k).val
  separate : ∀ {x i j}, x ∈ (piece i).val → x ∈ (piece j).val → i = j
  small : ∀ k, ∀ x ∈ (piece k).val, ∀ y ∈ (piece k).val, dist x y < reciprocal n
  avoids : ∀ k, (q : ℝ) ∉ closure (realImage (piece k).val)

-- Omitting a second rational in the ambient closure forces infinitely many pieces.
private theorem splitExists (C : Region) (n : ℕ) (q : ℚ) : Nonempty (Split C n q) := by
  classical
  obtain ⟨r,edge⟩ := rationalEdge C
  let good (U : Set ↥IrrationalNumbers) := IsClopen U ∧ U ⊆ C.val ∧
    (∀ x ∈ U, ∀ y ∈ U, dist x y < reciprocal n) ∧
    (q : ℝ) ∉ closure (realImage U) ∧ (r : ℝ) ∉ closure (realImage U)
  have around (x : C.val) : ∃ U, good U ∧ x.val ∈ U := by
    have qr : 0 < dist x.val.val q := dist_pos.mpr (x.val.property.ne_rat _)
    have rr : 0 < dist x.val.val r := dist_pos.mpr (x.val.property.ne_rat _)
    let δ := min (reciprocal n) (min (dist x.val.val q) (dist x.val.val r)) / 2
    have positive : 0 < δ := by have := reciprocalPositive n; unfold δ; positivity
    obtain ⟨U,both,center,inside⟩ := clopenLocalTest.mp irrationalClopenBasis x.val _
      (show x.val ∈ C.val ∩ ball x.val δ from ⟨x.property,mem_ball_self positive⟩)
      (C.property.1.isOpen.inter isOpen_ball)
    have bound : closure (realImage U) ⊆ closedBall x.val.val δ := by
      refine closure_minimal ?_ isClosed_closedBall
      rintro _ ⟨u,h,rfl⟩
      exact (show dist u x.val < δ from (inside h).2).le
    have small : 2 * δ ≤ reciprocal n ∧ 2 * δ ≤ dist x.val.val q ∧
        2 * δ ≤ dist x.val.val r := by
      rw [← le_min_iff,← le_min_iff]
      unfold δ; linarith
    refine ⟨U,⟨both,fun _ h => (inside h).1,?_,?_,?_⟩,center⟩
    · intro u hu v hv
      have left : dist u x.val < δ := (inside hu).2
      have right : dist v x.val < δ := (inside hv).2
      linarith [small.1,dist_triangle_right u v x.val]
    · intro contains
      have near := mem_closedBall.mp (bound contains)
      rw [dist_comm] at near
      linarith [small.2.1]
    intro contains
    have near := mem_closedBall.mp (bound contains)
    rw [dist_comm] at near
    linarith [small.2.2]
  choose V valid contains using around
  obtain ⟨J,few,covers⟩ := (HereditarilyLindelofSpace.isLindelof C.val).elim_countable_subcover
    V (fun x => (valid x).1.isOpen) (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,contains ⟨x,h⟩⟩)
  obtain ⟨x,member⟩ := C.property.2
  obtain ⟨j,inJ,_⟩ := mem_iUnion₂.mp (covers member)
  obtain ⟨list,exhausts⟩ := few.exists_eq_range ⟨j,inJ⟩
  let W := V ∘ list
  have cover : C.val ⊆ ⋃ i, disjointed W i := by
    rw [iUnion_disjointed]
    intro y hy
    obtain ⟨u,selected,inside⟩ := mem_iUnion₂.mp (covers hy)
    rw [exhausts] at selected
    obtain ⟨k,rfl⟩ := selected
    exact mem_iUnion.mpr ⟨k,inside⟩
  let live := {i | (disjointed W i).Nonempty}
  have many : live.Infinite := by
    intro finite
    have inside : realImage C.val ⊆ ⋃ i ∈ live, realImage (W i) := by
      rintro _ ⟨u,hu,rfl⟩
      obtain ⟨i,belongs⟩ := mem_iUnion.mp (cover hu)
      exact mem_iUnion₂.mpr ⟨i,⟨u,belongs⟩,u,disjointed_subset W i belongs,rfl⟩
    have limit := closure_mono inside edge
    rw [finite.closure_biUnion] at limit
    obtain ⟨i,_,hit⟩ := mem_iUnion₂.mp limit
    exact (valid (list i)).2.2.2.2 hit
  letI := many.to_subtype
  obtain ⟨index⟩ := (inferInstance : Nonempty (ℤ ≃ live))
  have clopen (i : ℕ) : IsClopen (disjointed W i) := by
    rw [disjointed_eq_inter_compl]
    exact (valid (list i)).1.inter ((finite_lt_nat i).isClopen_biInter
      (f := fun j => (W j)ᶜ) fun j _ => (valid (list j)).1.compl)
  refine ⟨⟨fun k => ⟨_,clopen (index k).val,(index k).property⟩,
    fun k => (disjointed_subset W _).trans (valid (list _)).2.1,?_,?_,?_,?_⟩⟩
  · intro u hu
    obtain ⟨i,inside⟩ := mem_iUnion.mp (cover hu)
    obtain ⟨k,matched⟩ := index.surjective ⟨i,u,inside⟩
    exact ⟨k,by change u ∈ disjointed W (index k).val; rw [matched]; exact inside⟩
  · intro u i j first second
    by_contra distinct
    exact disjoint_left.mp (disjoint_disjointed W
      (show (index i).val ≠ (index j).val from fun h => distinct (index.injective (Subtype.ext h))))
      first second
  · intro k a ha b hb
    exact (valid (list (index k).val)).2.2.1 a (disjointed_subset W _ ha) b (disjointed_subset W _ hb)
  intro k hit
  exact (valid (list (index k).val)).2.2.2.1
    (closure_mono (image_mono (disjointed_subset W _)) hit)

def rationals := Classical.choose (exists_surjective_nat ℚ)
def divide (C : Region) (n : ℕ) := Classical.choice (splitExists C n (rationals n))
def root : Region := ⟨univ,isClopen_univ,by
  obtain ⟨x,h⟩ := dense_irrational.nonempty
  exact ⟨⟨x,h⟩,trivial⟩⟩

def node (s : ℕ → ℤ) : ℕ → Region
  | 0 => root
  | n+1 => (divide (node s n) n).piece (s n)

theorem nested (s : ℕ → ℤ) : Antitone (fun n => (node s n).val) :=
  antitone_nat_of_succ_le fun n => (divide (node s n) n).subset _

theorem liesOnBranch (s : ℕ → ℤ) : ∃ x, ∀ n, x ∈ (node s n).val := by
  choose u inside using fun n => (node s n).property.2
  have later (n m : ℕ) (le : n ≤ m) : u m ∈ (node s n).val := nested s le (inside m)
  have cauchy : CauchySeq (fun n => (u n).val) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε positive
    obtain ⟨k,bound⟩ := smallReciprocal positive
    exact ⟨k+1,fun i hi j hj => ((divide (node s k) k).small (s k) _ (later _ _ hi)
      _ (later _ _ hj)).trans bound⟩
  obtain ⟨r,limit⟩ := cauchySeq_tendsto_of_complete cauchy
  have contained (n : ℕ) : r ∈ closure (realImage (node s n).val) := by
    apply isClosed_closure.mem_of_tendsto limit
    filter_upwards [Ici_mem_atTop n] with m large
    exact subset_closure ⟨u m,later n m large,rfl⟩
  have irrational : Irrational r := by
    rintro ⟨q,rfl⟩
    obtain ⟨n,rfl⟩ := (show Function.Surjective rationals from
      Classical.choose_spec (exists_surjective_nat ℚ)) q
    exact (divide (node s n) n).avoids (s n) (contained (n+1))
  refine ⟨⟨r,irrational⟩,fun n => ?_⟩
  rw [← (node s n).property.1.isClosed.closure_eq,
    IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  exact contained n

theorem everyPoint (x : IrrationalNumbers) : ∃ s, ∀ n, x ∈ (node s n).val := by
  let pointed := {C : Region // x ∈ C.val}
  choose digit valid using fun (C : pointed) n => (divide C.val n).covers x C.property
  let route : ℕ → pointed := Nat.rec (motive := fun _ => pointed) ⟨root,trivial⟩
    (fun n C => ⟨_,valid C n⟩)
  let s := fun n => digit (route n) n
  have agrees (n : ℕ) : node s n = (route n).val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [node,ih]
  exact ⟨s,fun n => by rw [agrees]; exact (route n).property⟩

theorem samePrefix {s t : ℕ → ℤ} {x : IrrationalNumbers} (n : ℕ)
    (first : x ∈ (node s n).val) (second : x ∈ (node t n).val) :
    node s n = node t n ∧ ∀ i < n, s i = t i := by
  induction n with
  | zero => exact ⟨rfl,by simp⟩
  | succ n ih =>
    obtain ⟨same,earlier⟩ := ih (nested s (Nat.le_succ n) first) (nested t (Nat.le_succ n) second)
    rw [node,same] at first
    have last : s n = t n := (divide (node t n) n).separate first second
    refine ⟨by rw [node,node,same,last],fun i before => ?_⟩
    rcases (Nat.le_of_lt_succ before).eq_or_lt with rfl | lt
    · exact last
    exact earlier i lt

end IrrationalCoding

open IrrationalCoding

theorem problem_6_4_203 : Nonempty (↥IrrationalNumbers ≃ₜ (ℕ → ℤ)) := by
  choose encode tracks using everyPoint
  choose decode belongs using liesOnBranch
  have back (x : IrrationalNumbers) : decode (encode x) = x := by
    by_contra distinct
    obtain ⟨n,bound⟩ := smallReciprocal (dist_pos.mpr distinct)
    exact bound.not_ge ((divide (node (encode x) n) n).small (encode x n) _
      (belongs (encode x) (n+1)) _ (tracks x (n+1))).le
  have forward (s : ℕ → ℤ) : encode (decode s) = s := by
    funext n
    exact (samePrefix (n+1) (tracks (decode s) _) (belongs s _)).2 n (Nat.lt_succ_self n)
  refine ⟨⟨⟨encode,decode,back,forward⟩,continuous_pi fun n =>
    continuous_iff_continuousAt.mpr fun x => ?_,Metric.continuous_iff'.mpr ?_⟩⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [(node (encode x) (n+1)).property.1.isOpen.mem_nhds (tracks x _)] with y hy
    exact (samePrefix (n+1) hy (tracks y _)).2 n (Nat.lt_succ_self n)
  intro s ε positive
  obtain ⟨n,bound⟩ := smallReciprocal positive
  have fixed (k : ℕ) : ∀ᶠ t in 𝓝 s, node t k = node s k := by
    induction k with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ k ih =>
      have digit : ∀ᶠ t in 𝓝 s, t k = s k :=
        ((isOpen_discrete {s k}).preimage
          (continuous_apply (A := fun _ : ℕ => ℤ) k)).mem_nhds (x := s) rfl
      filter_upwards [ih,digit] with t eq entry
      rw [node,node,eq,entry]
  filter_upwards [fixed (n+1)] with t same
  have inside := belongs t (n+1)
  rw [same] at inside
  exact ((divide (node s n) n).small (s n) _ inside _ (belongs s (n+1))).trans bound
abbrev IrrationalsAreIntegerSequences := problem_6_4_203

theorem problem_6_6_204 : Nonempty ((ℕ → ↥IrrationalNumbers) ≃ₜ ↥IrrationalNumbers) := by
  obtain ⟨e⟩ := problem_6_4_203
  exact ⟨(Homeomorph.piCongrRight (fun _ : ℕ => e)).trans
    (Homeomorph.piCurry.symm.trans ((Homeomorph.piCongrLeft
      (Y := fun _ : ℕ => ℤ) Nat.pairEquiv).trans e.symm))⟩
abbrev IrrationalSequenceSpaceIsIrrationalLine := problem_6_6_204

theorem problem_6_6_207_b : Nonempty (↥IrrationalNumbers ≃ₜ ↥IrrationalNumbers × ↥IrrationalNumbers) ∧
    Composite ↥IrrationalNumbers := by
  obtain ⟨e⟩ := problem_6_4_203
  obtain ⟨shuffle⟩ := (inferInstance : Nonempty (ℕ ≃ ℕ ⊕ ℕ))
  let square := e.trans ((Homeomorph.piCongrLeft (Y := fun _ : ℕ ⊕ ℕ => ℤ) shuffle).trans
    (Homeomorph.sumArrowHomeomorphProdArrow.trans (e.symm.prodCongr e.symm)))
  have multiple : Nontrivial ↥IrrationalNumbers := e.symm.injective.nontrivial
  exact ⟨⟨square⟩,↥IrrationalNumbers,↥IrrationalNumbers,inferInstance,inferInstance,
    multiple,multiple,⟨square⟩⟩
abbrev IrrationalLineIsComposite := problem_6_6_207_b

end Wilansky.TopologyForAnalysis.Chapter06

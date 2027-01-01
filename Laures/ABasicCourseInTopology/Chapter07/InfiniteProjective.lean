import Laures.ABasicCourseInTopology.Chapter07.Radial
import Mathlib.Order.DirectedInverseSystem

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Set Topology ContinuousMap
open scoped unitInterval

namespace ProjectiveTower

abbrev Stage (n : ℕ) := RealProjective (2 + n)

def step (n : ℕ) : C(Stage n, Stage (n+1)) :=
  (toContinuousMap (exercise_7_3_123_cell (2+n)).choose).comp
    (pushLeft (rimLines (2+n)) (rimIn (2+n+1)))

lemma stepClosed (n : ℕ) : IsClosedEmbedding (step n) :=
  (exercise_7_3_123_cell (2+n)).choose.isClosedEmbedding.comp
    (exercise_2_4_47 (rimLines (2+n)))

lemma stepIso (n : ℕ) (x : Stage n) : Function.Bijective (FundamentalGroup.map (step n) x) := by
  obtain ⟨e,cap,bij⟩ := exercise_7_3_123_finite (2+n) (by omega) x
  -- The right-hand disk determines the inclusion on the entire old stage.
  have same : step n = (toContinuousMap e).comp
      (pushLeft (rimLines (2+n)) (rimIn (2+n+1))) := by
    ext y : 1
    obtain ⟨a,rfl⟩ := rimLinesOnto (2+n) y
    let f := rimLines (2+n)
    let g := rimIn (2+n+1)
    change (exercise_7_3_123_cell (2+n)).choose (pushLeft f g (f a)) = e (pushLeft f g (f a))
    rw [pushCommutes f g a]
    exact ((exercise_7_3_123_cell (2+n)).choose_spec (g a)).trans (cap (g a)).symm
  rw [same]
  exact bij

private def successor {k : ℕ} : Stage k → Stage (k+1) := step k

def climb (i j : ℕ) (h : i ≤ j) : Stage i → Stage j :=
  @Nat.leRecOn Stage i j h @successor

lemma climbClosed (i j : ℕ) (h : i ≤ j) : IsClosedEmbedding (climb i j h) := by
  induction h with
  | refl =>
    rw [show climb i i le_rfl = _root_.id from
      funext fun x => Nat.leRecOn_self (C := Stage) (next := @successor) x]
    exact .id
  | @step j h ih =>
    have eq : climb i (j+1) (Nat.le.step h) = step j ∘ climb i j h :=
      funext fun x => Nat.leRecOn_succ (C := Stage) (next := @successor) h x
    rw [eq]
    exact (stepClosed j).comp ih

def advance (i j : ℕ) (h : i ≤ j) : C(Stage i,Stage j) :=
  ⟨climb i j h,(climbClosed i j h).continuous⟩

instance : DirectedSystem Stage (advance · · ·) where
  map_self _ x := Nat.leRecOn_self (C := Stage) (next := @successor) x
  map_map _ _ _ h k x := (Nat.leRecOn_trans (C := Stage) (next := @successor) h k x).symm

lemma finiteIso (n : ℕ) (x : Stage 0) :
    Function.Bijective (FundamentalGroup.map (advance 0 n (Nat.zero_le n)) x) := by
  induction n with
  | zero =>
    have eq : advance 0 0 le_rfl = ContinuousMap.id _ :=
      DFunLike.ext _ _ fun y => Nat.leRecOn_self (C := Stage) (next := @successor) y
    rw [eq]
    have unit : ⇑(FundamentalGroup.map (ContinuousMap.id (Stage 0)) x) = _root_.id := by
      funext p
      obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      rfl
    rw [unit]
    exact Function.bijective_id
  | succ n ih =>
    let f := advance 0 n (Nat.zero_le n)
    have eq : advance 0 (n+1) (Nat.zero_le _) = (step n).comp f :=
      DFunLike.ext _ _ fun y =>
        Nat.leRecOn_succ (C := Stage) (next := @successor) (Nat.zero_le n) (h2 := Nat.zero_le (n+1)) y
    rw [eq]
    have comp : ⇑(FundamentalGroup.map ((step n).comp f) x) =
        FundamentalGroup.map (step n) (f x) ∘ FundamentalGroup.map f x := by
      funext p
      obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      rfl
    rw [comp]
    exact (stepIso n (f x)).comp ih

def Space := DirectLimit Stage advance

def insertStage (n : ℕ) (x : Stage n) : Space :=
  (⟦⟨n,x⟩⟧ : DirectLimit Stage advance)

instance : TopologicalSpace Space :=
  ⨆ n, TopologicalSpace.coinduced (insertStage n) inferInstance

lemma closedTest {s : Set Space} :
    IsClosed s ↔ ∀ n, IsClosed (insertStage n ⁻¹' s) := by
  change IsClosed[⨆ n, TopologicalSpace.coinduced (insertStage n) inferInstance] s ↔ _
  simp only [isClosed_iSup_iff,isClosed_coinduced]

def intoLimit (n : ℕ) : C(Stage n,Space) :=
  ⟨insertStage n,continuous_iff_coinduced_le.mpr (le_iSup
    (fun i => TopologicalSpace.coinduced (insertStage i) inferInstance) n)⟩

lemma compatible {i j : ℕ} (h : i ≤ j) (x : Stage i) :
    intoLimit j (advance i j h x) = intoLimit i x :=
  DirectLimit.mk_apply (f := advance) i j x h

lemma faithful (n : ℕ) : Function.Injective (intoLimit n) :=
  DirectLimit.mk_injective advance (fun i j h => (climbClosed i j h).injective) n

lemma embedded (n : ℕ) : IsClosedEmbedding (intoLimit n) := by
  refine .of_continuous_injective_isClosedMap (intoLimit n).continuous (faithful n) ?_
  intro s hs
  apply closedTest.mpr
  intro k
  change IsClosed (intoLimit k ⁻¹' (intoLimit n '' s))
  rcases le_total n k with h|h
  · have eq : intoLimit k ⁻¹' (intoLimit n '' s) = advance n k h '' s := by
      ext y
      constructor
      · rintro ⟨x,hx,e⟩
        exact ⟨x,hx,faithful k ((compatible h x).trans e)⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,(compatible h x).symm⟩
    rw [eq]
    exact (climbClosed n k h).isClosedMap _ hs
  · have eq : intoLimit k ⁻¹' (intoLimit n '' s) = advance k n h ⁻¹' s := by
      ext y
      change intoLimit k y ∈ intoLimit n '' s ↔ advance k n h y ∈ s
      constructor
      · rintro ⟨z,hz,e⟩
        rwa [← faithful n (e.trans (compatible h y).symm)]
      · intro hy
        exact ⟨_,hy,compatible h y⟩
    rw [eq]
    exact hs.preimage (advance k n h).continuous

lemma nested {i j : ℕ} (h : i ≤ j) : range (intoLimit i) ⊆ range (intoLimit j) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,compatible h x⟩

lemma compactStage {K : Set Space} (compact : IsCompact K) :
    ∃ n, K ⊆ range (intoLimit n) := by
  by_contra noStage
  have escape (n : ℕ) : ∃ x ∈ K, x ∉ range (intoLimit n) :=
    Set.not_subset.mp (fun h => noStage ⟨n,h⟩)
  choose x inside outside using escape
  -- Each tail meets a fixed stage in only finitely many points.
  let tail (n : ℕ) := x '' Ici n
  have closed (n : ℕ) : IsClosed (tail n) := by
    apply closedTest.mpr
    intro k
    letI := Chapter03.exercise_3_2_62_real (2+k)
    change IsClosed (intoLimit k ⁻¹' tail n)
    have small : intoLimit k ⁻¹' tail n ⊆ intoLimit k ⁻¹' (x '' Iio k) := by
      rintro y ⟨j,_,eq⟩
      exact ⟨j,lt_of_not_ge (fun h => outside j (nested h ⟨y,eq.symm⟩)),eq⟩
    exact ((((finite_Iio k).image x).preimage (faithful k).injOn).subset small).isClosed
  have empty : K ∩ ⋂ n, tail n = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro y ⟨_,hy⟩
    obtain ⟨k,z,eq⟩ := DirectLimit.exists_eq_mk advance y
    obtain ⟨j,hj,e⟩ := mem_iInter.mp hy k
    exact outside j (nested hj ⟨z,eq.symm.trans e.symm⟩)
  have decreasing : Antitone tail := fun _ _ h => image_mono (Ici_subset_Ici.mpr h)
  obtain ⟨n,hn⟩ := compact.elim_directed_family_closed tail closed empty
    (fun i j => ⟨max i j,decreasing (le_max_left _ _),decreasing (le_max_right _ _)⟩)
  exact Set.notMem_empty (x n) (hn ▸ (show x n ∈ K ∩ tail n from ⟨inside n,n,self_mem_Ici,rfl⟩))

lemma factor {T : Type} [TopologicalSpace T] [CompactSpace T] (f : C(T,Space)) :
    ∃ n, ∃ g : C(T,Stage n), ∀ t, intoLimit n (g t) = f t := by
  obtain ⟨n,hn⟩ := compactStage (isCompact_range f.continuous)
  have lifts (t : T) : ∃ y, intoLimit n y = f t := hn ⟨t,rfl⟩
  choose g hg using lifts
  have c : Continuous g := (embedded n).isEmbedding.continuous_iff.mpr
    (f.continuous.congr fun t => (hg t).symm)
  exact ⟨n,⟨g,c⟩,hg⟩

end ProjectiveTower

open ProjectiveTower in
theorem exercise_7_3_123_infinite (x : RealProjective 2) :
    Function.Bijective (FundamentalGroup.map (intoLimit 0) x) := by
  constructor
  · intro a b eq
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
    have same : (p.map (intoLimit 0).continuous).Homotopic (q.map (intoLimit 0).continuous) :=
      Path.Homotopic.Quotient.eq.mp eq
    obtain ⟨H⟩ := same
    obtain ⟨n,G,e⟩ := factor H.toHomotopy.toContinuousMap
    apply (finiteIso n x).1
    change Path.Homotopic.Quotient.mk (p.map (advance 0 n (Nat.zero_le n)).continuous) =
      Path.Homotopic.Quotient.mk (q.map (advance 0 n (Nat.zero_le n)).continuous)
    apply Path.Homotopic.Quotient.eq.mpr
    refine ⟨{
      toFun := G
      continuous_toFun := G.continuous
      map_zero_left := fun t => faithful n ((e (0,t)).trans
        ((H.apply_zero t).trans (compatible (Nat.zero_le n) (p t)).symm))
      map_one_left := fun t => faithful n ((e (1,t)).trans
        ((H.apply_one t).trans (compatible (Nat.zero_le n) (q t)).symm))
      prop' := fun t s hs => faithful n ((e (t,s)).trans
        ((H.eq_fst t hs).trans (compatible (Nat.zero_le n) (p s)).symm)) }⟩
  · intro a
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    obtain ⟨n,g,e⟩ := factor p.toContinuousMap
    let f := advance 0 n (Nat.zero_le n)
    let q : Path (f x) (f x) :=
      ⟨g,faithful n ((e 0).trans (p.source.trans (compatible (Nat.zero_le n) x).symm)),
        faithful n ((e 1).trans (p.target.trans (compatible (Nat.zero_le n) x).symm))⟩
    obtain ⟨b,hb⟩ := (finiteIso n x).2 (Path.Homotopic.Quotient.mk q)
    obtain ⟨r,rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
    have hom : (r.map f.continuous).Homotopic q := Path.Homotopic.Quotient.eq.mp hb
    obtain ⟨H⟩ := hom
    refine ⟨Path.Homotopic.Quotient.mk r,Path.Homotopic.Quotient.eq.mpr ⟨{
      toFun := intoLimit n ∘ H
      continuous_toFun := (intoLimit n).continuous.comp H.continuous
      map_zero_left := fun t => (congrArg (intoLimit n) (H.apply_zero t)).trans
        (compatible (Nat.zero_le n) (r t))
      map_one_left := fun t => (congrArg (intoLimit n) (H.apply_one t)).trans (e t)
      prop' := fun t s hs => (congrArg (intoLimit n) (H.eq_fst t hs)).trans
        (compatible (Nat.zero_le n) (r s)) }⟩⟩
abbrev InfiniteProjectiveInclusionIso := exercise_7_3_123_infinite

end Laures.ABasicCourseInTopology.Chapter07

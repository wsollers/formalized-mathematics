import Trench.IntroductionToRealAnalysis.Chapter05.Taylor
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Metric
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial IteratedPartial Mixed p012_l38)
variable {n : ℕ} {S : Set (E n)} {f : E n → ℝ}

private def mask (s : Finset (Fin n)) (v : E n) := ∑ j ∈ s, v j • axis j

private def alongAxes (S : Set (E n)) (g : E n → ℝ) :=
  ∀ x ∈ S, ∀ i : Fin n, ContinuousAt (fun t : ℝ => g (x+t • axis i)) 0

-- Separate continuity does not give a neighborhood of the original point.
-- Baire selects a common open patch of the old coordinates for an interval of new ones.
private theorem patch (s : Finset (Fin n)) {x : E n} {g : E n → ℝ}
    (o : IsOpen S) (a : alongAxes S g) (hx : x ∈ S) (p : 0 < g x) :
    ∃ v : E n, ∀ᶠ w in 𝓝 v, x+mask s w ∈ S ∧ 0 < g (x+mask s w) := by
  classical
  induction s using Finset.induction_on generalizing S x g with
  | empty => exact ⟨0,Eventually.of_forall fun _ => by simpa [mask] using And.intro hx p⟩
  | @insert i s hi ih =>
    obtain ⟨r,hr,hS⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hx)
    let c := g x/2
    let I := interior {t : ℝ | path x (axis i) t ∈ ball x r ∧ c < g (path x (axis i) t)}
    have hI : (0:ℝ) ∈ I := by
      apply mem_interior_iff_mem_nhds.mpr
      exact inter_mem ((pathDeriv x (axis i) 0).continuousAt.preimage_mem_nhds
        (show ball x r ∈ 𝓝 (path x (axis i) 0) by simpa [path] using ball_mem_nhds x hr))
        ((a x hx i).preimage_mem_nhds (lt_mem_nhds (by simpa [c] using half_lt_self p)))
    obtain ⟨B,count,ne,basis⟩ := TopologicalSpace.exists_countable_basis (E n)
    letI : Countable B := count.to_subtype
    let y := fun (w : E n) (t : ℝ) => x+mask s w+t • axis i
    let W := fun V : B => {t : ℝ | ∀ w ∈ V.val, y w t ∈ ball x r ∧ c < g (y w t)}
    let F := fun V : B => Iᶜ ∪ closure (W V)
    have cover : ⋃ V, F V = univ := by
      apply eq_univ_of_forall
      intro t
      by_cases ht : t ∈ I
      · have m : path x (axis i) t ∈ ball x r ∧ c < g (path x (axis i) t) :=
          interior_subset (s := {t : ℝ | path x (axis i) t ∈ ball x r ∧ c < g (path x (axis i) t)}) ht
        have b : alongAxes (ball x r) (fun z => g z-c) := fun z hz j =>
          (a z (hS (ball_subset_closedBall hz)) j).sub continuousAt_const
        obtain ⟨u,hu⟩ := ih isOpen_ball b m.1 (sub_pos.mpr m.2)
        obtain ⟨V,hV,_,sub⟩ := basis.mem_nhds_iff.mp hu
        refine mem_iUnion.mpr ⟨⟨V,hV⟩,Or.inr (subset_closure ?_)⟩
        intro w hw
        have l := sub hw
        rw [show y w t = path x (axis i) t+mask s w by unfold y path; abel]
        exact ⟨l.1,sub_pos.mp l.2⟩
      · obtain ⟨V,hV,_,_⟩ := basis.mem_nhds_iff.mp (univ_mem : univ ∈ 𝓝 x)
        exact mem_iUnion.mpr ⟨⟨V,hV⟩,Or.inl ht⟩
    have dense := dense_iUnion_interior_of_closed (f := F)
      (fun _ => isOpen_interior.isClosed_compl.union isClosed_closure) cover
    obtain ⟨t,ht,ti⟩ := dense.exists_mem_open (show IsOpen I from isOpen_interior) ⟨0,hI⟩
    obtain ⟨V,hV⟩ := mem_iUnion.mp ht
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr (show V.val ≠ ∅ from
      fun e => ne (e ▸ V.property))
    let d := (t-v i) • axis i
    have u : (v+d) i = t := by simp [d,axis]
    have m : ∀ᶠ w in 𝓝 (v+d), w i ∈ I ∩ interior (F V) :=
      (coord i).continuousAt.preimage_mem_nhds
        ((isOpen_interior.inter isOpen_interior).mem_nhds (by rw [u]; exact ⟨ti,hV⟩))
    have b : ∀ᶠ w in 𝓝 (v+d), w-d ∈ V.val :=
      (continuousAt_id.sub continuousAt_const).preimage_mem_nhds
        ((basis.isOpen V.property).mem_nhds (by change v+d-d ∈ V.val; rwa [add_sub_cancel_right]))
    refine ⟨v+d,?_⟩
    filter_upwards [m,b] with w hw bw
    have e : x+mask (insert i s) w = y (w-d) (w i) := by
      have q : mask s (w-d) = mask s w := by
        apply Finset.sum_congr rfl
        intro j hj
        have h : j ≠ i := fun h => hi (h ▸ hj)
        simp [d,axis,EuclideanSpace.single_apply,h,h.symm]
      unfold y
      rw [q,mask,Finset.sum_insert hi,mask]; abel
    rw [e]
    have z := mem_closure_iff_frequently.mp ((interior_subset hw.2).resolve_left
      (show w i ∉ Iᶜ from not_not.mpr hw.1))
    have mem : y (w-d) (w i) ∈ S := hS (isClosed_closedBall.mem_of_frequently_of_tendsto
      (z.mono fun _ h => ball_subset_closedBall (h _ bw).1)
      (pathDeriv (x+mask s (w-d)) (axis i) (w i)).continuousAt.tendsto)
    have l : ContinuousAt (fun t => g (y (w-d) t)) (w i) := by
      have k := (a _ mem i).tendsto.comp
        (show Tendsto (fun t : ℝ => t-w i) (𝓝 (w i)) (𝓝 0) by
          simpa using! (continuousAt_id.sub continuousAt_const :
            ContinuousAt (fun t : ℝ => t-w i) (w i)).tendsto)
      have eq (s : ℝ) : y (w-d) (w i)+(s-w i) • axis i = y (w-d) s := by
        unfold y; rw [sub_smul]; abel
      simpa only [Function.comp_def,eq,zero_smul,add_zero] using! k
    exact ⟨mem,lt_of_lt_of_le (half_pos p) (le_of_tendsto_of_tendsto_of_frequently
      (tendsto_const_nhds (x := c)) l.tendsto (z.mono fun _ h => (h _ bw).2.le))⟩

def allPartials (S : Set (E n)) (f : E n → ℝ) :=
  ∀ (l : List (Fin n)) x, x ∈ S → ∀ i,
    HasPartial (IteratedPartial f l) (part (IteratedPartial f l) x i) x i

theorem allPartials.next (d : allPartials S f) (i : Fin n) : allPartials S (slice f i) :=
  fun l => d (i :: l)

-- A failure of Euler's equation would persist on an open patch with bounded
-- second entries. There the first partials are continuous, so the chain rule applies.
theorem eulerByAxes {r : ℝ} {x : E n} (h : p367_l61 S f r) (d : allPartials S f)
    (hx : x ∈ S) : ∑ i, x i*part f x i = r*f x := by
  let D := fun z => ∑ i, ∑ j, |Mixed f j i z|
  let M := D x+1
  have m : 0 ≤ M := by unfold M D; positivity
  let g := fun z : E n => min |(∑ i, z i*part f z i)-r*f z| (M-D z)
  have a : alongAxes S g := by
    intro z hz k
    have e (l : List (Fin n)) :
        ContinuousAt (fun t : ℝ => IteratedPartial f l (z+t • axis k)) 0 :=
      (show HasDerivAt (fun t : ℝ => IteratedPartial f l (z+t • axis k))
        (part (IteratedPartial f l) z k) 0 from d l z hz k).continuousAt
    apply ContinuousAt.inf
    · apply ContinuousAt.abs
      apply ContinuousAt.sub
      · exact tendsto_finsetSum _ fun i _ =>
          ((ray z (axis k) i).continuousAt.mul (e [i])).tendsto
      · exact continuousAt_const.mul (e [])
    · exact continuousAt_const.sub (tendsto_finsetSum _ fun i _ =>
        tendsto_finsetSum _ fun j _ => (e [i,j]).abs.tendsto)
  by_contra bad
  obtain ⟨v,hv⟩ := patch Finset.univ h.1 a hx
    (lt_min (abs_pos.mpr (sub_ne_zero.mpr bad)) (sub_pos.mpr (lt_add_one _)))
  have b : ∀ᶠ z in 𝓝 (x+v), z ∈ S ∧ 0 < g z := by
    have t : Tendsto (fun z : E n => z-x) (𝓝 (x+v)) (𝓝 v) := by
      simpa using! (continuousAt_id.sub continuousAt_const :
        ContinuousAt (fun z : E n => z-x) (x+v)).tendsto
    filter_upwards [t.eventually hv] with z hz
    simpa only [mask,p012_l38 (z-x),show x+(z-x) = z by abel] using hz
  have c (i : Fin n) : ContinuousAt (slice f i) (x+v) := by
    apply exercise_5_3_15 m
    filter_upwards [b] with z hz
    intro j
    refine ⟨Mixed f j i z,d [i] z hz.1 j,?_⟩
    have u : D z < M := sub_pos.mp (lt_min_iff.mp hz.2).2
    exact le_trans (Finset.single_le_sum (f := fun j => |Mixed f j i z|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
      (le_trans (Finset.single_le_sum (f := fun i => ∑ j, |Mixed f j i z|)
        (fun _ _ => by positivity) (Finset.mem_univ i)) u.le)
  have y := b.self_of_nhds
  have q := exercise_5_4_8 h y.1
    (theorem_5_3_10 (b.mono fun z hz => d [] z hz.1) c).differentiableAt
  have bad := (lt_min_iff.mp y.2).1
  rw [q,sub_self,abs_zero] at bad
  exact lt_irrefl _ bad

end Trench.IntroductionToRealAnalysis.Chapter05

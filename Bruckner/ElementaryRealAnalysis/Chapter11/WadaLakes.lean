import Bruckner.ElementaryRealAnalysis.Chapter11.ConnectedLakes
import Bruckner.ElementaryRealAnalysis.Chapter11.WadaCollars
import Bruckner.ElementaryRealAnalysis.Chapter11.WadaMotion
import Bruckner.ElementaryRealAnalysis.Chapter11.WadaSchedule
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! PDF 705 and 707. At each turn enlarge the three ponds by disjoint
collars. Move a point of the designated collar into the target by a
homeomorphism supported on the old dry interior. This stretches a canal
without moving any old water, meeting another pond or making a loop. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set Metric

namespace Wada

private abbrev island := ball (0 : Rn 2) 1

structure Stage where
  pond : Fin 3 → Set (Rn 2)
  disk : ∀ i, Disk (pond i)
  inside : ∀ i, closure (pond i) ⊆ island
  apart : ∀ i j, i ≠ j → Disjoint (closure (pond i)) (closure (pond j))

private theorem rooms (K : Fin 3 → Set (Rn 2)) (hc : ∀ i, IsClosed (K i))
    (hn : ∀ i, (K i).Nonempty) (hi : ∀ i, K i ⊆ island)
    (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) :
    ∃ V : Fin 3 → Set (Rn 2), (∀ i, IsOpen (V i)) ∧ (∀ i, K i ⊆ V i) ∧
      (∀ i, V i ⊆ island) ∧ ∀ i j, i ≠ j → Disjoint (V i) (V j) := by
  let V (i : Fin 3) := island ∩ ⋂ j : {j : Fin 3 // i ≠ j},
    {x | infDist x (K i) < infDist x (K j)}
  refine ⟨V, fun i => isOpen_ball.inter (isOpen_iInter_of_finite fun j =>
    isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)), ?_,
    fun _ => inter_subset_left, ?_⟩
  · intro i x hx
    refine ⟨hi i hx, mem_iInter.mpr fun j => ?_⟩
    change infDist x (K i) < infDist x (K j)
    rw [infDist_zero_of_mem hx]
    exact ((hc j).notMem_iff_infDist_pos (hn j)).mp (disjoint_left.mp (hd i j j.property) hx)
  · intro i j hij
    refine disjoint_left.mpr fun x hx hy => ?_
    have h : infDist x (K i) < infDist x (K j) := mem_iInter.mp hx.2 ⟨j, hij⟩
    exact h.not_ge (show infDist x (K j) < infDist x (K i) from
      mem_iInter.mp hy.2 ⟨i, hij.symm⟩).le

private theorem roundDisk (x : Rn 2) {r : ℝ} (hr : 0 < r) : Disk (ball x r) := by
  let e : Rn 2 ≃ₜ Rn 2 := Homeomorph.smulOfNeZero r hr.ne'
  refine ⟨e.trans (Homeomorph.addLeft x), ?_⟩
  have he : e '' ball 0 1 = ball 0 r := by
    change (r • ·) '' ball (0 : Rn 2) 1 = _
    rw [smul_image_ball hr.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  change ball x r = ((fun z => x + z) ∘ e) '' ball 0 1
  rw [image_comp, he]
  ext y
  constructor
  · intro hy
    refine ⟨y - x, ?_, by abel⟩
    simpa only [mem_ball, dist_eq_norm, sub_zero] using hy
  · rintro ⟨z, hz, rfl⟩
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hz

private theorem start : Nonempty Stage := by
  let c (i : Fin 3) := EuclideanSpace.single (0 : Fin 2) ((i.val : ℝ) / 4)
  have cin (i : Fin 3) : c i ∈ island := by
    have h : (i.val : ℝ) < 3 := by exact_mod_cast i.isLt
    rw [show island = ball (0 : Rn 2) 1 from rfl, mem_ball, dist_zero_right]
    simp only [c, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (Nat.cast_nonneg i.val) (by norm_num : (0 : ℝ) ≤ 4))]
    linarith
  have inj : Function.Injective c := by
    intro i j hij
    have e := congrArg (fun x : Rn 2 => x 0) hij
    have eq : (i.val : ℝ) / 4 = (j.val : ℝ) / 4 := by
      simpa only [c, EuclideanSpace.single_apply, if_true] using e
    exact Fin.ext (by exact_mod_cast (show (i.val : ℝ) = j.val by linarith))
  obtain ⟨V, ho, hcv, hi, hd⟩ := rooms (fun i => {c i}) (fun _ => isClosed_singleton)
    (fun _ => singleton_nonempty _) (fun i => singleton_subset_iff.mpr (cin i))
    (fun _ _ h => disjoint_singleton.mpr (inj.ne h))
  have h (i : Fin 3) : ∃ r > 0, closedBall (c i) r ⊆ V i :=
    nhds_basis_closedBall.mem_iff.mp ((ho i).mem_nhds (hcv i (mem_singleton _)))
  choose r hr hsub using h
  have hv (i : Fin 3) : closure (ball (c i) (r i)) ⊆ V i :=
    closure_ball_subset_closedBall.trans (hsub i)
  exact ⟨⟨fun i => ball (c i) (r i), fun i => roundDisk _ (hr i),
    fun i => (hv i).trans (hi i), fun i j h => (hd i j h).mono (hv i) (hv j)⟩⟩

def Stage.dry (P : Stage) := island \ ⋃ i, closure (P.pond i)

private theorem dryConnected (P : Stage) : IsPreconnected P.dry := by
  have aux (J : Set (Fin 3)) (hj : J.Finite) :
      IsPreconnected (island \ ⋃ i ∈ J, closure (P.pond i)) := by
    induction J, hj using Set.Finite.induction_on with
    | empty => simpa [island] using (convex_ball (0 : Rn 2) 1).isPreconnected
    | @insert i J hni hJ ih =>
      have hi : closure (P.pond i) ⊆ island \ ⋃ j ∈ J, closure (P.pond j) := by
        intro x hx
        refine ⟨P.inside i hx, ?_⟩
        intro he
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp he
        exact disjoint_left.mp (P.apart i j (fun h => hni (h.symm ▸ hj))) hx hxj
      have ho : IsOpen (island \ ⋃ j ∈ J, closure (P.pond j)) :=
        isOpen_ball.sdiff (hJ.isClosed_biUnion fun _ _ => isClosed_closure)
      have he : (island \ ⋃ j ∈ insert i J, closure (P.pond j)) =
          (island \ ⋃ j ∈ J, closure (P.pond j)) \ closure (P.pond i) := by
        rw [biUnion_insert]
        ext x
        simp only [mem_sdiff, mem_union, not_or]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
      rw [he]
      exact (P.disk i).remove ho ih hi
  simpa [Stage.dry] using aux Set.univ (finite_univ : (Set.univ : Set (Fin 3)).Finite)

private theorem stretch (P : Stage) (B : Set (Rn 2)) (i : Fin 3) :
    ∃ Q : Stage, (∀ j, closure (P.pond j) ⊆ Q.pond j) ∧
      (((B ∩ island) \ ⋃ j, closure (P.pond j)).Nonempty → (B ∩ Q.pond i).Nonempty) := by
  obtain ⟨V, ho, hp, hi, hd⟩ := rooms (fun j => closure (P.pond j))
    (fun _ => isClosed_closure) (fun j => (P.disk j).connected.nonempty.mono subset_closure)
    P.inside P.apart
  choose W hw hsub hroom hband using fun j => (P.disk j).collar (ho j) (hp j)
  obtain ⟨x, hx, hxold⟩ := hband i
  have hxd : x ∈ P.dry := by
    have hv := hroom i (subset_closure hx)
    refine ⟨hi i hv, ?_⟩
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    by_cases he : i = j
    · subst j; exact hxold hj
    exact disjoint_left.mp (hd i j he) hv (hp j hj)
  have motion : ∃ e : Rn 2 ≃ₜ Rn 2, (∀ z ∉ P.dry, e z = z) ∧
      (((B ∩ island) \ ⋃ j, closure (P.pond j)).Nonempty → e x ∈ B) := by
    by_cases h : ((B ∩ island) \ ⋃ j, closure (P.pond j)).Nonempty
    · obtain ⟨y, ⟨hy, hyi⟩, hyd⟩ := h
      obtain ⟨e, he, hfix⟩ := move
        (show IsOpen P.dry from isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ =>
          isClosed_closure)) (dryConnected P) hxd (show y ∈ P.dry from ⟨hyi, hyd⟩)
      exact ⟨e, hfix, fun _ => he.symm ▸ hy⟩
    · exact ⟨Homeomorph.refl _, fun _ _ => rfl, fun hc => (h hc).elim⟩
  obtain ⟨e, hfix, hit⟩ := motion
  have he (j : Fin 3) : Disk (e '' W j) := by
    obtain ⟨g, hg⟩ := hw j
    exact ⟨g.trans e, by rw [hg, image_image]; rfl⟩
  have hin (j : Fin 3) : closure (e '' W j) ⊆ island := by
    rw [← e.image_closure]
    rintro _ ⟨z, hz, rfl⟩
    by_contra h
    have eq := e.injective (hfix (e z) (fun h' => h h'.1))
    exact h (eq.symm ▸ hi j (hroom j hz))
  have hdis (j k : Fin 3) (hjk : j ≠ k) :
      Disjoint (closure (e '' W j)) (closure (e '' W k)) := by
    rw [← e.image_closure, ← e.image_closure]
    apply disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw', heq⟩
    obtain rfl := e.injective heq
    exact disjoint_left.mp (hd j k hjk) (hroom j hz) (hroom k hw')
  refine ⟨⟨fun j => e '' W j, he, hin, hdis⟩, fun j z hz => ?_, fun h => ?_⟩
  · exact ⟨z, hsub j hz, hfix z (fun h => h.2 (mem_iUnion.mpr ⟨j, hz⟩))⟩
  · exact ⟨e x, hit h, x, hx, rfl⟩

end Wada

open Wada

theorem p705_l13_lakes :
    ∃ (L : Fin 3 → Set (Rn 2)) (B : Set (Rn 2)),
      (∀ i, IsOpen (L i) ∧ IsConnected (L i) ∧ L i ⊆ ball 0 1 ∧ frontier (L i) = B) ∧
      (∀ i j, i ≠ j → Disjoint (L i) (L j)) ∧ IsPreconnected B ∧ sphere 0 1 ⊆ B := by
  obtain ⟨T, c, hT, hb⟩ := schedule
  choose step grow hit using fun k P => stretch P (T k) (c k)
  let P : ℕ → Stage := Nat.rec (Classical.choice start) step
  let U (k : ℕ) := (P k).pond
  have hg (k : ℕ) (i : Fin 3) : closure (U k i) ⊆ U (k+1) i := grow k (P k) i
  have hm (i : Fin 3) : Monotone (fun k => U k i) :=
    monotone_nat_of_le_succ fun k => subset_closure.trans (hg k i)
  have ho (k : ℕ) (i : Fin 3) : IsOpen (U k i) := ((P k).disk i).openSet
  have hi (k : ℕ) (i : Fin 3) : closure (U k i) ⊆ ball 0 1 := (P k).inside i
  have hd (k : ℕ) (i j : Fin 3) (h : i ≠ j) : Disjoint (U k i) (U k j) :=
    ((P k).apart i j h).mono subset_closure subset_closure
  obtain ⟨B, he, hc, hs, _⟩ := p705_l14_corrected U ho
    (fun k i => subset_closure.trans (hi k i)) hd (fun k i => ((P k).disk i).bank)
    hm (near hT hb ho hg hi (fun k => hit k (P k)))
  refine ⟨fun i => ⋃ k, U k i, B, fun i => ⟨isOpen_iUnion fun k => ho k i, ?_,
    iUnion_subset fun k => subset_closure.trans (hi k i), he i⟩, ?_, hc, hs⟩
  · obtain ⟨x, hx⟩ := ((P 0).disk i).connected.nonempty
    exact ⟨⟨x, mem_iUnion.mpr ⟨0, hx⟩⟩, isPreconnected_iUnion
      ⟨x, mem_iInter.mpr fun k => hm i (Nat.zero_le k) hx⟩
      (fun k => ((P k).disk i).connected.isPreconnected)⟩
  · intro i j hij
    refine disjoint_left.mpr fun z hz hw => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    obtain ⟨l, hl⟩ := mem_iUnion.mp hw
    exact disjoint_left.mp (hd (max k l) i j hij)
      (hm i (le_max_left k l) hk) (hm j (le_max_right k l) hl)

abbrev ThreeConnectedLakesShareAConnectedFrontier := p705_l13_lakes

end Bruckner.ElementaryRealAnalysis.Chapter11

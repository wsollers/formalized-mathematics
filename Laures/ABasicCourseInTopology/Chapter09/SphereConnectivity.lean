import Laures.ABasicCourseInTopology.Chapter09.HigherGroups
import Laures.ABasicCourseInTopology.Chapter02.Projective
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Tactic.Abel
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Order.ProjIcc

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter07 NormedSpace Set
open scoped unitInterval

namespace SphereConnectivity
variable {m n : ℕ} {b : UnitSphere n}

-- Approximate in the ambient vector space. Even after adding a free
-- multiple of the base vector, the smooth image has dimension at most m+1.
private lemma avoidLine (dim : m < n) (a : ↥(GenLoop (Fin m) (↥(UnitSphere n)) b)) :
    ∃ g : C(Box m,Rn (n+1)), (∀ z, dist (g z) (a.val z).val < 1) ∧
      ∀ z (r : ℝ), g z + r • b.val ≠ 0 := by
  let clamp (x : Fin m → ℝ) : Box m := fun i => projIcc 0 1 zero_le_one (x i)
  have hc : Continuous clamp := continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)
  let f (x : Fin m → ℝ) := (a.val (clamp x)).val
  have hf : Continuous f := (a.val.continuous.comp hc).subtype_val
  obtain ⟨h,smooth,near,_⟩ := hf.exists_contDiff_approx 1
    (ε := fun _ => (1/2 : ℝ)) continuous_const (fun _ => by norm_num)
  let sweep (p : (Fin m → ℝ) × ℝ) := h p.1 + p.2 • b.val
  have hs : ContDiff ℝ 1 sweep :=
    (smooth.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
  have dense : Dense (range sweep)ᶜ :=
    hs.dense_compl_range_of_finrank_lt_finrank (by
      simpa [Rn,Module.finrank_pi] using Nat.succ_lt_succ dim)
  obtain ⟨y,miss,small⟩ := Metric.mem_closure_iff.mp (dense 0) (1/2) (by norm_num)
  rw [dist_zero_left] at small
  let coords (z : Box m) : Fin m → ℝ := fun i => (z i).val
  have sectionLaw (z : Box m) : clamp (coords z) = z := funext fun i => projIcc_val _ (z i)
  have continuousCoords : Continuous coords := continuous_pi fun i => (continuous_apply i).subtype_val
  refine ⟨⟨fun z => h (coords z) - y,(smooth.continuous.comp continuousCoords).sub continuous_const⟩,
    fun z => ?_,fun z r eq => ?_⟩
  · have bound := near (coords z)
    unfold f at bound
    rw [sectionLaw] at bound
    change dist (h (coords z) - y) (a.val z).val < 1
    apply lt_of_le_of_lt (dist_triangle _ (h (coords z)) _)
    rw [dist_eq_norm,show h (coords z) - y - h (coords z) = -y by abel,norm_neg]
    linarith
  · change h (coords z) - y + r • b.val = 0 at eq
    apply miss
    refine ⟨(coords z,r),?_⟩
    change h (coords z) + r • b.val = y
    exact sub_eq_zero.mp ((show h (coords z) + r • b.val - y =
      h (coords z) - y + r • b.val by abel).trans eq)

private def blend (x y : Rn (n+1)) (t : ℝ) := (1-t) • x + t • y

private lemma safeRay (x y : Rn (n+1)) (unit : ‖x‖ = 1)
    (miss : ∀ r : ℝ, y + r • x ≠ 0) (t : ℝ) : blend x y t ≠ 0 := by
  by_cases ht : t = 0
  · simpa [blend,ht] using (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero))
  intro eq
  apply miss (t⁻¹ * (1-t))
  have h := congrArg (fun v : Rn (n+1) => t⁻¹ • v) eq
  change t⁻¹ • ((1-t) • x + t • y) = t⁻¹ • (0 : Rn (n+1)) at h
  rw [smul_add,inv_smul_smul₀ ht,← mul_smul,smul_zero] at h
  exact (add_comm y _).trans h

private def round (v : Rn (n+1)) (hv : v ≠ 0) : UnitSphere n :=
  ⟨NormedSpace.normalize v,norm_normalize hv⟩

private lemma continuousRound {D : Type} [TopologicalSpace D] {v : D → Rn (n+1)}
    (c : Continuous v) (h : ∀ z, v z ≠ 0) : Continuous (fun z => round (v z) (h z)) :=
  ((c.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (h z))).smul c).subtype_mk _

private lemma roundAt {v : Rn (n+1)} {hv : v ≠ 0} {x : UnitSphere n} (h : v = x.val) :
    round v hv = x :=
  Subtype.ext ((congrArg NormedSpace.normalize h).trans (normalize_eq_self_of_norm_eq_one x.property))

-- Turn off the approximation at the basepoint. Where the cutoff is
-- below one, both endpoints lie in the open unit ball around the old
-- value. This ball is convex and misses the origin.
lemma contract (dim : m < n) (a : ↥(GenLoop (Fin m) (↥(UnitSphere n)) b)) :
    GenLoop.Homotopic a GenLoop.const := by
  obtain ⟨g,near,miss⟩ := avoidLine dim a
  let f (z : Box m) := (a.val z).val
  have cf : Continuous f := a.val.continuous.subtype_val
  let u (z : Box m) := min 1 (dist b.val (f z))
  have cu : Continuous u := continuous_const.min (continuous_const.dist cf)
  have fixed (z) (hz : z ∈ Cube.boundary (Fin m)) : u z = 0 := by
    have onBoundary : f z = b.val := congrArg Subtype.val (a.property z hz)
    unfold u
    rw [onBoundary,dist_self,min_eq_right zero_le_one]
  let ray (z : Box m) (t : ℝ) := blend b.val (g z) t
  have safe (z t) : ray z t ≠ 0 := safeRay _ _ b.property (miss z) t
  let v (z : Box m) := ray z (u z)
  have cv : Continuous v := ((continuous_const.sub cu).smul continuous_const).add
    (cu.smul g.continuous)
  have onEdge (z) (hz : z ∈ Cube.boundary (Fin m)) : v z = b.val := by
    simp [v,fixed z hz,ray,blend]
  have close (z) : v z ∈ Metric.ball (f z) 1 := by
    by_cases h : dist b.val (f z) < 1
    · exact convex_ball (f z) 1 (Metric.mem_ball.mpr h) (Metric.mem_ball.mpr (near z))
        (sub_nonneg.mpr (min_le_left _ _)) (le_min zero_le_one dist_nonneg) (sub_add_cancel _ _)
    · have full : u z = 1 := min_eq_left (not_lt.mp h)
      apply Metric.mem_ball.mpr
      simpa [v,ray,blend,full,f] using (near z)
  have nonzero (z) : v z ≠ 0 := safe z (u z)
  let normalized : C(Box m,↥(UnitSphere n)) :=
    ⟨fun z => round (v z) (nonzero z),continuousRound cv nonzero⟩
  have based (z) (hz : z ∈ Cube.boundary (Fin m)) : normalized z = b :=
    roundAt (x := b) (hv := nonzero z) (onEdge z hz)
  let nice : ↥(GenLoop (Fin m) (↥(UnitSphere n)) b) := ⟨normalized,based⟩
  let move (p : I × Box m) := blend (f p.2) (v p.2) p.1.val
  have cm : Continuous move :=
    ((continuous_const.sub continuous_fst.subtype_val).smul (cf.comp continuous_snd)).add
      (continuous_fst.subtype_val.smul (cv.comp continuous_snd))
  have nz (p : I × Box m) : move p ≠ 0 := by
    have inside : move p ∈ Metric.ball (f p.2) 1 :=
      convex_ball _ _ (Metric.mem_ball_self zero_lt_one) (close p.2)
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _)
    intro eq
    have unit : ‖f p.2‖ = 1 := (a.val p.2).property
    rw [eq,Metric.mem_ball,dist_zero_left,unit] at inside
    exact (lt_irrefl _ inside)
  have first : GenLoop.Homotopic a nice := by
    refine ⟨{ toFun := fun p => round (move p) (nz p)
              continuous_toFun := continuousRound cm nz
              map_zero_left := fun z => roundAt (x := a.val z) (hv := nz (0,z))
                (by simp [move,blend,f])
              map_one_left := fun z => Subtype.ext (congrArg NormedSpace.normalize
                (show move (1,z) = v z by simp [move,blend]))
              prop' := ?_ }⟩
    intro t z hz
    refine roundAt (x := a.val z) (hv := nz (t,z)) ?_
    change (1-t.val) • (a.val z).val + t.val • v z = (a.val z).val
    rw [onEdge z hz,a.property z hz,← add_smul,sub_add_cancel,one_smul]
  let time (p : I × Box m) := (1-p.1.val) * u p.2
  have ct : Continuous time := (continuous_const.sub continuous_fst.subtype_val).mul
    (cu.comp continuous_snd)
  have cr : Continuous (fun p : I × Box m => ray p.2 (time p)) :=
    ((continuous_const.sub ct).smul continuous_const).add (ct.smul (g.continuous.comp continuous_snd))
  apply first.trans
  refine ⟨{ toFun := fun p => round (ray p.2 (time p)) (safe _ _)
            continuous_toFun := continuousRound cr (fun p => safe _ _)
            map_zero_left := fun z => Subtype.ext (congrArg NormedSpace.normalize
              (show ray z (time (0,z)) = v z by simp [time,v]))
            map_one_left := fun z => roundAt (x := b) (hv := safe z (time (1,z)))
              (by simp [time,ray,blend])
            prop' := ?_ }⟩
  intro t z hz
  exact (roundAt (x := b) (v := ray z (time (t,z))) (hv := safe _ _)
    (by simp [time,fixed z hz,ray,blend])).trans (nice.property z hz).symm

end SphereConnectivity

theorem p211_l31 (m n : ℕ) (dim : m < n) (b : UnitSphere n) :
    Subsingleton (HigherGroup m b) := by
  constructor
  intro left right
  obtain ⟨a,rfl⟩ := Quotient.exists_rep left
  obtain ⟨c,rfl⟩ := Quotient.exists_rep right
  exact Quotient.sound ((SphereConnectivity.contract dim a).trans
    (SphereConnectivity.contract dim c).symm)
abbrev LowerGroupsOfSphereVanish := p211_l31

end Laures.ABasicCourseInTopology.Chapter09

import Kinsey.TopologyOfSurfaces.Chapter11.Displacements
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Along the rim of a disc which is a regular level of a smooth function, the
gradient points to one side throughout, so it winds as the field pointing
towards the centre does. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter07 Chapter08 Chapter10 Octahedra Counting Metric Set
open scoped Topology Gradient
noncomputable section

variable {m : ℕ} {D : Set (Space m)} {h : Space m → ℝ} {c : ℝ}

lemma segment_side {a b : Space m} (off : Disjoint (segment ℝ a b) (frontier D))
    (ha : a ∈ interior D) : b ∈ interior D := by
  refine ((convex_segment a b).isPreconnected.subset_left_of_subset_union isOpen_interior
    (isOpen_interior (s := Dᶜ)) ?_ ?_ ⟨a,left_mem_segment ℝ a b,ha⟩) (right_mem_segment ℝ a b)
  · exact disjoint_compl_right.mono interior_subset interior_subset
  · rw [← compl_frontier_eq_union_interior]
    exact subset_compl_iff_disjoint_right.mpr off

/-- Near a regular point of a level, the points above the level are on one
side of any boundary contained in the level. -/
lemma region (hh : ContDiff ℝ 1 h) (level : ∀ y ∈ frontier D, h y = c) {x : Space m}
    (hx : h x = c) (reg : ∇ h x ≠ 0) :
    ∃ ρ > 0, (∀ p ∈ ball x ρ, ∀ q ∈ ball x ρ, c < h p → c < h q →
      p ∈ interior D → q ∈ interior D) ∧
      ∀ p ∈ ball x ρ, c ≤ h p → ∀ᶠ s in 𝓝[>] (0:ℝ), c < h (p + s • ∇ h x) := by
  have hd := hh.continuous_fderiv one_ne_zero
  let w := ∇ h x
  have pos : ∀ᶠ p in 𝓝 x, 0 < fderiv ℝ h p w :=
    (hd.clm_apply continuous_const).continuousAt.eventually_const_lt (slope_up reg)
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp pos
  obtain ⟨ε,hε,mono⟩ := climbs (X := closedBall x r) hh continuous_subtype_val
    (continuous_const (y := w)) fun p => sub p.2
  have e0 : (0:ℝ) ∈ Icc 0 ε := ⟨le_rfl,hε.le⟩
  have high : ∀ᶠ p in 𝓝 x, c < h (p + ε • w) := by
    have k := mono ⟨x,mem_closedBall_self hr.le⟩ e0 ⟨hε.le,le_rfl⟩ hε
    simp only [zero_smul,add_zero,hx] at k
    exact (hh.continuous.comp (by fun_prop : Continuous fun p => p + ε • w)).continuousAt
      |>.eventually_const_lt k
  obtain ⟨δ,hδ,sub'⟩ := nhds_basis_ball.mem_iff.mp high
  have inr {p} (hp : p ∈ ball x (min r δ)) : p ∈ closedBall x r :=
    ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hp)
  have up {p} (hp : p ∈ ball x (min r δ)) {s : ℝ} (s0 : 0 < s) (hs : s ≤ ε) :
      h p < h (p + s • w) := by
    have k := mono ⟨p,inr hp⟩ e0 ⟨s0.le,hs⟩ s0
    simpa only [zero_smul,add_zero] using k
  refine ⟨min r δ,lt_min hr hδ,fun p hp q hq cp cq ip => ?_,fun p hp cp => ?_⟩
  · have lift {z} (hz : z ∈ ball x (min r δ)) (cz : c < h z) :
        Disjoint (segment ℝ z (z + ε • w)) (frontier D) := by
      rw [disjoint_left,segment_eq_image']
      rintro _ ⟨t,ht,rfl⟩ k
      have k : h (z + t • (z + ε • w - z)) = c := level _ k
      rw [add_sub_cancel_left,smul_smul] at k
      rcases ht.1.eq_or_lt with e | t0
      · rw [← e,zero_mul,zero_smul,add_zero] at k; exact cz.ne' k
      · exact (cz.trans (up hz (mul_pos t0 hε) (by nlinarith [ht.2]))).ne' k
    have across : Disjoint (segment ℝ (p + ε • w) (q + ε • w)) (frontier D) := by
      rw [disjoint_left,segment_eq_image']
      rintro _ ⟨t,ht,rfl⟩ k
      have z : p + t • (q-p) ∈ ball x (min r δ) :=
        (convex_ball x _).add_smul_sub_mem hp hq ht
      have k : h (p + ε • w + t • (q + ε • w - (p + ε • w))) = c := level _ k
      rw [show p + ε • w + t • (q + ε • w - (p + ε • w)) = p + t • (q-p) + ε • w by module] at k
      exact (show c < _ from sub' (ball_subset_ball (min_le_right _ _) z)).ne' k
    refine segment_side ?_ (segment_side across (segment_side (lift hp cp) ip))
    rw [segment_symm]; exact lift hq cq
  · filter_upwards [Ioc_mem_nhdsGT hε] with s hs
    exact cp.trans_lt (up hp hs.1 hs.2)

/-- The points above the level near `x` are inside. -/
def Above (D : Set (Space m)) (h : Space m → ℝ) (c : ℝ) (x : Space m) : Prop :=
  x ∈ interior {p | c < h p → p ∈ interior D}

lemma inner_near (d : Ball m ≃ₜ D) {x : Space m} (hx : x ∈ D) : x ∈ closure (interior D) := by
  obtain ⟨y,hy⟩ := d.surjective ⟨x,hx⟩
  obtain rfl : (d y).val = x := congrArg Subtype.val hy
  let g (t : ℝ) : Space m := chart d (clip (t • y.val))
  have hg : Continuous g := (chart_cont d).comp (clip_cont.comp (by fun_prop))
  have one : g 1 = (d y).val := by
    simp only [g,one_smul,clip_fixed]; rfl
  rw [← one]
  refine mem_closure_of_tendsto (hg.continuousAt.mono_left nhdsWithin_le_nhds :
    Filter.Tendsto g (𝓝[<] 1) _) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  refine mem_interior_iff_mem_nhds.mpr ((disc_inner d _).mpr ?_)
  have k : ‖t • y.val‖ < 1 := by
    rw [norm_smul,Real.norm_of_nonneg ht.1.le]
    nlinarith [Chapter10.bound y,ht.1,ht.2,norm_nonneg y.val]
  rwa [clip_small k.le]

lemma frontier_neg (k : ∀ y ∈ frontier D, h y = c) : ∀ y ∈ frontier D, (-h) y = -c :=
  fun y hy => congrArg Neg.neg (k y hy)

lemma drift (p w : Space m) :
    Filter.Tendsto (fun s : ℝ => p + s • w) (𝓝[>] 0) (𝓝 p) := by
  have k : Filter.Tendsto (fun s : ℝ => p + s • w) (𝓝 0) (𝓝 (p + (0:ℝ) • w)) :=
    (by fun_prop : Continuous fun s : ℝ => p + s • w).tendsto 0
  rw [zero_smul,add_zero] at k
  exact k.mono_left nhdsWithin_le_nhds

lemma rim_connected (m : ℕ) : PreconnectedSpace (Rim m) := by
  refine isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere ?_ 0 1)
  rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 1 < m+1+1)

lemma above_or (d : Ball m ≃ₜ D) (hh : ContDiff ℝ 1 h) (level : ∀ y ∈ frontier D, h y = c)
    (reg : ∀ y ∈ frontier D, ∇ h y ≠ 0) {x : Space m} (hx : x ∈ frontier D) :
    Above D h c x ∨ Above D (-h) (-c) x := by
  have hc := (disc_compact d).isClosed
  obtain ⟨ρ,hρ,same,push⟩ := region hh level (level x hx) (reg x hx)
  obtain ⟨ρ',hρ',same',-⟩ := region hh.neg (frontier_neg level) (frontier_neg level x hx)
    ((slope_neg h x).trans_ne (neg_ne_zero.mpr (reg x hx)))
  have B := ball_mem_nhds x (lt_min hρ hρ')
  obtain ⟨p,hp,ip⟩ := mem_closure_iff_nhds.mp (inner_near d (hc.frontier_subset hx)) _ B
  have up {q} (hq : q ∈ ball x (min ρ ρ')) (iq : q ∈ interior D) (cq : c < h q) :
      Above D h c x :=
    mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset (ball_mem_nhds x hρ) fun z hz cz =>
      same q (ball_subset_ball (min_le_left _ _) hq) z hz cq cz iq
  rcases le_or_gt c (h p) with cp | cp
  · left
    have t := drift p (∇ h x)
    obtain ⟨s,a,b⟩ := ((push p (ball_subset_ball (min_le_left _ _) hp) cp).and
      (t.eventually ((isOpen_ball.inter isOpen_interior).mem_nhds ⟨hp,ip⟩))).exists
    exact up b.1 b.2 a
  · right
    exact mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset (ball_mem_nhds x hρ')
      fun z hz cz => same' p (ball_subset_ball (min_le_right _ _) hp) z hz (neg_lt_neg cp) cz ip

lemma above_one (hc : IsClosed D) (hh : ContDiff ℝ 1 h) (level : ∀ y ∈ frontier D, h y = c)
    (reg : ∀ y ∈ frontier D, ∇ h y ≠ 0) {x : Space m} (hx : x ∈ frontier D)
    (a : Above D h c x) (b : Above D (-h) (-c) x) : False := by
  obtain ⟨ρ,hρ,-,push⟩ := region hh level (level x hx) (reg x hx)
  refine (hc.frontier_eq ▸ hx).2 (mem_interior_iff_mem_nhds.mpr ?_)
  have O := (isOpen_interior.inter isOpen_interior).mem_nhds ⟨a,b⟩
  filter_upwards [ball_mem_nhds x hρ,O] with p hp hO
  rcases lt_trichotomy c (h p) with k | k | k
  · exact interior_subset (interior_subset hO.1 k)
  · have t := drift p (∇ h x)
    refine hc.mem_of_tendsto t ?_
    filter_upwards [push p hp k.le,t.eventually (isOpen_interior.mem_nhds hO.1)] with s u v
    exact interior_subset (interior_subset v u)
  · exact interior_subset (interior_subset hO.2 (neg_lt_neg k))

/-- The gradient points inwards, or else outwards, all along the rim. -/
lemma above_all (d : Ball m ≃ₜ D) (hh : ContDiff ℝ 1 h) (level : ∀ y ∈ frontier D, h y = c)
    (reg : ∀ y ∈ frontier D, ∇ h y ≠ 0) :
    (∀ x ∈ frontier D, Above D h c x) ∨ ∀ x ∈ frontier D, Above D (-h) (-c) x := by
  have hr : Continuous fun x : Rim m => (d (includeSkin x)).val := (chart_cont d).comp skin_cont
  haveI : PreconnectedSpace (Rim m) := rim_connected m
  have on (x : Rim m) : (d (includeSkin x)).val ∈ frontier D := by
    rw [disc_boundary d]; exact ⟨x,rfl⟩
  let A := {x : Rim m | Above D h c (d (includeSkin x)).val}
  have hA : IsClopen A := by
    refine ⟨⟨?_⟩,isOpen_interior.preimage hr⟩
    convert (isOpen_interior (s := {p | -c < (-h) p → p ∈ interior D})).preimage hr using 1
    ext x
    exact ⟨(above_or d hh level reg (on x)).resolve_left,
      fun b a => above_one (disc_compact d).isClosed hh level reg (on x) a b⟩
  rcases isClopen_iff.mp hA with e | e
  · right
    intro y hy
    rw [disc_boundary d] at hy
    obtain ⟨x,rfl⟩ := hy
    exact (above_or d hh level reg (on x)).resolve_left fun a => by
      have : x ∈ A := a
      rwa [e] at this
  · left
    intro y hy
    rw [disc_boundary d] at hy
    obtain ⟨x,rfl⟩ := hy
    exact (e ▸ mem_univ x : x ∈ A)

/-- Winding of the field which points from the rim to the centre. -/
def inward (m : ℕ) : ℤ := spin fun x : Rim m => -x.val

/-- If the gradient points inwards along the rim, it winds as the field
pointing to the centre. -/
lemma wind_above (d : Ball m ≃ₜ D) (u : Rim m ≃ₜ Rim m) (hh : ContDiff ℝ 1 h)
    (level : ∀ y ∈ frontier D, h y = c) (reg : ∀ y ∈ frontier D, ∇ h y ≠ 0)
    (up : ∀ x ∈ frontier D, Above D h c x) :
    rimWinding (∇ h) d u = inward m * orientation d u := by
  have hp := chart_cont d
  have inj := chart_inj d
  let b (x : Rim m) : Ball m := includeSkin (u x)
  have hb : Continuous b := skin_cont.comp u.continuous
  have on (x) : chart d (b x) ∈ frontier D := by rw [disc_boundary d]; exact ⟨u x,rfl⟩
  have hg : Continuous fun x => ∇ h (chart d (b x)) := (slope_cont hh).comp (hp.comp hb)
  have hq : Continuous fun x => chart d (b x) := hp.comp hb
  obtain ⟨ε,hε,near⟩ := soon (F := fun z : ℝ × Rim m => chart d (b z.2) + z.1 • ∇ h (chart d (b z.2)))
    (O := interior {p | c < h p → p ∈ interior D})
    ((hq.comp continuous_snd).add (continuous_fst.smul (hg.comp continuous_snd)))
    isOpen_interior fun x => by
      change chart d (b x) + (0:ℝ) • _ ∈ _
      rw [zero_smul,add_zero]; exact up _ (on x)
  obtain ⟨δ,hδ,mono⟩ := climbs hh hq hg fun x => slope_up (reg _ (on x))
  let s := min ε δ
  have s0 : 0 < s := lt_min hε hδ
  let f (x : Rim m) : Space m := chart d (b x) + s • ∇ h (chart d (b x))
  have hf : Continuous f := hq.add (hg.const_smul s)
  have inD (x) : f x ∈ interior D := by
    refine interior_subset (near s s0.le (min_le_left _ _) x) ?_
    have k := mono x ⟨le_rfl,hδ.le⟩ ⟨s0.le,min_le_right _ _⟩ s0
    simp only [zero_smul,add_zero] at k
    exact (level _ (on x)).symm.trans_lt k
  let e (x : Rim m) : Ball m := d.symm ⟨f x,interior_subset (inD x)⟩
  have he : Continuous e := d.symm.continuous.comp (hf.subtype_mk _)
  have ev (x) : chart d (e x) = f x := congrArg Subtype.val (d.apply_symm_apply _)
  have small (x) : ‖(e x).val‖ < 1 := (disc_inner d _).mp <| by
    change D ∈ 𝓝 (chart d (e x))
    rw [ev]; exact mem_interior_iff_mem_nhds.mp (inD x)
  have unit (x) : ‖(b x).val‖ = 1 := Chapter10.unit (u x)
  have pair := spin_pair hp inj hb he fun x k => by
    have := small x
    rw [k,unit] at this
    exact lt_irrefl _ this
  have left : spin (fun x => chart d (e x) - chart d (b x)) = rimWinding (∇ h) d u := by
    simp only [ev,f,add_sub_cancel_left]
    exact spin_scale (c := fun _ => s) hg (fun x => reg _ (on x)) continuous_const fun _ => s0
  have right : spin (fun x => (e x).val - (b x).val) = inward m * twist u := by
    refine Eq.trans ?_ (spin_comp (u := fun x : Rim m => -x.val) continuous_subtype_val.neg
      (fun x => neg_ne_zero.mpr (sphere_ne x)) (u : C(Rim m,Rim m)))
    refine spin_line (by fun_prop) ((continuous_subtype_val.comp u.continuous).neg)
      fun x t t0 t1 k => ?_
    have k : (1-t) • (e x).val = (b x).val := by
      change (1-t) • ((e x).val - (b x).val) + t • -(b x).val = 0 at k
      refine sub_eq_zero.mp (Eq.trans ?_ k); module
    have k := congrArg norm k
    rw [unit,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t1)] at k
    nlinarith [small x,norm_nonneg (e x).val]
  rw [← left,pair,right,orientation_eq]
  ring

/-- Quarter turn of the plane. -/
def quarter (w : Space 0) : Space 0 := !₂[w 1,-w 0]

lemma quarter_cont : Continuous quarter := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact PiLp.continuous_apply 2 _ 1
  · exact (PiLp.continuous_apply 2 _ 0).neg

lemma quarter_zero {w : Space 0} : quarter w = 0 ↔ w = 0 := by
  constructor
  · intro k
    have a : w 1 = 0 := congrArg (· 0) k
    have b : -w 0 = 0 := congrArg (· 1) k
    ext i
    fin_cases i
    · exact neg_eq_zero.mp b
    · exact a
  · rintro rfl
    ext i
    fin_cases i <;> simp [quarter]

lemma spin_quarter {u : Rim 0 → Space 0} (hu : Continuous u) (h0 : ∀ x, u x ≠ 0) :
    spin (fun x => quarter (u x)) = spin u := by
  refine (spin_line hu (quarter_cont.comp hu) fun x t t0 t1 k => h0 x ?_).symm
  have a : (1-t) * u x 0 + t * u x 1 = 0 := congrArg (· 0) k
  have b : (1-t) * u x 1 + t * -u x 0 = 0 := congrArg (· 1) k
  have q : 0 < (1-t)^2 + t^2 := by nlinarith [sq_nonneg (1-2*t)]
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp (show ((1-t)^2+t^2) * u x 0 = 0 by linear_combination (1-t)*a - t*b)
      ).resolve_left q.ne'
  · exact (mul_eq_zero.mp (show ((1-t)^2+t^2) * u x 1 = 0 by linear_combination t*a + (1-t)*b)
      ).resolve_left q.ne'

lemma spin_neg {u : Rim 0 → Space 0} (hu : Continuous u) (h0 : ∀ x, u x ≠ 0) :
    spin (fun x => -u x) = spin u := by
  rw [← spin_quarter hu h0]
  refine Eq.trans ?_ (spin_quarter (quarter_cont.comp hu) fun x => quarter_zero.not.mpr (h0 x))
  refine congrArg spin (funext fun x => ?_)
  ext i
  fin_cases i <;> simp [quarter]

lemma inward_one : inward 0 = 1 :=
  (spin_neg continuous_subtype_val sphere_ne).trans spin_id

/-- In the plane, the gradient winds once along a regular level which bounds
a disc. -/
theorem wind_level {D : Set (Space 0)} {h : Space 0 → ℝ} {c : ℝ} (d : Ball 0 ≃ₜ D)
    (u : Rim 0 ≃ₜ Rim 0) (hh : ContDiff ℝ 1 h) (level : ∀ y ∈ frontier D, h y = c)
    (reg : ∀ y ∈ frontier D, ∇ h y ≠ 0) : rimWinding (∇ h) d u = orientation d u := by
  rcases above_all d hh level reg with up | up
  · rw [wind_above d u hh level reg up,inward_one,one_mul]
  · have k := wind_above d u hh.neg (frontier_neg level)
      (fun y hy => (slope_neg h y).trans_ne (neg_ne_zero.mpr (reg y hy))) up
    rw [inward_one,one_mul] at k
    rw [← k]
    have on (x) : (rimChart d u x).val ∈ frontier D := by rw [disc_boundary d]; exact ⟨u x,rfl⟩
    have hg : Continuous fun x => ∇ h (rimChart d u x).val :=
      (slope_cont hh).comp ((chart_cont d).comp (skin_cont.comp u.continuous))
    exact (spin_neg hg fun x => reg _ (on x)).symm.trans
      (congrArg spin (funext fun x => (slope_neg h _).symm))

end
end Kinsey.TopologyOfSurfaces.Chapter11

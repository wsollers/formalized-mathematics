import Kinsey.TopologyOfSurfaces.Chapter11.Extrema

/-! A mountain pass is a critical point around which the contour map is that of
Figure 11.16, up to a homeomorphism. The gradient has index minus one there. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter07 Chapter08 Chapter10 Octahedra Counting Metric Set
open scoped Topology Gradient
noncomputable section

/-- The height of the saddle of Figure 11.16. -/
def saddle (z : Space 0) : ℝ := z 0^2 - z 1^2

/-- Near `x` the contour map of `h` is that of the saddle. -/
def Pass (h : Space 0 → ℝ) (x : Space 0) : Prop :=
  ∃ φ : OpenPartialHomeomorph (Space 0) (Space 0), 0 ∈ φ.source ∧ φ 0 = x ∧
    ∀ᶠ z in 𝓝 0, h (φ z) = h x + saddle z

def across (z : Space 0) : Space 0 := !₂[z 0,-z 1]

lemma across_cont : Continuous across := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact PiLp.continuous_apply 2 _ 0
  · exact (PiLp.continuous_apply 2 _ 1).neg

lemma across_spin : spin (fun x : Rim 0 => across x.val) = -1 := by
  have two : twist (mirror (m := 0)) = -1 :=
    theorem_11_4 (octahedron (0+1)) (topCount 0).symm 0
  have a : spin (fun x : Rim 0 => (mirror x).val) = -1 := by
    refine (spin_comp (u := fun x : Rim 0 => x.val) continuous_subtype_val sphere_ne
      ⟨mirror,mirror.continuous⟩).trans ?_
    rw [spin_id,one_mul]; exact two
  rw [← a]
  refine Eq.trans ?_ (spin_neg (continuous_subtype_val.comp mirror.continuous)
    fun x => sphere_ne _)
  refine congrArg spin (funext fun x => ?_)
  ext i
  fin_cases i <;> simp [across,mirror,reflect,changeSigns]

lemma across_norm (z : Space 0) : ‖across z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_succ,across]

/-- Moving up the saddle by a distance less than the distance from the centre
is never moving against the slope. -/
lemma saddle_climb {b e : Space 0} {r t : ℝ} (r0 : 0 < r) (hb : ‖b‖ = r) (hd : ‖e-b‖ < r)
    (up : saddle b < saddle e) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1-t) • (e-b) + t • across b ≠ 0 := by
  intro k
  have q : t • across b = -((1-t) • (e-b)) := eq_neg_of_add_eq_zero_right k
  have n := congrArg norm q
  rw [norm_neg,norm_smul,norm_smul,across_norm,hb,Real.norm_of_nonneg t0,
    Real.norm_of_nonneg (sub_nonneg.mpr t1)] at n
  have lt : t < 1 := by
    refine t1.lt_of_ne fun c => ?_
    rw [c] at n
    linarith
  have half : t < 1-t := by
    have : t*r < (1-t)*r := n.trans_lt (mul_lt_mul_of_pos_left hd (sub_pos.mpr lt))
    exact lt_of_mul_lt_mul_right this r0.le
  have a : (1-t) * (e 0 - b 0) + t * b 0 = 0 := congrArg (· 0) k
  have c : (1-t) * (e 1 - b 1) + t * -b 1 = 0 := congrArg (· 1) k
  have a' : (1-t)*e 0 = (1-2*t)*b 0 := by linear_combination a
  have c' : (1-t)*e 1 = b 1 := by linear_combination c
  have s : 0 < (1-t)^2 := pow_pos (sub_pos.mpr lt) 2
  have up' : (1-t)^2 * (b 0^2 - b 1^2) < (1-t)^2 * (e 0^2 - e 1^2) :=
    mul_lt_mul_of_pos_left up s
  have A : (1-t)^2*e 0^2 = (1-2*t)^2*b 0^2 := by
    rw [← mul_pow,a',mul_pow]
  have C : (1-t)^2*e 1^2 = b 1^2 := by rw [← mul_pow,c']
  have i : (1-2*t)^2*b 0^2 ≤ (1-t)^2*b 0^2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith
  have j : (1-t)^2*b 1^2 ≤ b 1^2 :=
    mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  nlinarith

lemma saddle_scale (r : ℝ) (z : Space 0) : saddle (r • z) = r^2 * saddle z := by
  simp only [saddle,PiLp.smul_apply,smul_eq_mul]; ring

variable {h : Space 0 → ℝ} {x : Space 0}

theorem pass_index (hh : ContDiff ℝ 1 h) (k : Pass h x) {R : ℝ} (hR : 0 < R)
    (alone : Alone (∇ h) x R) : index (∇ h) x = -1 := by
  obtain ⟨φ,s0,rfl,form⟩ := k
  obtain ⟨ρ,hρ,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem (φ.open_source.mem_nhds s0) form)
  have sc := slope_cont hh
  have inS (y : Ball 0) : ρ • y.val ∈ φ.source ∩ {z | h (φ z) = h (φ 0) + saddle z} := sub <| by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le (Chapter10.bound y)
  let p (y : Ball 0) : Space 0 := φ (ρ • y.val)
  have hp : Continuous p :=
    φ.continuousOn.comp_continuous (continuous_subtype_val.const_smul ρ) fun y => (inS y).1
  have inj : Function.Injective p := fun y z e => Subtype.ext
    (smul_right_injective _ hρ.ne' (φ.injOn (inS y).1 (inS z).1 e))
  have n0 : ‖(0 : Space 0)‖ < 1 := by rw [norm_zero]; exact one_pos
  have c0 := clip_small n0.le
  have p0 : p (clip 0) = φ 0 := by
    change φ (ρ • (clip 0).val) = _
    rw [c0,smul_zero]
  have hV : Continuous fun y => ∇ h (p (clip y)) := sc.comp (hp.comp clip_cont)
  have thr := index_through hp inj sc n0 hR (by rw [p0]; exact alone)
  rw [p0] at thr
  -- A small round circle on which there is no critical point.
  obtain ⟨q,hq,sub'⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hp.comp clip_cont).continuousAt.preimage_mem_nhds
      (show closedBall (φ 0) R ∈ 𝓝 (p (clip 0)) by rw [p0]; exact closedBall_mem_nhds _ hR))
  let r := min q (1/2)
  have r0 : 0 < r := lt_min hq (by norm_num)
  have r1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have al : Alone (fun y => ∇ h (p (clip y))) 0 r := fun y hy e => by
    have a := alone _ (sub' (closedBall_subset_closedBall (min_le_left _ _) hy)) e
    have a := congrArg Subtype.val (inj (a.trans p0.symm))
    rw [c0] at a
    exact clip_mid n0 a
  rw [index_eq hV r0 al] at thr
  have zr (a : Rim 0) : (0 : Space 0) + r • a.val = r • a.val := zero_add _
  let b (a : Rim 0) : Ball 0 := clip (0 + r • a.val)
  have hb : Continuous b := clip_cont.comp (by fun_prop)
  have bv (a) : (b a).val = r • a.val := by
    change (clip (0 + r • a.val)).val = _
    rw [zr]; exact clip_small ((Counting.size a r0.le).le.trans r1.le)
  have bn (a) : ‖(b a).val‖ = r := by rw [bv]; exact Counting.size a r0.le
  have reg (a) : ∇ h (p (b a)) ≠ 0 := fun e => by
    have z : (0 : Space 0) + r • a.val ∈ closedBall 0 r := by
      rw [zr,mem_closedBall_zero_iff,Counting.size a r0.le]
    have a' := congrArg norm (al _ z e)
    rw [zr,Counting.size a r0.le,norm_zero] at a'
    exact r0.ne' a'
  have hpb : Continuous fun a => p (b a) := hp.comp hb
  have hg : Continuous fun a => ∇ h (p (b a)) := sc.comp hpb
  obtain ⟨G,hG⟩ := unfolds hp inj
  have path : Continuous fun z : ℝ × Rim 0 => p (b z.2) + z.1 • ∇ h (p (b z.2)) :=
    (hpb.comp continuous_snd).add (continuous_fst.smul (hg.comp continuous_snd))
  obtain ⟨ε,hε,mono⟩ := climbs hh hpb hg fun a => slope_up (reg a)
  obtain ⟨δ,hδ,near⟩ := soon path (isOpen_interior (s := range p)) fun a => by
    change p (b a) + (0:ℝ) • _ ∈ _
    rw [zero_smul,add_zero]
    exact mem_interior_iff_mem_nhds.mpr (covers_near hp inj (by rw [bn]; exact r1))
  obtain ⟨δ',hδ',near'⟩ := soon
    (F := fun z : ℝ × Rim 0 => G (p (b z.2) + z.1 • ∇ h (p (b z.2))) - (b z.2).val)
    ((G.continuous.comp path).sub (continuous_subtype_val.comp (hb.comp continuous_snd)))
    (isOpen_ball (x := 0) (ε := r)) fun a => by
      change G (p (b a) + (0:ℝ) • _) - _ ∈ _
      rw [zero_smul,add_zero,hG,sub_self]
      exact mem_ball_self r0
  let s := min ε (min δ δ')
  have s0 : 0 < s := lt_min hε (lt_min hδ hδ')
  let e (a : Rim 0) : Ball 0 := clip (G (p (b a) + s • ∇ h (p (b a))))
  have he : Continuous e := clip_cont.comp (G.continuous.comp (hpb.add (hg.const_smul s)))
  have ep (a) : p (e a) = p (b a) + s • ∇ h (p (b a)) ∧
      (e a).val = G (p (b a) + s • ∇ h (p (b a))) := by
    obtain ⟨y,hy⟩ := interior_subset
      (near s s0.le ((min_le_right _ _).trans (min_le_left _ _)) a)
    have hy : p y = p (b a) + s • ∇ h (p (b a)) := hy
    have ey : e a = y := by
      simp only [e]; rw [← hy,hG]; exact clip_fixed y
    exact ⟨by rw [ey,hy],by rw [ey,← hy,hG]⟩
  have short (a) : ‖(e a).val - (b a).val‖ < r := by
    rw [(ep a).2]
    exact mem_ball_zero_iff.mp
      (near' s s0.le ((min_le_right _ _).trans (min_le_right _ _)) a)
  have up (a) : saddle (b a).val < saddle (e a).val := by
    have k := mono a ⟨le_rfl,hε.le⟩ ⟨s0.le,min_le_left _ _⟩ s0
    simp only [zero_smul,add_zero] at k
    rw [← (ep a).1] at k
    have k : h (φ (ρ • (b a).val)) < h (φ (ρ • (e a).val)) := k
    rw [(inS (b a)).2,(inS (e a)).2,saddle_scale,saddle_scale] at k
    exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_left k) (sq_nonneg ρ)
  have pair := spin_pair hp inj hb he fun a k => by
    have := up a
    rw [k] at this
    exact lt_irrefl _ this
  have left : spin (fun a => p (e a) - p (b a)) = round (fun y => ∇ h (p (clip y))) 0 r := by
    simp only [(ep _).1,add_sub_cancel_left]
    exact spin_scale (c := fun _ => s) hg reg continuous_const fun _ => s0
  have right : spin (fun a => (e a).val - (b a).val) = -1 := by
    rw [← across_spin]
    refine Eq.trans (spin_line (v := fun a => across (b a).val) (by fun_prop)
      (across_cont.comp (continuous_subtype_val.comp hb)) fun a t t0 t1 =>
        saddle_climb r0 (bn a) (short a) (up a) t0 t1) ?_
    refine Eq.trans (congrArg spin (funext fun a => ?_)) (spin_scale
      (u := fun a : Rim 0 => across a.val) (c := fun _ => r)
      (across_cont.comp continuous_subtype_val) (fun a e => ?_) continuous_const fun _ => r0)
    · rw [bv]
      ext i
      fin_cases i <;> simp [across]
    · have := congrArg norm e
      rw [across_norm,Chapter10.unit,norm_zero] at this
      exact one_ne_zero this
  rw [← left,pair,right] at thr
  rcases turn_sign hp inj with c | c <;> rw [c] at thr <;> linarith

end
end Kinsey.TopologyOfSurfaces.Chapter11

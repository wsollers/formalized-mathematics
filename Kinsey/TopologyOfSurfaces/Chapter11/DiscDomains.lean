import Kinsey.TopologyOfSurfaces.Chapter11.ZeroCount
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.TietzeExtension

/-! A ball embedded in space of its own dimension is a neighborhood of each
image of an interior point, and its boundary sphere has an orientation sign. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Counting
open Chapter02 Chapter06 Chapter07 Chapter08 Chapter10 Octahedra Metric Set
open scoped Topology ContDiff
noncomputable section

variable {m : ℕ}

abbrev Ball (m : ℕ) := Solid (m+1+1)

lemma round_disc (U : Space m → Space m) :
    round U 0 1 = spin fun x => U x.val := by
  unfold round
  simp only [zero_add,one_smul]

lemma round_only {V : Space m → Space m} (hV : Continuous V) {p : Space m} (hp : ‖p‖ < 1)
    (h : ∀ z, V z = 0 → z = p) : round V 0 1 = index V p := by
  have n0 := norm_nonneg p
  have pos : 0 < ‖p‖ + 1 := by linarith
  rw [index_eq hV pos fun z _ => h z]
  exact round_far hV (R := 1) (fun z hz => by rwa [h z hz]) (by rw [norm_zero,zero_add]) le_rfl
    zero_le_one pos.le

variable {h : Ball m → Space m}

lemma clip_rim (x : Rim m) : clip x.val = includeSkin x := clip_fixed (includeSkin x)

lemma clip_small {y : Space m} (hy : ‖y‖ ≤ 1) : (clip y).val = y :=
  congrArg Subtype.val (clip_fixed ⟨y,mem_closedBall_zero_iff.mpr hy⟩)

lemma clip_mid {y z : Space m} (hz : ‖z‖ < 1) (e : (clip y).val = z) : y = z := by
  by_cases hy : ‖y‖ ≤ 1
  · exact (clip_small hy).symm.trans e
  · have big := (not_le.mp hy).le
    exfalso
    have : ‖(clip y).val‖ = 1 := by
      change ‖(max 1 ‖y‖)⁻¹ • y‖ = 1
      rw [max_eq_right big,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (by linarith)]
    rw [e] at this
    linarith

/-- Sign of the boundary sphere of an embedded ball, seen from the centre. -/
def turn (h : Ball m → Space m) : ℤ := spin fun x => h (includeSkin x) - h (clip 0)

lemma turn_at (hc : Continuous h) (inj : Function.Injective h) {z : Space m} (hz : ‖z‖ < 1) :
    spin (fun x => h (includeSkin x) - h (clip z)) = turn h := by
  let F (a : unitInterval × Rim m) : Space m :=
    h (includeSkin a.2) - h (clip ((1-a.1.val) • z))
  have hF : Continuous F := by
    refine (hc.comp ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).sub
      (hc.comp (clip_cont.comp ?_))
    fun_prop
  have h0 : ∀ a, F a ≠ 0 := by
    rintro ⟨t,x⟩ e
    have k := congrArg (fun y : Ball m => ‖y.val‖) (inj (sub_eq_zero.mp e))
    have small : ‖(1-t.val) • z‖ < 1 := by
      rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
      nlinarith [norm_nonneg z,t.2.1]
    dsimp only at k
    rw [clip_small small.le] at k
    exact small.ne (k.symm.trans (Chapter10.unit x))
  have k := spin_homotopic hF h0
  unfold turn
  simpa only [F,Icc.coe_zero,Icc.coe_one,sub_zero,sub_self,one_smul,zero_smul] using k

/-- The index at an inner point of a disc, read in the disc. -/
theorem index_through (hc : Continuous h) (inj : Function.Injective h) {w : Space m → Space m}
    (hw : Continuous w) {z : Space m} (hz : ‖z‖ < 1) {ρ : ℝ} (hρ : 0 < ρ)
    (alone : Alone w (h (clip z)) ρ) :
    index (fun y => w (h (clip y))) z = index w (h (clip z)) * turn h := by
  have hH : Continuous fun y => h (clip y) := hc.comp clip_cont
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (hH.continuousAt.preimage_mem_nhds (closedBall_mem_nhds (h (clip z)) hρ))
  have cz := clip_small hz.le
  have only (y : Space m) (e : h (clip y) = h (clip z)) : y = z :=
    clip_mid hz ((congrArg Subtype.val (inj e)).trans cz)
  have al : Alone (fun y => w (h (clip y))) z r := fun y hy e => only y (alone _ (sub hy) e)
  let k (x : Rim m) : Space m := h (clip (z + r • x.val)) - h (clip z)
  have kc : Continuous k := by
    refine (hH.comp ?_).sub continuous_const
    fun_prop
  have k0 (x : Rim m) : k x ≠ 0 := fun e => by
    have a := only _ (sub_eq_zero.mp e)
    have b := size x hr.le
    rw [add_eq_left.mp a,norm_zero] at b
    exact hr.ne b
  have kn (x : Rim m) : ‖k x‖ ≤ ρ := by
    have := sub (show z + r • x.val ∈ closedBall z r by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,size x hr.le])
    exact (dist_eq_norm _ _).symm.trans_le this
  let F (a : unitInterval × Rim m) : Space m :=
    w (h (clip z) + ((1-a.1.val) + a.1.val * (ρ * ‖k a.2‖⁻¹)) • k a.2)
  have hF : Continuous F := by
    have i : Continuous fun a : unitInterval × Rim m => ‖k a.2‖⁻¹ :=
      (kc.comp continuous_snd).norm.inv₀ fun a => norm_ne_zero_iff.mpr (k0 _)
    have j : Continuous fun a : unitInterval × Rim m => k a.2 := kc.comp continuous_snd
    have c := (by fun_prop : Continuous fun a : unitInterval × Rim m => 1-a.1.val).add
      ((by fun_prop : Continuous fun a : unitInterval × Rim m => a.1.val).mul
        ((continuous_const (y := ρ)).mul i))
    exact hw.comp (continuous_const.add (c.smul j))
  have h0 : ∀ a, F a ≠ 0 := by
    rintro ⟨t,x⟩ e
    have p := norm_pos_iff.mpr (k0 x)
    have q : 0 < (1-t.val) + t.val * (ρ * ‖k x‖⁻¹) := by
      rcases eq_or_lt_of_le t.2.1 with s | s
      · rw [← s]; norm_num
      · have := mul_pos s (mul_pos hρ (inv_pos.mpr p))
        linarith [t.2.2]
    have l : ((1-t.val) + t.val * (ρ * ‖k x‖⁻¹)) * ‖k x‖ ≤ ρ := by
      have : ((1-t.val) + t.val * (ρ * ‖k x‖⁻¹)) * ‖k x‖ = (1-t.val)*‖k x‖ + t.val*ρ := by
        field_simp
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left (kn x) (sub_nonneg.mpr t.2.2)]
    have a := alone _ (by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg q.le]
      exact l) e
    exact (smul_ne_zero q.ne' (k0 x)) (add_eq_left.mp a)
  have step := spin_homotopic hF h0
  have one : spin (fun x => F (0,x)) = round (fun y => w (h (clip y))) z r := by
    refine congrArg spin (funext fun x => ?_)
    change w (h (clip z) + ((1-0) + 0*_) • k x) = _
    rw [zero_mul,add_zero,sub_zero,one_smul,add_sub_cancel]
  have two : spin (fun x => F (1,x)) = round w (h (clip z)) ρ * spin k := by
    have u0 (x : Rim m) : w (h (clip z) + ρ • x.val) ≠ 0 := fun e => by
      have a := alone _ (by
        rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,size x hρ.le]) e
      have b := size x hρ.le
      rw [add_eq_left.mp a,norm_zero] at b
      exact hρ.ne b
    refine Eq.trans ?_ (spin_onto (u := fun x => w (h (clip z) + ρ • x.val))
      (hw.comp (by fun_prop)) u0 kc k0)
    refine congrArg spin (funext fun x => ?_)
    change w (h (clip z) + ((1-1) + 1*(ρ * ‖k x‖⁻¹)) • k x) = w (h (clip z) + ρ • (‖k x‖⁻¹ • k x))
    rw [sub_self,zero_add,one_mul,smul_smul]
  have three : spin k = turn h := by
    have gc : Continuous fun y => h (clip y) - h (clip z) := hH.sub continuous_const
    have on (y : Space m) (e : h (clip y) - h (clip z) = 0) : y = z := only y (sub_eq_zero.mp e)
    refine (index_eq gc hr fun y _ => on y).symm.trans ?_
    rw [← round_only gc hz on,round_disc,← turn_at hc inj hz]
    exact congrArg spin (funext fun x => by rw [clip_rim])
  rw [index_eq hw hρ alone,← three,← two]
  exact (index_eq (hw.comp hH) hr al).trans (one.symm.trans step)

/-- Continuous inverse of an embedded ball, extended to all of space. -/
lemma unfolds (hc : Continuous h) (inj : Function.Injective h) :
    ∃ G : C(Space m,Space m), ∀ y : Ball m, G (h y) = y.val := by
  have emb := hc.isClosedEmbedding inj
  let e := emb.isEmbedding.toHomeomorph
  let g : C(range h,Space m) := ⟨fun y => (e.symm y).val,by fun_prop⟩
  obtain ⟨G,hG⟩ := g.exists_restrict_eq emb.isClosed_range
  refine ⟨G,fun y => ?_⟩
  have a := congrArg (fun f : C(range h,Space m) => f ⟨h y,y,rfl⟩) hG
  refine a.trans (congrArg Subtype.val ?_)
  exact (Homeomorph.symm_apply_eq e).mpr rfl

/-- A map of the ball which is close to the identity takes every inner value. -/
lemma stable {f : Ball m → Space m} (hf : Continuous f) {z : Space m}
    (near : ∀ y, ‖f y - y.val‖ < 1 - ‖z‖) : ∃ y, f y = z := by
  by_contra! no
  have n0 := norm_nonneg z
  have free := round_free (U := fun y => f (clip y) - z) (p := 0) (r := 1)
    ((hf.comp clip_cont).sub continuous_const) zero_le_one fun y _ => sub_ne_zero.mpr (no _)
  rw [round_disc] at free
  let F (a : unitInterval × Rim m) : Space m :=
    a.2.val - (1-a.1.val) • (z - (f (includeSkin a.2) - a.2.val))
  have fc : Continuous fun a : unitInterval × Rim m => f (includeSkin a.2) :=
    hf.comp ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hF : Continuous F := by
    have a : Continuous fun a : unitInterval × Rim m => a.2.val := by fun_prop
    have b : Continuous fun a : unitInterval × Rim m => 1-a.1.val := by fun_prop
    exact a.sub (b.smul (continuous_const.sub (fc.sub a)))
  have h0 : ∀ a, F a ≠ 0 := by
    rintro ⟨t,x⟩ e
    have k := congrArg norm (sub_eq_zero.mp e)
    dsimp only at k
    rw [Chapter10.unit,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)] at k
    have l : ‖z - (f (includeSkin x) - x.val)‖ < 1 :=
      (norm_sub_le _ _).trans_lt (by have := near (includeSkin x); change ‖_ - x.val‖ < _ at this; linarith)
    nlinarith [norm_nonneg (z - (f (includeSkin x) - x.val)),t.2.1]
  have k := spin_homotopic hF h0
  have one : spin (fun x => F (0,x)) = spin fun x : Rim m => f (clip x.val) - z :=
    congrArg spin (funext fun x => by
      change x.val - (1-0 : ℝ) • (z - (f (includeSkin x) - x.val)) = _
      rw [clip_rim,sub_zero,one_smul]; abel)
  have two : spin (fun x => F (1,x)) = 1 := by
    rw [← spin_id (m := m)]
    exact congrArg spin (funext fun x => by
      change x.val - (1-1 : ℝ) • (z - (f (includeSkin x) - x.val)) = _
      rw [sub_self,zero_smul,sub_zero])
  rw [one,two,free] at k
  exact zero_ne_one k

/-- A continuous map moved slightly off a round sphere's image of zero. -/
lemma avoid {f : Space m → Space m} (hf : Continuous f) (c : Space m) {ε μ : ℝ} (hμ : 0 < μ) :
    ∃ Q : Space m → Space m, Continuous Q ∧ (∀ y, ‖Q y - f y‖ < μ) ∧
      ∀ y, dist y c = ε → Q y ≠ 0 := by
  obtain ⟨P,smooth,close,-⟩ := hf.exists_contDiff_approx (1 : ℕ∞)
    (continuous_const (y := μ/2)) fun _ => half_pos hμ
  borelize (Space m)
  let vol : MeasureTheory.Measure (Space m) := MeasureTheory.volume
  have null : vol (P '' sphere c ε) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero vol
      (smooth.differentiable (by norm_num)).differentiableOn
      (MeasureTheory.Measure.addHaar_sphere vol c ε)
  have some : ∃ s ∈ ball (0 : Space m) (μ/2), s ∉ P '' sphere c ε := by
    by_contra! all
    exact (measure_ball_pos vol (0 : Space m) (half_pos hμ)).ne'
      (MeasureTheory.measure_mono_null all null)
  obtain ⟨s,small,off⟩ := some
  refine ⟨fun y => P y - s,smooth.continuous.sub continuous_const,fun y => ?_,fun y hy e =>
    off ⟨y,hy,sub_eq_zero.mp e⟩⟩
  have a := close y
  rw [dist_eq_norm] at a
  have b := mem_ball_zero_iff.mp small
  calc ‖P y - s - f y‖ = ‖(P y - f y) - s‖ := by rw [sub_right_comm]
    _ ≤ ‖P y - f y‖ + ‖s‖ := norm_sub_le _ _
    _ < μ := by linarith

lemma away {f : Space m → Space m} (hf : Continuous f) {K : Set (Space m)} (hK : IsCompact K)
    (h0 : ∀ y ∈ K, f y ≠ 0) : ∃ κ, 0 < κ ∧ ∀ y ∈ K, κ ≤ ‖f y‖ := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1,one_pos,fun _ => False.elim⟩
  · obtain ⟨a,ha,low⟩ := hK.exists_isMinOn ne hf.norm.continuousOn
    exact ⟨_,norm_pos_iff.mpr (h0 a ha),fun y hy => low hy⟩

/-- Invariance of domain for an embedded ball. -/
theorem covers_near (hc : Continuous h) (inj : Function.Injective h) {z : Ball m}
    (hz : ‖z.val‖ < 1) : range h ∈ 𝓝 (h z) := by
  by_contra nb
  obtain ⟨G,hG⟩ := unfolds hc inj
  let δ := 1 - ‖z.val‖
  have δ0 : 0 < δ := sub_pos.mpr hz
  let f (y : Space m) := G y - z.val
  have fc : Continuous f := G.continuous.sub continuous_const
  have fz : f (h z) = 0 := by simp only [f,hG,sub_self]
  obtain ⟨η,η0,hη⟩ := Metric.continuousAt_iff.mp fc.continuousAt (δ/8) (by positivity)
  have hη' (y : Space m) (hy : dist y (h z) < η) : ‖f y‖ < δ/8 := by
    have := hη hy
    rwa [fz,dist_zero_right] at this
  let ε := η/3
  have ε0 : 0 < ε := by positivity
  have some : ∃ c ∈ ball (h z) ε, c ∉ range h := by
    by_contra! all
    exact nb (Filter.mem_of_superset (ball_mem_nhds _ ε0) all)
  obtain ⟨c,cz,off⟩ := some
  have comp : IsCompact (range h ∩ {y | ε ≤ dist y c}) :=
    (isCompact_range hc).inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨κ,κ0,low⟩ := away fc comp (by
    rintro _ ⟨⟨y,rfl⟩,hy⟩ e
    have : y = z := Subtype.ext (by simpa only [f,hG,sub_eq_zero] using e)
    subst this
    have hy' : ε ≤ dist (h y) c := hy
    rw [dist_comm] at hy'
    exact (mem_ball.mp cz).not_ge hy')
  obtain ⟨Q,Qc,close,round0⟩ := avoid fc c (ε := ε) (lt_min κ0 (show 0 < δ/4 by positivity))
  let Φ (y : Space m) : Space m := c + max (ε * ‖y-c‖⁻¹) 1 • (y-c)
  have pos (y : Ball m) : 0 < ‖h y - c‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun e => off ⟨y,e⟩)
  have far {y : Ball m} (hy : ε ≤ ‖h y - c‖) : Φ (h y) = h y := by
    have : ε * ‖h y-c‖⁻¹ ≤ 1 := by rwa [← div_eq_mul_inv,div_le_one₀ (pos y)]
    simp only [Φ,max_eq_right this,one_smul,add_sub_cancel]
  have near {y : Ball m} (hy : ‖h y - c‖ ≤ ε) : dist (Φ (h y)) c = ε := by
    have : 1 ≤ ε * ‖h y-c‖⁻¹ := by rwa [← div_eq_mul_inv,one_le_div₀ (pos y)]
    rw [dist_eq_norm]
    simp only [Φ,max_eq_left this,add_sub_cancel_left,norm_smul]
    rw [Real.norm_of_nonneg (by linarith),inv_mul_cancel_right₀ (pos y).ne']
  have Fc : Continuous fun y : Ball m => Q (Φ (h y)) + z.val := by
    have a : Continuous fun y : Ball m => max (ε * ‖h y-c‖⁻¹) 1 := (continuous_const.mul ((hc.sub continuous_const).norm.inv₀ fun y => (pos y).ne')).max
      continuous_const
    have b : Continuous fun y : Ball m => Φ (h y) :=
      continuous_const.add (a.smul (hc.sub continuous_const))
    exact (Qc.comp b).add continuous_const
  have cz' := mem_ball.mp cz
  obtain ⟨y,hy⟩ := stable (z := z.val) Fc (fun y => by
    have a : ∀ w, ‖Q w - f w‖ < δ/4 := fun w => (close w).trans_le (min_le_right _ _)
    have b : Q (Φ (h y)) + z.val - y.val = Q (Φ (h y)) - f (h y) := by
      simp only [f,hG]; abel
    rw [b]
    change _ < δ
    rcases le_total ε ‖h y - c‖ with l | l
    · rw [far l]
      linarith [a (h y)]
    · have p : ‖f (Φ (h y))‖ < δ/8 := hη' _ (by
        have := dist_triangle (Φ (h y)) c (h z)
        rw [near l] at this
        have : ε = η/3 := rfl
        linarith)
      have q : ‖f (h y)‖ < δ/8 := hη' _ (by
        have := dist_triangle (h y) c (h z)
        rw [dist_eq_norm (h y) c] at this
        have : ε = η/3 := rfl
        linarith)
      have e : Q (Φ (h y)) - f (h y) = (Q (Φ (h y)) - f (Φ (h y))) + (f (Φ (h y)) - f (h y)) := by
        abel
      rw [e]
      have r1 := norm_add_le (Q (Φ (h y)) - f (Φ (h y))) (f (Φ (h y)) - f (h y))
      have r2 := norm_sub_le (f (Φ (h y))) (f (h y))
      linarith [a (Φ (h y))])
  have zero : Q (Φ (h y)) = 0 := add_eq_right.mp hy
  rcases le_total ε ‖h y - c‖ with l | l
  · rw [far l] at zero
    have a := close (h y)
    rw [zero,zero_sub,norm_neg] at a
    exact (a.trans_le (min_le_left _ _)).not_ge (low _ ⟨⟨y,rfl⟩,by
      change ε ≤ dist _ _
      rwa [dist_eq_norm]⟩)
  · exact round0 _ (near l) zero

/-- The boundary sphere of an embedded ball winds exactly once. -/
theorem turn_sign (hc : Continuous h) (inj : Function.Injective h) : turn h = 1 ∨ turn h = -1 := by
  obtain ⟨G,hG⟩ := unfolds hc inj
  have z0 : ‖(0 : Space m)‖ < 1 := by rw [norm_zero]; exact one_pos
  have c0 := clip_small z0.le
  obtain ⟨ρ,hρ,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (covers_near hc inj (z := clip 0) (by rw [c0]; exact z0))
  have k := index_through hc inj G.continuous z0 hρ (by
    intro y hy e
    obtain ⟨a,rfl⟩ := sub hy
    rw [hG] at e
    exact congrArg h (Subtype.ext (e.trans c0.symm)))
  have only (y : Space m) (e : (clip y).val = 0) : y = 0 := clip_mid z0 e
  have one : index (fun y => G (h (clip y))) (0 : Space m) = 1 := by
    simp only [hG]
    refine (round_only (continuous_subtype_val.comp clip_cont) z0 only).symm.trans ?_
    rw [round_disc,← spin_id (m := m)]
    exact congrArg spin (funext fun x => by rw [Function.comp,clip_rim]; rfl)
  rw [one] at k
  exact Int.eq_one_or_neg_one_of_mul_eq_one' k.symm |>.elim (fun h => .inl h.2) fun h => .inr h.2

end
end Kinsey.TopologyOfSurfaces.Chapter11.Counting

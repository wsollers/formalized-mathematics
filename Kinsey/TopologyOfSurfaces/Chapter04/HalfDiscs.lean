import Kinsey.TopologyOfSurfaces.Chapter04.StarCharts
import Kinsey.TopologyOfSurfaces.Chapter04.Boundary
import Kinsey.TopologyOfSurfaces.Chapter04.Collars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
At a vertex where the triangles form an open fan, the star is a half-disc with
the vertex in the middle of the straight side. The distance from the vertex is
read from its coordinate, and the angle runs through the triangles in turn.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Function Topology
noncomputable section

/-- The closed upper half of the unit disc. -/
abbrev HalfDisc := ↥{z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}

instance : CompactSpace HalfDisc := by
  refine isCompact_iff_compactSpace.mp ?_
  have : {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im} = Metric.closedBall 0 1 ∩ {z | 0 ≤ z.im} := by
    ext z; simp
  rw [this]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

section Charts
variable {X : Type} [TopologicalSpace X] {g : HalfDisc → X}

private lemma open_piece (hg : IsEmbedding g) (ho : IsOpen (g '' {z | ‖z.val‖ < 1})) {W : Set HalfDisc}
    (hW : IsOpen W) (sub : W ⊆ {z | ‖z.val‖ < 1}) : IsOpen (g '' W) := by
  obtain ⟨O,hO,rfl⟩ := hg.isInducing.isOpen_iff.mp hW
  have : g '' (g ⁻¹' O) = O ∩ g '' {z | ‖z.val‖ < 1} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩; exact ⟨hz,z,sub hz,rfl⟩
    · rintro ⟨hy,z,-,rfl⟩; exact ⟨z,hy,rfl⟩
  rw [this]
  exact hO.inter ho

/-- Points on the straight side of an embedded half-disc are boundary points. -/
lemma flat_boundary (hg : IsEmbedding g) (ho : IsOpen (g '' {z | ‖z.val‖ < 1})) (z : HalfDisc)
    (hz : ‖z.val‖ < 1) (flat : z.val.im = 0) : BoundaryPoint 1 (g z) := by
  let ρ := 1-‖z.val‖
  have hρ : 0 < ρ := sub_pos.mpr hz
  let W : Set HalfDisc := {w | ‖w.val-z.val‖ < ρ}
  have hW : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  have near {w : ℂ} (h : ‖w‖ < ρ) : ‖z.val+w‖ < 1 :=
    (norm_add_le _ _).trans_lt (by simp only [ρ] at h; linarith)
  have sub : W ⊆ {w | ‖w.val‖ < 1} := fun w hw => by
    have := near hw
    simpa using this
  have zW : z ∈ W := by simpa [W] using hρ
  let Φ := Complex.orthonormalBasisOneI.repr
  have p1 (w : ℂ) : (Φ w) (Fin.last 1) = w.im := by
    change (Φ w) 1 = _
    simp [Φ,Complex.orthonormalBasisOneI_repr_apply]
  have inv (p : Chapter02.Point 2) : (Φ.symm p).im = p (Fin.last 1) := by
    rw [← p1,Φ.apply_symm_apply]
  let e : W ≃ₜ half 1 ρ := {
    toFun := fun w => ⟨Φ (w.val.val-z.val),by rw [Φ.norm_map]; exact w.property,by
      rw [p1,Complex.sub_im,flat,sub_zero]; exact w.val.property.2⟩
    invFun := fun p => ⟨⟨z.val+Φ.symm p.val,
      (near (by rw [Φ.symm.norm_map]; exact p.property.1)).le,by
        rw [Complex.add_im,flat,zero_add,inv]; exact p.property.2⟩,by
      change ‖z.val+Φ.symm p.val-z.val‖ < ρ
      rw [add_sub_cancel_left,Φ.symm.norm_map]; exact p.property.1⟩
    left_inv := fun w => by
      apply Subtype.ext; apply Subtype.ext
      change z.val+Φ.symm (Φ (w.val.val-z.val)) = _
      rw [Φ.symm_apply_apply,add_sub_cancel]
    right_inv := fun p => by
      apply Subtype.ext
      change Φ (z.val+Φ.symm p.val-z.val) = _
      rw [add_sub_cancel_left,Φ.apply_symm_apply]
    continuous_toFun := (Φ.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)).subtype_mk _
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact continuous_const.add (Φ.symm.continuous.comp continuous_subtype_val) }
  let k := hg.homeomorphImage W
  refine ⟨ρ,hρ,g '' W,open_piece hg ho hW sub,mem_image_of_mem g zW,k.symm.trans e,?_⟩
  have : k.symm ⟨g z,mem_image_of_mem g zW⟩ = ⟨z,zW⟩ := by
    rw [Homeomorph.symm_apply_eq]; rfl
  change (e (k.symm _)).val = 0
  rw [this]
  change Φ (z.val-z.val) = 0
  rw [sub_self,map_zero]

/-- Points above the straight side have a full chart. -/
lemma high_round (hg : IsEmbedding g) (ho : IsOpen (g '' {z | ‖z.val‖ < 1})) (z : HalfDisc)
    (hz : ‖z.val‖ < 1) (high : 0 < z.val.im) : RoundAt 2 (g z) := by
  let O : Set ℂ := {w | ‖w‖ < 1 ∧ 0 < w.im}
  have hO : IsOpen O := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  let j : O → HalfDisc := fun w => ⟨w.val,w.property.1.le,w.property.2.le⟩
  have ej : IsEmbedding j := IsEmbedding.subtypeVal.codRestrict {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}
    fun w => ⟨w.property.1.le,w.property.2.le⟩
  have hj : IsOpenEmbedding (g ∘ j) := by
    refine ⟨hg.comp ej,?_⟩
    have : range (g ∘ j) = g '' {w | ‖w.val‖ < 1 ∧ 0 < w.val.im} := by
      ext y
      constructor
      · rintro ⟨w,rfl⟩; exact ⟨j w,w.property,rfl⟩
      · rintro ⟨w,hw,rfl⟩; exact ⟨⟨w.val,hw⟩,rfl⟩
    rw [this]
    refine open_piece hg ho ?_ fun w hw => hw.1
    exact hO.preimage continuous_subtype_val
  exact round_push hj (x := ⟨z.val,hz,high⟩) (round_plane hO _)

end Charts

/-- Weights that satisfy the conditions of a triangle from a finite family are those of a point, and
the point depends continuously on them. -/
lemma lift_weights {I V X S : Type*} [DecidableEq V] [TopologicalSpace X] [TopologicalSpace S]
    (T : Triangulation I V X) {A : Set I} (fin : A.Finite) (G : S → V → ℝ) (hG : Continuous G)
    (ok : ∀ s, ∃ i ∈ A, (∀ v, 0 ≤ G s v) ∧ (∀ v, v ∉ T.labels i → G s v = 0) ∧
      ∑ v ∈ T.labels i, G s v = 1) :
    ∃ g : S → X, Continuous g ∧ ∀ s, coordinate T (g s) = G s := by
  let Y : Set X := ⋃ i ∈ A, tile T i
  have cY : CompactSpace Y := isCompact_iff_compactSpace.mp (fin.isCompact_biUnion fun i _ => tile_compact T i)
  have c : Continuous fun (y : Y) v => coordinate T y.val v :=
    continuous_pi fun v => (coordinate_cont T v).comp continuous_subtype_val
  have emb := (c.isClosedEmbedding fun x y e => Subtype.ext (coordinate_inj T e)).isEmbedding
  choose i iA pos off tot using ok
  choose g mem hg using fun s => coordinate_onto T (i s) (G s) (pos s) (off s) (tot s)
  let f : S → Y := fun s => ⟨g s,mem_iUnion₂.mpr ⟨i s,iA s,mem s⟩⟩
  refine ⟨g,continuous_subtype_val.comp (show Continuous f from emb.continuous_iff.mpr ?_),hg⟩
  convert hG using 1
  exact funext hg

section Angle

/-- The place along `[0,K]` seen from the origin in the direction of `z`. -/
def sweep (K : ℕ) (z : ℂ) : ℝ := K/Real.pi*Real.arccos (z.re/‖z‖)

lemma sweep_mem (K : ℕ) (z : ℂ) : 0 ≤ sweep K z ∧ sweep K z ≤ K := by
  have p := Real.pi_pos
  refine ⟨mul_nonneg (by positivity) (Real.arccos_nonneg _),?_⟩
  calc _ ≤ K/Real.pi*Real.pi := mul_le_mul_of_nonneg_left (Real.arccos_le_pi _) (by positivity)
    _ = K := div_mul_cancel₀ _ p.ne'

lemma sweep_cont (K : ℕ) {β : ℝ → ℝ} (hβ : Continuous β) (b0 : ∀ s, 0 ≤ β s) (b1 : ∀ s, β s ≤ 1) :
    Continuous fun z : ℂ => ‖z‖*β (sweep K z) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases h : z = 0
  · subst h
    unfold ContinuousAt
    beta_reduce
    rw [norm_zero,zero_mul]
    refine squeeze_zero (fun z => mul_nonneg (norm_nonneg _) (b0 _))
      (fun z => mul_le_of_le_one_right (norm_nonneg _) (b1 _)) ?_
    simpa using (continuous_norm (E := ℂ)).tendsto 0
  · refine continuousAt_id.norm.mul (hβ.continuousAt.comp ?_)
    refine continuousAt_const.mul (Real.continuous_arccos.continuousAt.comp ?_)
    exact Complex.continuous_re.continuousAt.div continuousAt_id.norm (norm_ne_zero_iff.mpr h)

lemma sweep_inj {K : ℕ} (hK : 0 < K) {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) (n : ‖z‖ = ‖w‖)
    (h : sweep K z = sweep K w) : z = w := by
  by_cases z0 : z = 0
  · rw [z0,norm_zero] at n
    rw [z0,norm_eq_zero.mp n.symm]
  have nz := norm_ne_zero_iff.mpr z0
  have k0 : (K/Real.pi : ℝ) ≠ 0 := div_ne_zero (by exact_mod_cast hK.ne') Real.pi_ne_zero
  have bound (u : ℂ) : -1 ≤ u.re/‖u‖ ∧ u.re/‖u‖ ≤ 1 := abs_le.mp (by
    rw [abs_div,abs_norm]; exact div_le_one_of_le₀ (Complex.abs_re_le_norm u) (norm_nonneg _))
  have e := Real.arccos_injOn (bound z) (bound w) (mul_left_cancel₀ k0 h)
  rw [← n] at e
  have re : z.re = w.re := (div_left_inj' nz).mp e
  have sq := congrArg (·^2) n
  simp only [Complex.sq_norm,Complex.normSq_apply,re] at sq
  exact Complex.ext re (by nlinarith)

/-- The point at distance `r` in the direction of place `s`. -/
def aim (K : ℕ) (r s : ℝ) : ℂ := r*Complex.exp ((s*Real.pi/K : ℝ)*Complex.I)

lemma aim_norm {K : ℕ} {r s : ℝ} (hr : 0 ≤ r) : ‖aim K r s‖ = r := by
  rw [aim,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hr]

lemma aim_re {K : ℕ} {r s : ℝ} : (aim K r s).re = r*Real.cos (s*Real.pi/K) := by
  rw [aim,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

lemma aim_im {K : ℕ} {r s : ℝ} : (aim K r s).im = r*Real.sin (s*Real.pi/K) := by
  rw [aim,Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im]

lemma aim_angle {K : ℕ} (hK : 0 < K) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ K) :
    0 ≤ s*Real.pi/K ∧ s*Real.pi/K ≤ Real.pi := by
  have k0 : (0:ℝ) < K := by exact_mod_cast hK
  have p := Real.pi_pos
  exact ⟨by positivity,(div_le_iff₀ k0).mpr (by nlinarith)⟩

lemma aim_high {K : ℕ} (hK : 0 < K) {r s : ℝ} (hr : 0 ≤ r) (s0 : 0 ≤ s) (s1 : s ≤ K) :
    0 ≤ (aim K r s).im := by
  obtain ⟨a,b⟩ := aim_angle hK s0 s1
  rw [aim_im]
  exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi a b)

lemma aim_sweep {K : ℕ} (hK : 0 < K) {r s : ℝ} (hr : 0 < r) (s0 : 0 ≤ s) (s1 : s ≤ K) :
    sweep K (aim K r s) = s := by
  obtain ⟨a,b⟩ := aim_angle hK s0 s1
  have k0 : (K:ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [sweep,aim_norm hr.le,aim_re,mul_div_cancel_left₀ _ hr.ne',Real.arccos_cos a b]
  field_simp

/-- The straight side is seen at the two ends of the interval. -/
lemma sweep_flat {K : ℕ} {z : ℂ} (h : z.im = 0) : z = 0 ∨ sweep K z = 0 ∨ sweep K z = K := by
  have e : (z.re : ℂ) = z := Complex.ext rfl h.symm
  have n : ‖z‖ = |z.re| := by rw [← e,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re]
  rcases lt_trichotomy z.re 0 with l | l | l
  · right; right
    rw [sweep,n,abs_of_neg l,div_neg,div_self l.ne,Real.arccos_neg_one,div_mul_cancel₀ _ Real.pi_ne_zero]
  · left; rw [← e,l]; rfl
  · right; left
    rw [sweep,n,abs_of_pos l,div_self l.ne',Real.arccos_one,mul_zero]

lemma aim_flat {K : ℕ} (hK : 0 < K) (r : ℝ) : (aim K r 0).im = 0 ∧ (aim K r K).im = 0 := by
  have k0 : (K:ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [aim_im,aim_im,zero_mul,zero_div,Real.sin_zero,mul_div_cancel_left₀ _ k0,Real.sin_pi,mul_zero]
  exact ⟨rfl,rfl⟩

end Angle

end
end Kinsey.TopologyOfSurfaces.Chapter04

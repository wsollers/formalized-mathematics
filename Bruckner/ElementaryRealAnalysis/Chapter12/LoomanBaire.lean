import Bruckner.ElementaryRealAnalysis.Chapter12.LoomanIntegral
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.RealDeriv

/-! The exceptional set depends on the desired area bound, not just on
analyticity. Its relative Baire property gives *one* affine function to
subtract at the anchors of all four edges of every trimmed rectangle. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12.Looman

open Complex Set Filter Metric TopologicalSpace
open scoped Topology

def Axial (F : ℂ → ℂ) (N : Set ℂ) : Prop :=
  ∀ z ∈ N, ∃ g, HasLineDerivAt ℝ F g z 1 ∧ HasLineDerivAt ℝ F (I * g) z I

def Small (G : ℂ → ℂ) (ε r : ℝ) (z v : ℂ) : Prop :=
  ∀ t : ball (0:ℝ) r, dist (G (z + (t:ℝ) • v)) (G z) ≤ ε * |(t:ℝ)|

variable {F G : ℂ → ℂ} {N : Set ℂ} {ε r : ℝ}

private theorem smallClosed {E : Set (ℝ × ℝ)} (hg : Continuous G) (ε r : ℝ) (v : ℂ) :
    IsClosed {p : E | Small G ε r (xy p.val.1 p.val.2) v} := by
  have hp : Continuous (fun p : E => xy p.val.1 p.val.2) :=
    continuous_xy.comp continuous_subtype_val
  unfold Small
  rw [setOf_forall]
  apply isClosed_iInter
  intro t
  exact isClosed_le ((hg.comp (hp.add (continuous_const (y := (t:ℝ) • v)))).dist (hg.comp hp))
    (continuous_const (y := ε * |(t:ℝ)|))

private theorem approxAlong {z v g m : ℂ} (he : 0 < ε) (hv : ‖v‖ = 1)
    (hd : HasLineDerivAt ℝ F (g * v) z v) (hm : dist g m < ε/2) :
    ∀ᶠ t : ℝ in 𝓝 0,
      dist (remainder F m (z + t • v)) (remainder F m z) ≤ ε * |t| := by
  have hl : HasDerivAt (fun w : ℂ => m * w) m z := by
    simpa using (hasDerivAt_id' z).const_mul m
  have ht : HasLineDerivAt ℝ (fun w : ℂ => m * w) (m * v) z v :=
    hl.complexToReal_fderiv.hasLineDerivAt v
  have hd' : HasDerivAt (fun t : ℝ => remainder F m (z + t • v)) (g * v - m * v) 0 := by
    unfold HasLineDerivAt at hd ht
    exact hd.sub ht
  have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp hd').def (half_pos he)
  simp only [zero_add, zero_smul, add_zero, Real.norm_eq_abs] at ho
  rw [dist_eq_norm] at hm
  filter_upwards [ho] with t ht'
  have hn : ‖t • (g * v - m * v)‖ ≤ |t| * (ε/2) := by
    rw [← sub_mul, norm_smul, Real.norm_eq_abs, norm_mul, hv, mul_one]
    exact mul_le_mul_of_nonneg_left hm.le (abs_nonneg _)
  rw [dist_eq_norm]
  have htri := norm_sub_le (remainder F m (z + t • v) - remainder F m z - t • (g * v - m * v))
    (-(t • (g * v - m * v)))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
  linarith only [htri, hn, ht']

private theorem approxAt (he : 0 < ε) (hd : Axial F N) {z : ℂ} (hz : z ∈ N) :
    ∃ i : ℕ × ℕ,
      Small (remainder F (denseSeq ℂ i.1)) ε (1 / (i.2 + 1 : ℝ)) z 1 ∧
      Small (remainder F (denseSeq ℂ i.1)) ε (1 / (i.2 + 1 : ℝ)) z I := by
  obtain ⟨g, hx, hy⟩ := hd z hz
  obtain ⟨k, hm⟩ := (denseRange_denseSeq ℂ).exists_dist_lt g (half_pos he)
  have h₁ := approxAlong (F := F) (g := g) (z := z) (v := 1) he norm_one
    (by simpa only [mul_one] using hx) hm
  have h₂ := approxAlong (F := F) (g := g) (z := z) (v := I) he norm_I
    (by rw [mul_comm]; exact hy) hm
  obtain ⟨ρ, hρ, hs⟩ := Metric.mem_nhds_iff.mp (h₁.and h₂)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
  exact ⟨(k,n), fun t => (hs (ball_subset_ball hn.le t.property)).1,
    fun t => (hs (ball_subset_ball hn.le t.property)).2⟩

private theorem patch (hf : Continuous F) (he : 0 < ε) (hd : Axial F N)
    {E : Set (ℝ × ℝ)} (hE : IsGδ E) (hne : E.Nonempty)
    (hsub : ∀ p ∈ E, xy p.1 p.2 ∈ N) :
    ∃ (p : ℝ × ℝ) (m : ℂ) (r : ℝ) (W : Set (ℝ × ℝ)), p ∈ E ∧ 0 < r ∧ W ∈ 𝓝 p ∧
      ∀ q ∈ E, q ∈ W → Small (remainder F m) ε r (xy q.1 q.2) 1 ∧
        Small (remainder F m) ε r (xy q.1 q.2) I := by
  letI : BaireSpace E := hE.baireSpace_of_t2Space_locallyCompactSpace
  letI : Nonempty E := hne.to_subtype
  let A (i : ℕ × ℕ) : Set E :=
    {p | Small (remainder F (denseSeq ℂ i.1)) ε (1 / (i.2 + 1 : ℝ)) (xy p.val.1 p.val.2) 1 ∧
         Small (remainder F (denseSeq ℂ i.1)) ε (1 / (i.2 + 1 : ℝ)) (xy p.val.1 p.val.2) I}
  have hc : ∀ i, IsClosed (A i) := by
    intro i
    unfold A
    rw [setOf_and]
    exact (smallClosed (contR hf _) ε _ 1).inter (smallClosed (contR hf _) ε _ I)
  have hu : ⋃ i, A i = univ := by
    apply eq_univ_of_forall
    intro p
    exact mem_iUnion.mpr (approxAt he hd (hsub p.val p.property))
  obtain ⟨i, p, hp⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  obtain ⟨W, hw, hs⟩ := (mem_nhds_subtype E p (A i)).mp (mem_interior_iff_mem_nhds.mp hp)
  exact ⟨p.val, denseSeq ℂ i.1, 1/(i.2 + 1 : ℝ), W, p.property, by positivity, hw,
    fun q hq hq' => hs (show (⟨q,hq⟩ : E) ∈ Subtype.val ⁻¹' W from hq')⟩

private theorem narrow {x : ℝ} {U : Set ℝ} (hu : U ∈ 𝓝 x) (hr : 0 < r) :
    ∃ a b, x ∈ Ioo a b ∧ Ioo a b ⊆ U ∧ ∀ p ∈ Ioo a b, ∀ q ∈ Ioo a b, dist p q < r := by
  obtain ⟨a,b,hx,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hu (ball_mem_nhds x (half_pos hr)))
  refine ⟨a,b,hx,hs.trans inter_subset_left,?_⟩
  intro p hp q hq
  linarith only [dist_triangle p x q, mem_ball.mp (hs hp).2, mem_ball'.mp (hs hq).2]

private theorem anchorX {a b y : ℝ} (hw : ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, dist p q < r)
    {x : ℝ} (hx : x ∈ Icc a b) (hs : Small G ε r (xy x y) 1) :
    Anchor (fun t => G (xy t y)) a b ε := by
  refine ⟨x, hx, ?_⟩
  intro t ht
  have h : t-x ∈ ball (0:ℝ) r := by
    simpa only [mem_ball, Real.dist_eq, sub_zero] using hw t ht x hx
  have e : xy x y + (t-x) • (1 : ℂ) = xy t y := by
    apply Complex.ext <;> simp [xy, Complex.real_smul] <;> ring
  dsimp only
  rw [← e, Real.dist_eq]
  exact hs ⟨t-x,h⟩

private theorem anchorY {c d x : ℝ} (hw : ∀ p ∈ Icc c d, ∀ q ∈ Icc c d, dist p q < r)
    {y : ℝ} (hy : y ∈ Icc c d) (hs : Small G ε r (xy x y) I) :
    Anchor (fun t => G (xy x t)) c d ε := by
  refine ⟨y, hy, ?_⟩
  intro t ht
  have h : t-y ∈ ball (0:ℝ) r := by
    simpa only [mem_ball, Real.dist_eq, sub_zero] using hw t ht y hy
  have e : xy x y + (t-y) • I = xy x t := by
    apply Complex.ext <;> simp [xy, Complex.real_smul] <;> ring
  dsimp only
  rw [← e, Real.dist_eq]
  exact hs ⟨t-y,h⟩

/-- For a fixed positive area tolerance, a relatively open patch of the
exceptional set would in fact consist of regular points. -/
theorem sound_of_axial (hf : Continuous F) (ho : IsOpen N) (hd : Axial F N)
    (he : 0 < ε) {x y : ℝ} (hxy : xy x y ∈ N) : Sound (excess F ε) x y := by
  let P := excess F ε
  let D := (fun q : ℝ × ℝ => xy q.1 q.2) ⁻¹' N
  let E := D ∩ {q : ℝ × ℝ | Sound P q.1 q.2}ᶜ
  have hd' : IsOpen D := ho.preimage continuous_xy
  have hg : IsGδ E := hd'.isGδ.inter (sound_open P).isClosed_compl.isGδ
  by_contra hn
  obtain ⟨p,m,r,W,hp,hr,hw,hsmall⟩ := patch hf he hd hg
    ⟨(x,y),hxy,hn⟩ (fun _ hq => hq.1)
  obtain ⟨U,hu,V,hv,hs⟩ := (mem_nhds_prod_iff (x := p.1) (y := p.2)).mp
    (inter_mem hw (hd'.mem_nhds hp.1))
  obtain ⟨l,u,hx,hU,hwX⟩ := narrow hu hr
  obtain ⟨j,k,hy,hV,hwY⟩ := narrow hv hr
  have hg' (s : ℝ) (h₁ : s ∈ Ioo l u) (t : ℝ) (h₂ : t ∈ Ioo j k) (hn' : ¬ Sound P s t) :
      Small (remainder F m) ε r (xy s t) 1 ∧ Small (remainder F m) ε r (xy s t) I := by
    have hst := hs (show (s,t) ∈ U ×ˢ V from ⟨hU h₁, hV h₂⟩)
    exact hsmall (s,t) ⟨hst.2,hn'⟩ hst.1
  have bad : ¬ Sound P p.1 p.2 := hp.2
  apply bad
  refine ⟨Ioo l u, Ioo j k, isOpen_Ioo, isOpen_Ioo, hx, hy, ?_⟩
  intro a ha b hb c hc d hd'' hab hcd
  refine eliminate (excess_splits hf ε) (K := 12 * ε) (X := Ioo l u) (Y := Ioo j k)
    (by positivity) ?_ hab hcd ⟨Icc_subset_Ioo ha.1 hb.2, Icc_subset_Ioo hc.1 hd''.2⟩
  intro A B C D' hAB hCD hin ht hpos
  obtain ⟨⟨s,hs',ns⟩,⟨t,ht',nt⟩,⟨v,hv',nv⟩,⟨w,hw',nw⟩⟩ := ht
  have hX (q : ℝ) (hq : q ∈ Icc A B) (q' : ℝ) (hq' : q' ∈ Icc A B) :=
    hwX q (hin.1 hq) q' (hin.1 hq')
  have hY (q : ℝ) (hq : q ∈ Icc C D') (q' : ℝ) (hq' : q' ∈ Icc C D') :=
    hwY q (hin.2 hq) q' (hin.2 hq')
  apply thin_of_excess he.le hAB hCD hpos
  rw [← circuit_remainder hf m]
  exact circuit_bound (contR hf m) he.le hAB.le hCD.le
    (anchorY hY hs' (hg' A (hin.1 (left_mem_Icc.mpr hAB.le)) s (hin.2 hs') ns).2)
    (anchorY hY ht' (hg' B (hin.1 (right_mem_Icc.mpr hAB.le)) t (hin.2 ht') nt).2)
    (anchorX hX hv' (hg' v (hin.1 hv') C (hin.2 (left_mem_Icc.mpr hCD.le)) nv).1)
    (anchorX hX hw' (hg' w (hin.1 hw') D' (hin.2 (right_mem_Icc.mpr hCD.le)) nw).1)

end Bruckner.ElementaryRealAnalysis.Chapter12.Looman

import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Boundary

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Complex InnerProductSpace Chapter02 Chapter03
open Real (circleAverage)
open scoped Topology ComplexConjugate ENNReal
variable {U : Set ℂ} {u : ℂ → ℝ} {p : ℂ} {r : ℝ}

def paired (c : ℕ → ℂ) (p : ℂ) (n : ℕ) (z : ℂ) :=
  Term c p z n + conj (Term c p z n)

def expansion (u : ℂ → ℝ) (U : Set ℂ) (p : ℂ) (c : ℕ → ℂ) :=
  (c 0).im = 0 ∧ ∀ r : ℝ, 0 < r → closedBall p r ⊆ U →
    UniformAbsolute (fun n z => Term c p z n) (closedBall p r) ∧
    UniformAbsolute (paired c p) (closedBall p r) ∧
    ∀ z ∈ closedBall p r, HasSum (fun n => paired c p n z) (u z : ℂ)

lemma concentricLift (o : IsOpen U) (h : Harmonic u U) (hp : p ∈ U) :
    ∃ V : Set ℂ, IsOpen V ∧ (∀ r : ℝ, 0 < r → closedBall p r ⊆ U → closedBall p r ⊆ V) ∧
      ∃ G : ℂ → ℂ, Holomorphic G V ∧ (G p).im = 0 ∧
        ∀ z ∈ V, G z + conj (G z) = (u z : ℂ) := by
  let J := {r : ℝ // 0 < r ∧ ball p r ⊆ U}
  let B := fun r : J => ball p (r:ℝ)
  let V := ⋃ r, B r
  have O : IsOpen V := isOpen_iUnion fun _ => isOpen_ball
  have S : V ⊆ U := iUnion_subset fun i => i.property.2
  have L (r : ℝ) (a : 0 < r) (s : closedBall p r ⊆ U) : closedBall p r ⊆ V := by
    obtain ⟨δ,b,t⟩ := (isCompact_closedBall p r).exists_cthickening_subset_open o s
    rw [cthickening_closedBall b.le a.le] at t
    exact (closedBall_subset_ball (show r < δ+r by linarith)).trans
      (subset_iUnion B ⟨δ+r,add_pos b a,ball_subset_closedBall.trans t⟩)
  obtain ⟨r,a,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hp)
  have m := L r a s (mem_closedBall_self a.le)
  have D : Directed (· ⊆ ·) B := by
    intro i j
    rcases le_total i.val j.val with e | e
    · exact ⟨j,ball_subset_ball e,Subset.rfl⟩
    · exact ⟨i,Subset.rfl,ball_subset_ball e⟩
  have C : Convex ℝ V := D.convex_iUnion fun _ => convex_ball _ _
  obtain ⟨F,d⟩ := exercise_3_2_21 O ⟨p,m,C.starConvex m⟩ (f := slope u)
    (fun z hz => HarmonicAt.differentiableAt_complex_partial (h z (S hz)))
  obtain ⟨G,g,e⟩ := liftFromPrimitive O C.isPreconnected
    ((h.mono S).contDiffOn.differentiableOn two_ne_zero) d
  refine ⟨V,O,L,fun z => (G z - (G p).im*I)/2,
    fun z hz => ((g z hz).sub_const _).div_const _,by simp [div_im],fun z hz => ?_⟩
  rw [← e hz]
  apply Complex.ext <;> simp [div_re,div_im] <;> ring

lemma pairedTaylor {V : Set ℂ} {G : ℂ → ℂ} (o : IsOpen V)
    (L : ∀ r : ℝ, 0 < r → closedBall p r ⊆ U → closedBall p r ⊆ V)
    (d : Holomorphic G V) (b : (G p).im = 0)
    (e : ∀ z ∈ V, G z+conj (G z) = (u z : ℂ)) : expansion u U p (taylor G p) := by
  refine ⟨by simpa [taylor],fun r a s => ?_⟩
  obtain ⟨δ,l,j⟩ := (isCompact_closedBall p r).exists_cthickening_subset_open o (L r a s)
  rw [cthickening_closedBall l.le a.le] at j
  have h := (theorem_3_3_1 (((p027_l15 o).mp d).mono (ball_subset_closedBall.trans j))).1
  let c := taylor G p
  let M := fun n => ‖c n‖ * r^n
  have A : Summable M := by
    have q := h (p+(r:ℂ)) (by simp [mem_ball,dist_eq_norm,abs_of_pos a]; linarith)
    simpa [M,c,norm_mul,norm_pow,abs_of_pos a] using q.summable.norm
  have B (n) (z) (hz : z ∈ closedBall p r) : ‖Term c p z n‖ ≤ M n := by
    rw [Term,p041_l06,norm_mul,norm_pow,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hz) n)
      (norm_nonneg _)
  refine ⟨exercise_2_3_8 _ _ A B,exercise_2_3_8 _ _ (A.add A) (fun n z hz => ?_),fun z hz => ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add (B n z hz) (by rw [norm_conj]; exact B n z hz))
  have H : HasSum (Term c p z) (G z) :=
    h z (closedBall_subset_ball (show r < δ+r by linarith) hz)
  rw [← e _ (L _ a s hz)]
  exact H.add H.star

theorem proposition_7_1_3_ii (o : IsOpen U) :
    Harmonic u U ↔ ∀ p ∈ U, ∃ c, expansion u U p c := by
  constructor
  · intro h p hp
    obtain ⟨V,v,l,G,d,b,e⟩ := concentricLift o h hp
    exact ⟨_,pairedTaylor v l d b e⟩
  intro h p hp
  obtain ⟨c,_,l⟩ := h p hp
  obtain ⟨r,a,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hp)
  obtain ⟨A,_,e⟩ := l r a s
  have d : Expands (value c p) c p (ENNReal.ofReal r) := by
    intro z hz
    rw [disk_eq,Metric.eball_ofReal] at hz
    exact p042_l29 (A.1 z (ball_subset_closedBall hz))
  have D := (proposition_2_4_2 d).1
  rw [disk_eq,Metric.eball_ofReal] at D
  have g := (p166_l60 isOpen_ball D).1
  apply harmCongr isOpen_ball (g.add g) _ p (mem_ball_self a)
  intro z hz
  have S : HasSum (Term c p z) (value c p z) :=
    (A.1 z (ball_subset_closedBall hz)).of_norm.hasSum
  simpa using congrArg re ((S.add S.star).unique (e _ (ball_subset_closedBall hz)))
abbrev HarmonicSeriesCriterion := @proposition_7_1_3_ii

theorem p167_l14 {c : ℕ → ℂ} (a : 0 < r) (s : closedBall p r ⊆ U)
    (e : expansion u U p c) : c 0 + conj (c 0) = ↑(u p) := by
  have l := (e.2 r a s).2.2 p (mem_closedBall_self a.le)
  have z : HasSum (fun n => paired c p n p) (paired c p 0 p) :=
    hasSum_single 0 (fun n hn => by simp [paired,Term,p041_l06,zero_pow hn])
  simpa [paired,Term,p041_l06] using z.unique l
abbrev RealSeriesConstant := @p167_l14

theorem exercise_7_1_8 (o : IsOpen U) (h : Harmonic u U) (s : closedBall 0 1 ⊆ U) :
    ∃ c, expansion u U 0 c ∧ 2*c 0 = ↑(Real.circleAverage u 0 1) ∧
      ∀ n : ℕ, 0 < n → c n = circleAverage (fun z => (u z : ℂ)/z^n) 0 1 := by
  obtain ⟨V,v,L,G,d,b,e⟩ := concentricLift o h (s (mem_closedBall_self zero_le_one))
  have E := pairedTaylor v L d b e
  have j := L 1 one_pos s
  obtain ⟨δ,a,t⟩ := (isCompact_closedBall (0:ℂ) 1).exists_cthickening_subset_open v j
  rw [cthickening_closedBall a.le zero_le_one] at t
  have D := (p027_l15 v).mp d
  have k := (D.continuousOn.mono (sphere_subset_closedBall.trans j))
  refine ⟨_,E,?_,fun n m => ?_⟩
  · have Q := p167_l14 one_pos s E
    rw [conj_eq_iff_im.mpr E.1,← two_mul] at Q
    rw [Q,HarmonicOnNhd.circleAverage_eq (h.mono (show closedBall 0 |(1:ℝ)| ⊆ U by simpa))]
  let H := fun z => G z * z^n
  let B := fun z => G z / z^n
  have P : DiffContOnCl ℂ H (ball 0 |(1:ℝ)|) := by
    rw [abs_one]
    exact ⟨(D.mono (ball_subset_closedBall.trans j)).mul (differentiableOn_id.pow n),
      ((D.continuousOn.mono j).mul (continuousOn_id.pow n)).mono closure_ball_subset_closedBall⟩
  have C : ContinuousOn H (sphere 0 1) := k.mul (continuousOn_id.pow n)
  have J : CircleIntegrable B 0 1 := (k.div (continuousOn_id.pow n) (fun w hw =>
    pow_ne_zero _ (show w ≠ 0 by rintro rfl; simp [mem_sphere] at hw))).circleIntegrable zero_le_one
  have T : circleAverage (conjCLE.toContinuousLinearMap ∘ H) 0 1 = 0 := by
    rw [ContinuousLinearMap.circleAverage_comp_comm _ (C.circleIntegrable zero_le_one),P.circleAverage]
    simp [H,zero_pow m.ne']
  have M := (theorem_3_3_1 (D.mono (ball_subset_closedBall.trans t))).2 1 one_pos
    (by linarith) n
  have X : circleAverage B 0 1 = taylor G 0 n := by
    rw [Real.circleAverage_eq_circleIntegral one_ne_zero,M,smul_eq_mul,τ]
    congr 1
    apply circleIntegral.integral_congr zero_le_one
    intro w hw
    simp [B,div_eq_mul_inv,pow_succ]; ring
  rw [← X,← add_zero (circleAverage B 0 1)]
  conv_lhs => rhs; rw [← T]
  erw [← Real.circleAverage_add J
    ((continuous_conj.comp_continuousOn C).circleIntegrable zero_le_one)]
  apply Real.circleAverage_congr_sphere
  intro z hz
  rw [abs_one] at hz
  dsimp only
  rw [← e _ (j (sphere_subset_closedBall hz))]
  simp [H,B,unitInverse hz,div_eq_mul_inv,add_mul]
abbrev FourierRecovery := @exercise_7_1_8

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07

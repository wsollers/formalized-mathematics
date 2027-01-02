import Kinsey.TopologyOfSurfaces.Chapter11.SecantTurn
import Kinsey.TopologyOfSurfaces.Chapter11.Sectors

namespace Kinsey.TopologyOfSurfaces.Chapter11.Phase
open Set Filter
open scoped Topology Real ComplexConjugate
noncomputable section

/-- The plane region in which the three drawn patterns live. -/
def Quadrant : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im}

def cross (t : ℝ) (z : ℂ) : ℂ := ⟨Real.exp (-t)*z.re,Real.exp t*z.im⟩

/-- Inversion in the unit circle. -/
def invert (z : ℂ) : ℂ := (conj z)⁻¹

/-- Fig. 11.12: straight lines into the corner, loops from the corner back to it, and
lines passing by the corner. The loops are the passing lines seen from infinity. -/
def run : Sector → ℝ → ℂ → ℂ
  | .radial, t, z => (Real.exp (-t) : ℝ)*z
  | .crossing, t, z => cross t z
  | .returning, t, z => invert (cross t (invert z))

lemma invert_re (z : ℂ) : (invert z).re = z.re/Complex.normSq z := by
  simp [invert,Complex.inv_re]
lemma invert_im (z : ℂ) : (invert z).im = z.im/Complex.normSq z := by
  simp [invert,Complex.inv_im]
lemma invert_invert (z : ℂ) : invert (invert z) = z := by simp [invert]
lemma invert_norm (z : ℂ) : ‖invert z‖ = ‖z‖⁻¹ := by simp [invert]
lemma invert_ne {z : ℂ} (h : z ≠ 0) : invert z ≠ 0 := by simpa [invert] using h
lemma invert_mem {z : ℂ} (h : z ∈ Quadrant) : invert z ∈ Quadrant :=
  ⟨by rw [invert_re]; exact div_nonneg h.1 (Complex.normSq_nonneg _),
    by rw [invert_im]; exact div_nonneg h.2 (Complex.normSq_nonneg _)⟩
lemma invert_cont {z : ℂ} (h : z ≠ 0) : ContinuousAt invert z := by
  unfold invert
  exact ContinuousAt.inv₀ (by fun_prop) (by simpa using h)

lemma cross_ne {t : ℝ} {z : ℂ} (h : z ≠ 0) : cross t z ≠ 0 := by
  intro e
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  simp only [cross,Complex.zero_re,Complex.zero_im,mul_eq_zero,Real.exp_ne_zero,false_or] at a b
  exact h (Complex.ext a b)
lemma cross_mem {t : ℝ} {z : ℂ} (h : z ∈ Quadrant) : cross t z ∈ Quadrant :=
  ⟨mul_nonneg (Real.exp_pos _).le h.1,mul_nonneg (Real.exp_pos _).le h.2⟩
lemma cross_zero (z : ℂ) : cross 0 z = z := by simp [cross]
lemma cross_add (t u : ℝ) (z : ℂ) : cross (t+u) z = cross t (cross u z) := by
  refine Complex.ext ?_ ?_
  · change Real.exp _*_ = Real.exp _*(Real.exp _*_)
    rw [← mul_assoc,← Real.exp_add]; ring_nf
  · change Real.exp _*_ = Real.exp _*(Real.exp _*_)
    rw [← mul_assoc,← Real.exp_add]
lemma cross_cont : Continuous fun p : ℝ × ℂ => cross p.1 p.2 := by
  have e : (fun p : ℝ × ℂ => cross p.1 p.2) = fun p =>
      ((Real.exp (-p.1)*p.2.re : ℝ) : ℂ)+(Real.exp p.1*p.2.im : ℝ)*Complex.I := by
    funext p
    exact Complex.mk_eq_add_mul_I _ _
  rw [e]
  fun_prop

lemma radial_re (t : ℝ) (z : ℂ) : (run .radial t z).re = Real.exp (-t)*z.re :=
  Complex.re_ofReal_mul _ _
lemma radial_im (t : ℝ) (z : ℂ) : (run .radial t z).im = Real.exp (-t)*z.im :=
  Complex.im_ofReal_mul _ _

lemma run_mem (s : Sector) (t : ℝ) {z : ℂ} (h : z ∈ Quadrant) : run s t z ∈ Quadrant := by
  cases s
  · refine ⟨?_,?_⟩
    · rw [radial_re]; exact mul_nonneg (Real.exp_pos (-t)).le h.1
    · rw [radial_im]; exact mul_nonneg (Real.exp_pos (-t)).le h.2
  · exact invert_mem (cross_mem (invert_mem h))
  · exact cross_mem h

lemma run_zero (s : Sector) (z : ℂ) : run s 0 z = z := by
  cases s <;> simp [run,cross_zero,invert_invert]

lemma run_ne (s : Sector) (t : ℝ) {z : ℂ} (h : z ≠ 0) : run s t z ≠ 0 := by
  cases s
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) h
  · exact invert_ne (cross_ne (invert_ne h))
  · exact cross_ne h

lemma run_add (s : Sector) (t u : ℝ) (z : ℂ) : run s (t+u) z = run s t (run s u z) := by
  cases s
  · change _ = _*(_*_)
    rw [← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
    simp only [run]; ring_nf
  · simp only [run,invert_invert,cross_add]
  · exact cross_add t u z

lemma run_cont (s : Sector) : ContinuousOn (fun p : ℝ × ℂ => run s p.1 p.2) {p | p.2 ≠ 0} := by
  cases s
  · simp only [run]; fun_prop
  · intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    have c : ContinuousAt (fun p : ℝ × ℂ => cross p.1 (invert p.2)) p :=
      cross_cont.continuousAt.comp (f := fun p : ℝ × ℂ => (p.1,invert p.2))
        (continuousAt_fst.prodMk ((invert_cont hp).comp (f := fun p : ℝ × ℂ => p.2)
          continuousAt_snd))
    exact (invert_cont (cross_ne (invert_ne hp))).comp
      (f := fun p : ℝ × ℂ => cross p.1 (invert p.2)) c
  · exact cross_cont.continuousOn

lemma normSq_ne {z : ℂ} (h : z ≠ 0) : Complex.normSq z ≠ 0 := by simpa using h

lemma run_im (s : Sector) (t : ℝ) {z : ℂ} (h : z ≠ 0) : (run s t z).im = 0 ↔ z.im = 0 := by
  cases s
  · simp [radial_im]
  · simp only [run]
    rw [invert_im,div_eq_zero_iff,or_iff_left (normSq_ne (cross_ne (invert_ne h)))]
    simp only [cross]
    rw [mul_eq_zero,or_iff_right (Real.exp_ne_zero _),invert_im,div_eq_zero_iff,
      or_iff_left (normSq_ne h)]
  · simp [run,cross]

lemma run_re (s : Sector) (t : ℝ) {z : ℂ} (h : z ≠ 0) : (run s t z).re = 0 ↔ z.re = 0 := by
  cases s
  · simp [radial_re]
  · simp only [run]
    rw [invert_re,div_eq_zero_iff,or_iff_left (normSq_ne (cross_ne (invert_ne h)))]
    simp only [cross]
    rw [mul_eq_zero,or_iff_right (Real.exp_ne_zero _),invert_re,div_eq_zero_iff,
      or_iff_left (normSq_ne h)]
  · simp [run,cross]

/-- A quantity growing or shrinking at a fixed rate along every line near `z`. -/
lemma run_meter (s : Sector) {z : ℂ} (h : z ≠ 0) (hz : z ∈ Quadrant) :
    ∃ (f : ℂ → ℝ) (κ : ℝ), (κ = 1 ∨ κ = -1) ∧ ContinuousAt f z ∧ 0 < f z ∧
      ∀ t q, f (run s t q) = Real.exp (κ*t)*f q := by
  have pos {w : ℂ} (h : w ≠ 0) (hw : w ∈ Quadrant) : 0 < w.re ∨ 0 < w.im := by
    by_contra! n
    exact h (Complex.ext (le_antisymm n.1 hw.1) (le_antisymm n.2 hw.2))
  cases s
  · refine ⟨fun z => ‖z‖,-1,.inr rfl,by fun_prop,norm_pos_iff.mpr h,fun t q => ?_⟩
    simp only [run]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    ring_nf
  · rcases pos (invert_ne h) (invert_mem hz) with p|p
    · refine ⟨fun z => (invert z).re,-1,.inr rfl,
        Complex.continuous_re.continuousAt.comp (invert_cont h),p,fun t q => ?_⟩
      simp only [run,invert_invert,cross]; ring_nf
    · refine ⟨fun z => (invert z).im,1,.inl rfl,
        Complex.continuous_im.continuousAt.comp (invert_cont h),p,fun t q => ?_⟩
      simp only [run,invert_invert,cross]; ring_nf
  · rcases pos h hz with p|p
    · refine ⟨fun z => z.re,-1,.inr rfl,by fun_prop,p,fun t q => ?_⟩
      simp only [run,cross]; ring_nf
    · refine ⟨fun z => z.im,1,.inl rfl,by fun_prop,p,fun t q => ?_⟩
      simp only [run,cross]; ring_nf

/-- Direction of motion on the first edge, as an angle from the outward ray. -/
def edgeAngle : Sector → ℝ
  | .radial => π
  | .returning => 0
  | .crossing => π

/-- Eventual direction of motion away from the first edge. -/
def restAngle : Sector → ℝ
  | .radial => π
  | .returning => π
  | .crossing => 0

lemma angle_excess (s : Sector) : restAngle s - edgeAngle s = excess s := by
  cases s <;> simp [restAngle,edgeAngle,excess]
lemma edgeAngle_two (s : Sector) : edgeAngle s = 0 ∨ edgeAngle s = π := by
  cases s <;> simp [edgeAngle]
lemma restAngle_two (s : Sector) : restAngle s = 0 ∨ restAngle s = π := by
  cases s <;> simp [restAngle]

/-- Inward motion gets within `ε` of the corner, outward motion gets beyond `1/ε`. -/
def Fate (a ε : ℝ) (z : ℂ) : Prop := (a = π → ‖z‖ < ε) ∧ (a = 0 → ε⁻¹ < ‖z‖)

private lemma slow (B M : ℝ) {ε : ℝ} (h : 0 < ε) : ∃ T, B < T ∧ Real.exp (-T)*M < ε := by
  have l : Tendsto (fun t => Real.exp (-t)*M) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).mul_const M
  exact ((eventually_gt_atTop B).and (l.eventually_lt_const h)).exists

private lemma fast (B M : ℝ) {m : ℝ} (h : 0 < m) : ∃ T, B < T ∧ M < Real.exp T*m :=
  ((eventually_gt_atTop B).and
    ((Real.tendsto_exp_atTop.atTop_mul_const h).eventually_gt_atTop M)).exists

private lemma cross_out {A : Set ℂ} (hA : IsCompact A) (h : ∀ z ∈ A, 0 < z.im) (B M : ℝ) :
    ∃ T, B < T ∧ ∀ z ∈ A, M < ‖cross T z‖ := by
  rcases A.eq_empty_or_nonempty with rfl|ne
  · exact ⟨B+1,by linarith,by simp⟩
  obtain ⟨w,hw,least⟩ := hA.exists_isMinOn ne Complex.continuous_im.continuousOn
  obtain ⟨T,hT,big⟩ := fast B M (h w hw)
  refine ⟨T,hT,fun z hz => big.trans_le ?_⟩
  refine le_trans ?_ (Complex.im_le_norm _)
  exact mul_le_mul_of_nonneg_left (least hz) (Real.exp_pos _).le

private lemma cross_in {z : ℂ} (h : z.im = 0) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ T, B < T ∧ ‖cross T z‖ < ε := by
  obtain ⟨T,hT,small⟩ := slow B |z.re| hε
  refine ⟨T,hT,?_⟩
  have e : cross T z = ((Real.exp (-T)*z.re : ℝ) : ℂ) := Complex.ext rfl (by
    rw [Complex.ofReal_im]; simp [cross,h])
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact small

lemma edge_run (s : Sector) {z : ℂ} (h : z ≠ 0) (e : z.im = 0) {ε : ℝ} (hε : 0 < ε)
    (B : ℝ) : ∃ T, B < T ∧ Fate (edgeAngle s) ε (run s T z) := by
  have np := Real.pi_pos.ne'
  cases s
  · obtain ⟨T,hT,small⟩ := slow B ‖z‖ hε
    refine ⟨T,hT,fun _ => ?_,fun n => (np n).elim⟩
    simp only [run]
    rwa [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  · obtain ⟨T,hT,small⟩ := cross_in (z := invert z) (by rw [invert_im,e,zero_div]) hε B
    refine ⟨T,hT,fun n => (np n.symm).elim,fun _ => ?_⟩
    simp only [run]
    rw [invert_norm]
    exact inv_strictAnti₀ (norm_pos_iff.mpr (cross_ne (invert_ne h))) small
  · obtain ⟨T,hT,small⟩ := cross_in e hε B
    exact ⟨T,hT,fun _ => small,fun n => (np n).elim⟩

lemma rest_run (s : Sector) {A : Set ℂ} (hA : IsCompact A) (h : ∀ z ∈ A, 0 < z.im) {ε : ℝ}
    (hε : 0 < ε) (B : ℝ) : ∃ T, B < T ∧ ∀ z ∈ A, Fate (restAngle s) ε (run s T z) := by
  have np := Real.pi_pos.ne'
  have ne (z) (hz : z ∈ A) : z ≠ 0 := by rintro rfl; exact (h _ hz).ne' rfl
  cases s
  · obtain ⟨M,hM⟩ := hA.isBounded.exists_norm_le
    obtain ⟨T,hT,small⟩ := slow B M hε
    refine ⟨T,hT,fun z hz => ⟨fun _ => ?_,fun n => (np n).elim⟩⟩
    simp only [run]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (hM z hz) (Real.exp_pos _).le).trans_lt small
  · obtain ⟨T,hT,big⟩ := cross_out (A := invert '' A)
      (hA.image_of_continuousOn fun z hz => (invert_cont (ne z hz)).continuousWithinAt) (by
        rintro _ ⟨z,hz,rfl⟩
        rw [invert_im]
        exact div_pos (h z hz) (Complex.normSq_pos.mpr (ne z hz))) B ε⁻¹
    refine ⟨T,hT,fun z hz => ⟨fun _ => ?_,fun n => (np n).elim⟩⟩
    simp only [run]
    rw [invert_norm]
    exact inv_lt_of_inv_lt₀ hε (big _ ⟨z,hz,rfl⟩)
  · obtain ⟨T,hT,big⟩ := cross_out hA h B ε⁻¹
    exact ⟨T,hT,fun z hz => ⟨fun n => (np n.symm).elim,fun _ => big z hz⟩⟩

def drift (s : Sector) (t : ℝ) (p : Quadrant) : Quadrant := ⟨run s t p,run_mem s t p.2⟩

def corner : Quadrant := ⟨0,le_rfl,le_rfl⟩

def ray (x : ℂ) (α : ℝ) : Set ℂ := {z | ∃ ρ : ℝ, 0 ≤ ρ ∧ z = x+ρ*Complex.exp (α*Complex.I)}

/-- The plane sector with vertex `x` between the directions `α` and `β`. -/
def wedge (x : ℂ) (α β : ℝ) : Set ℂ :=
  {z | ∃ ρ : ℝ, 0 ≤ ρ ∧ ∃ θ ∈ Icc α β, z = x+ρ*Complex.exp (θ*Complex.I)}

/-- Around `x` the flow lines of `v` between two rays look like one of the drawings in
Fig. 11.12: a homeomorphism carries the drawn lines to flow lines, and the directions are
all kept or all reversed. The two rays themselves are flow lines. -/
def SectorAt (s : Sector) (v : ℂ → ℂ) (x : ℂ) (α β : ℝ) (N : Set ℂ) : Prop :=
  ∃ e : Quadrant ≃ₜ ↥(wedge x α β ∩ N), (e corner).val = x ∧
    (∀ p, p.val.im = 0 ↔ (e p).val ∈ ray x α) ∧ (∀ p, p.val.re = 0 ↔ (e p).val ∈ ray x β) ∧
    ((∀ p, p ≠ corner → Along v fun t => (e (drift s t p)).val) ∨
      ∀ p, p ≠ corner → Along v fun t => (e (drift s (-t) p)).val)

end
end Kinsey.TopologyOfSurfaces.Chapter11.Phase

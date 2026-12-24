import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Products
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Extension

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Function Filter Metric Complex Real MeasureTheory
open scoped Topology Classical
variable {n : ℕ}

namespace Laurent

-- Split one punctured factor at a time. The inside term is holomorphic
-- on the filled disc, the outside term is entire in the inverse coordinate.
private def annulus (r R : ℝ) := closedBall (0 : ℂ) R \ ball 0 r

private lemma move {r R : ℝ} (hr : 0 < r) (h : r ≤ R) {g : ℂ → ℂ}
    (hd : ∀ t ∈ annulus r R, DifferentiableAt ℂ g t) :
    (∮ t in C(0,R), g t) = ∮ t in C(0,r), g t := by
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr h countable_empty
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => hd _ ⟨ball_subset_closedBall ht.1.1,fun e => ht.1.2 (ball_subset_closedBall e)⟩

private lemma jump {r R : ℝ} {w : ℂ} (hr : 0 < r) (hw : r < ‖w‖) (hR : ‖w‖ < R)
    {g : ℂ → ℂ} (hd : ∀ t ∈ annulus r R, DifferentiableAt ℂ g t) :
    (∮ t in C(0,R), g t / (t-w)) - (∮ t in C(0,r), g t / (t-w)) =
      (2*π*I : ℂ) * g w := by
  have h := hw.trans hR
  have hw' : w ∈ ball 0 R := mem_ball_zero_iff.mpr hR
  have hn : w ∉ closedBall 0 r := mt mem_closedBall_zero_iff.mp hw.not_ge
  have ha : annulus r R ∈ 𝓝 w := inter_mem (closedBall_mem_nhds_of_mem hw')
    (mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhds hn)
      (compl_subset_compl.mpr ball_subset_closedBall))
  have diff : DifferentiableOn ℂ g (annulus r R) :=
    fun t ht => (hd _ ht).differentiableWithinAt
  have hd' (t) (ht : t ∈ annulus r R) : DifferentiableAt ℂ (dslope g w) t := by
    by_cases e : t = w
    · subst t; exact ((Complex.differentiableOn_dslope ha).mpr diff).differentiableAt ha
    exact (differentiableAt_dslope_of_ne e).mpr (hd t ht)
  have eq (s : ℝ) (hs : 0 < s) (hr' : r ≤ s) (hR' : s ≤ R) (hne : ‖w‖ ≠ s) :
      (∮ t in C(0,s), dslope g w t) = (∮ t in C(0,s), g t / (t-w)) -
        (∮ t in C(0,s), (t-w)⁻¹) * g w := by
    have ne (t) (ht : t ∈ sphere 0 s) : t ≠ w := by
      rintro rfl; exact hne (by simpa [mem_sphere] using ht)
    have hc : ContinuousOn (fun t => (t-w)⁻¹) (sphere 0 s) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun t ht => sub_ne_zero.mpr (ne t ht)
    have hg : ContinuousOn g (sphere 0 s) := diff.continuousOn.mono fun t ht => by
      have e : ‖t‖ = s := by simpa [mem_sphere] using ht
      exact ⟨mem_closedBall_zero_iff.mpr (e.trans_le hR'),
        fun h => (hr'.trans_eq e.symm).not_gt (mem_ball_zero_iff.mp h)⟩
    rw [← smul_eq_mul,← circleIntegral.integral_smul_const,← circleIntegral.integral_sub]
    · apply circleIntegral.integral_congr hs.le
      intro t ht
      dsimp only; rw [dslope_of_ne _ (ne t ht),slope_def_field,smul_eq_mul,sub_div,div_eq_mul_inv (g w),mul_comm (g w)]
    · exact (hg.div (continuousOn_id.sub continuousOn_const)
        (fun t ht => sub_ne_zero.mpr (ne t ht))).circleIntegrable hs.le
    · exact (hc.smul continuousOn_const).circleIntegrable hs.le
  have zero : (∮ t in C(0,r), (t-w)⁻¹) = 0 := by
    have d (t) (ht : t ∈ closedBall (0 : ℂ) r) :
        DifferentiableAt ℂ (fun z => (z-w)⁻¹) t :=
      (differentiableAt_id.sub_const _).inv (sub_ne_zero.mpr (ne_of_mem_of_not_mem ht hn))
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => d t (ball_subset_closedBall ht.1))
  have e := move hr h.le hd'
  rw [eq R (hr.trans h) h.le le_rfl hR.ne,eq r hr le_rfl h.le hw.ne',
    circleIntegral.integral_sub_inv_of_mem_ball hw',zero,zero_mul,sub_zero] at e
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact sub_eq_iff_eq_add.mp e)

private def good (b : Bool) (D : Set ℂ) (w : ℂ) (r : ℝ) :=
  0 < r ∧ closedBall 0 r ⊆ D ∧ (if b then r * ‖w‖ < 1 else ‖w‖ < r)

private def kernel (b : Bool) (w t : ℂ) :=
  if b then w / (1-t*w) else (t-w)⁻¹

private lemma kernel_ok {b D w r R} (hr : good b D w r) (hR : good b D w R)
    {t} (ht : t ∈ annulus r R) :
    (if b then 1-t*w else t-w) ≠ 0 := by
  cases b
  · exact sub_ne_zero.mpr fun e => ht.2 (e.symm ▸ mem_ball_zero_iff.mpr hr.2.2)
  · apply sub_ne_zero.mpr
    intro h
    have lt : ‖t*w‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp ht.1)
        (norm_nonneg _)).trans_lt hR.2.2
    simp [← h] at lt

variable {i : Fin n} {D : Set ℂ} {U T : Set (Space n)} {f : Space n → ℂ}

private def panel (b : Bool) (i : Fin n) (f : Space n → ℂ) (x : Space n) (r : ℝ) :=
  (2*π*I : ℂ)⁻¹ * ∮ t in C(0,r), f (update x i t) * kernel b (x i) t

private def project (b : Bool) (i : Fin n) (D : Set ℂ) (f : Space n → ℂ) (x : Space n) :=
  if h : ∃ r, good b D (x i) r then panel b i f x h.choose else 0

private def fits (i : Fin n) (D : Set ℂ) (U : Set (Space n)) (x : Space n) :=
  ∀ t ∈ D, t ≠ 0 → update x i t ∈ U

private lemma panel_eq {b : Bool} {x : Space n} (hf : definition_1_1_2 U f)
    (hx : fits i D U x) {r : ℝ} (hr : good b D (x i) r) :
    project b i D f x = panel b i f x r := by
  classical
  have agree {s t : ℝ} (h : s ≤ t) (hs : good b D (x i) s) (ht : good b D (x i) t) :
      panel b i f x t = panel b i f x s := by
    unfold panel
    congr 1
    apply move hs.1 h
    intro z hz
    have hn : z ≠ 0 := fun e => hz.2 (e.symm ▸ mem_ball_self hs.1)
    have hg : DifferentiableAt ℂ (slice f x i) z := slice_at hf (hx z (ht.2.1 hz.1) hn)
    refine hg.mul ?_
    have ne := kernel_ok hs ht hz
    cases b
    · exact (differentiableAt_id.sub_const _).inv ne
    · exact (differentiableAt_const (x i)).div
        ((differentiableAt_const 1).sub (differentiableAt_id.mul_const (x i))) ne
  have ex : ∃ s, good b D (x i) s := ⟨r,hr⟩
  rw [project,dif_pos ex]
  rcases le_total r ex.choose with h|h
  · exact agree h hr ex.choose_spec
  · exact (agree h ex.choose_spec hr).symm

private def tail (z : Space (n+1)) : Space n := fun j => z j.succ
private def base (x : Space n) : Space (n+1) := Fin.cons 0 x

-- Treat the circle as one extra coordinate. The transverse average
-- differentiates in all the other coordinates simultaneously.
private lemma panel_diff {b : Bool} {x : Space n} (ho : IsOpen U)
    (hf : definition_1_1_2 U f) (hx : fits i D U x) {r} (hr : good b D (x i) r) :
    DifferentiableAt ℂ (fun y => panel b i f y r) x := by
  let v : Space (n+1) := Pi.single 0 1
  let A := fun z : Space (n+1) => update (tail z) i (z 0)
  let L := fun z : Space (n+1) => if b then 1-z 0*tail z i else z 0-tail z i
  let W := A ⁻¹' U ∩ L ⁻¹' {0}ᶜ
  let G := fun z : Space (n+1) => z 0 * (f (A z) * kernel b (tail z i) (z 0))
  have da : Differentiable ℂ A := by
    apply differentiable_pi.mpr
    intro j; by_cases e : j = i <;> simp [A,e,update_of_ne,tail] <;> fun_prop
  have dl : Differentiable ℂ L := by cases b <;> simp [L,tail] <;> fun_prop
  have hw : IsOpen W := (ho.preimage da.continuous).inter
    (isClosed_singleton.isOpen_compl.preimage dl.continuous)
  have hg : definition_1_1_2 W G := by
    apply of_joint hw
    have df := (joint ho hf).comp da.differentiableOn
      (show MapsTo A W U from fun _ h => h.1)
    have dk : DifferentiableOn ℂ (fun z => kernel b (tail z i) (z 0)) W := by
      have hn : ∀ z ∈ W, L z ≠ 0 := fun _ h => h.2
      cases b
      · exact dl.differentiableOn.inv hn
      · simp only [kernel,↓reduceIte,div_eq_mul_inv]
        exact DifferentiableOn.mul (by unfold tail; fun_prop) (dl.differentiableOn.inv hn)
    exact DifferentiableOn.mul (by fun_prop) (df.mul dk)
  have eq (y : Space n) (t : ℂ) :
      line (base y) v t 0 = t ∧ tail (line (base y) v t) = y := by
    refine ⟨by simp [line,base,v],?_⟩
    funext j; simp [tail,line,base,v,Pi.single_apply]
  have hw' : MapsTo (line (base x) v) (sphere 0 r) W := by
    intro t ht
    have ha : t ∈ annulus r r := ⟨sphere_subset_closedBall ht,fun h =>
      (mem_ball.mp h).ne (mem_sphere.mp ht)⟩
    have hne : t ≠ 0 := fun e => ha.2 (e.symm ▸ mem_ball_self hr.1)
    simpa only [W,mem_inter_iff,mem_preimage,A,L,(eq x t).1,(eq x t).2,mem_compl_iff,
      mem_singleton_iff] using And.intro (hx t (hr.2.1 ha.1) hne) (kernel_ok hr hr ha)
  have db : Differentiable ℂ (base (n := n)) := by
    apply differentiable_pi.mpr
    intro j; cases j using Fin.cases <;> simp [base] <;> fun_prop
  refine ((p041_l34 hw hg hr.1 hw').comp x (db x)).congr_of_eventuallyEq ?_
  filter_upwards with y
  rw [comp_apply,p041_l22,circleAverage_eq_circleIntegral hr.1.ne',smul_eq_mul,panel]
  congr 1
  apply circleIntegral.integral_congr hr.1.le
  intro t ht
  have hn : t ≠ 0 := by
    rintro rfl
    simpa [mem_sphere,hr.1.ne] using ht
  simp only [comp_apply,G,A,(eq y t).1,(eq y t).2,sub_zero,smul_eq_mul,inv_mul_cancel_left₀ hn]

private lemma project_diff {b : Bool} (ho : IsOpen U) (hf : definition_1_1_2 U f)
    (ht : IsOpen T) (h : ∀ x ∈ T, fits i D U x ∧ ∃ r, good b D (x i) r) :
    definition_1_1_2 T (project b i D f) := by
  apply of_joint ht
  intro x hx
  obtain ⟨hs,r,hr⟩ := h x hx
  have he : ∀ᶠ y in 𝓝 x, good b D (y i) r := by
    have hg : IsOpen {y : Space n | if b then r * ‖y i‖ < 1 else ‖y i‖ < r} := by
      cases b
      · exact isOpen_lt (continuous_apply i).norm continuous_const
      · exact isOpen_lt (continuous_const.mul (continuous_apply i).norm) continuous_const
    filter_upwards [hg.mem_nhds hr.2.2] with y hy using ⟨hr.1,hr.2.1,hy⟩
  refine ((panel_diff ho hf hs hr).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [he,ht.mem_nhds hx] with y hy hy' using panel_eq hf (h y hy').1 hy

def invert (i : Fin n) (x : Space n) := update x i (x i)⁻¹

private lemma reconstruct {x : Space n} (hf : definition_1_1_2 U f)
    (hx : fits i D U x) (hne : x i ≠ 0) {R r}
    (hR : good false D (x i) R) (hr : good true D ((invert i x) i) r) :
    project false i D f x + project true i D f (invert i x) = f x := by
  have h : fits i D U (invert i x) := by simpa [fits,invert] using hx
  rw [panel_eq hf hx hR,panel_eq hf h hr]
  have hlt : r < ‖x i‖ := by
    have lt : r * ‖(invert i x) i‖ < 1 := hr.2.2
    simpa [invert,← div_eq_mul_inv,div_lt_iff₀ (norm_pos_iff.mpr hne)] using lt
  have hd (t) (ht : t ∈ annulus r R) : DifferentiableAt ℂ (slice f x i) t :=
    slice_at hf (hx t (hR.2.1 ht.1) (fun e => ht.2 (e.symm ▸ mem_ball_self hr.1)))
  have H := jump hr.1 hlt hR.2.2 hd
  have he : (∮ t in C(0,r), f (update (invert i x) i t) * kernel true ((invert i x) i) t) =
      (-1:ℂ) * (∮ t in C(0,r), slice f x i t / (t-x i)) := by
    rw [← circleIntegral.integral_const_mul]
    apply circleIntegral.integral_congr hr.1.le
    intro t ht
    have hn : t - x i ≠ 0 := sub_ne_zero.mpr fun e =>
      hlt.ne' (by simpa [mem_sphere,e] using ht)
    have hn' := kernel_ok hr hr (show t ∈ annulus r r from
      ⟨sphere_subset_closedBall ht,fun e => (mem_ball.mp e).ne (mem_sphere.mp ht)⟩)
    simp only [invert,update_self,update_idem,kernel,↓reduceIte,slice] at hn' ⊢
    field_simp [hn,hn']
    <;> ring_nf
    have ht' : -t + x i ≠ 0 := by rw [neg_add_eq_sub]; exact sub_ne_zero.mpr (sub_ne_zero.mp hn).symm
    field_simp; ring
  have hp : (∮ t in C(0,R), f (update x i t) * kernel false (x i) t) =
      (∮ t in C(0,R), slice f x i t / (t-x i)) := by
    simp [kernel,slice,div_eq_mul_inv]
  unfold panel
  rw [hp,he,← mul_add,neg_one_mul,← sub_eq_add_neg,H,inv_mul_cancel_left₀
    (by simp [Real.pi_ne_zero, I_ne_zero])]
  simp [slice]

def shape (B : Fin n → Set ℂ) :=
  ∀ j, B j = univ ∨ ∃ R : ℝ, 0 < R ∧ B j = ball 0 R

def region (B : Fin n → Set ℂ) (S : Finset (Fin n)) :=
  {x : Space n | ∀ j, x j ∈ B j ∧ (j ∈ S → x j ≠ 0)}

variable {B : Fin n → Set ℂ} {S : Finset (Fin n)}

lemma region_open (hB : shape B) (S : Finset (Fin n)) : IsOpen (region B S) := by
  simp only [region,setOf_forall]
  apply isOpen_iInter_of_finite
  intro j
  have ho : IsOpen (B j) := by
    rcases hB j with h|⟨_,_,h⟩ <;> rw [h] <;> first | exact isOpen_univ | exact isOpen_ball
  have hc : Continuous (fun x : Space n => x j) := continuous_apply j
  by_cases h : j ∈ S
  · simp only [h,true_implies]
    exact (ho.preimage hc).inter ((isClosed_singleton (x := (0:ℂ))).isOpen_compl.preimage hc)
  · simp only [h,false_implies,and_true]
    exact ho.preimage hc

private lemma pos_radius (hB : shape B) {z} (hz : z ∈ B i) :
    ∃ R, good false (B i) z R := by
  rcases hB i with e|⟨s,_,e⟩
  · exact ⟨‖z‖+1,by positivity,by simp [e],lt_add_one _⟩
  rw [e] at hz
  obtain ⟨R,hR,hs⟩ := exists_between (mem_ball_zero_iff.mp hz)
  exact ⟨R,(norm_nonneg _).trans_lt hR,by rw [e]; exact closedBall_subset_ball hs,hR⟩

private lemma neg_radius (hB : shape B) (i : Fin n) (z : ℂ) :
    ∃ r, good true (B i) z r := by
  have h : (0 : ℂ) ∈ B i := by
    rcases hB i with e|⟨s,hs,e⟩
    · simp [e]
    · rw [e]; exact mem_ball_self hs
  obtain ⟨s,hs,he,_⟩ := pos_radius hB h
  let r := min s (‖z‖+1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,(closedBall_subset_closedBall (min_le_left _ _)).trans he,?_⟩
  have h₁ : r ≤ (‖z‖+1)⁻¹ := min_le_right _ _
  have h₂ : r * (‖z‖+1) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity),one_div]; exact h₁
  change r * ‖z‖ < 1
  nlinarith

private lemma splitFactor (hB : shape B)
    (hf : definition_1_1_2 (region B (insert i S)) f) :
    ∃ g h, definition_1_1_2 (region B S) g ∧
      definition_1_1_2 (region (update B i univ) S) h ∧
      EqOn (g + h ∘ invert i) f (region B (insert i S)) := by
  let C := update B i univ
  have hC : shape C := by
    intro j
    by_cases e : j = i
    · left; simp [C,e]
    · simpa [C,update_of_ne e] using hB j
  have fit (x : Space n) (hx : ∀ j, j ≠ i → x j ∈ B j ∧ (j ∈ S → x j ≠ 0)) :
      fits i (B i) (region B (insert i S)) x := by
    intro t ht hn j
    by_cases e : j = i
    · simp [e,ht,hn]
    · simpa [update_of_ne e,e] using hx j e
  refine ⟨project false i (B i) f,project true i (B i) f,
    project_diff (region_open hB _) hf (region_open hB _) (fun x hx =>
      ⟨fit x (fun j _ => hx j),pos_radius hB (hx i).1⟩),
    project_diff (region_open hB _) hf (region_open hC _) (fun x hx =>
      ⟨fit x (fun j e => by simpa [C,update_of_ne e] using hx j),neg_radius hB _ _⟩),?_⟩
  intro x hx
  obtain ⟨R,hR⟩ := pos_radius hB (hx i).1
  obtain ⟨r,hr⟩ := neg_radius hB i ((invert i x) i)
  exact reconstruct hf (fit x (fun j _ => ⟨(hx j).1,fun h => (hx j).2
    (Finset.mem_insert_of_mem h)⟩)) ((hx i).2 (Finset.mem_insert_self ..)) hR hr

private def reverse (i : Fin n) : Equiv.Perm (Fin n → ℤ) where
  toFun α := update α i (-α i)
  invFun α := update α i (-α i)
  left_inv α := by simp
  right_inv α := by simp

private lemma invert_term (i : Fin n) (α : Fin n → ℤ) (x : Space n) :
    p019_l03 x (reverse i α) = p019_l03 (invert i x) α := by
  apply Finset.prod_congr rfl
  intro j _
  by_cases e : j = i <;> simp [reverse,invert,e,update_of_ne,inv_zpow,zpow_neg]

private lemma pull {α : Type*} {u : α → Space n → ℂ} {K : Set (Space n)}
    (g : Space n → Space n) (h : HasSumUniformlyOn u f (g '' K)) :
    HasSumUniformlyOn (fun j => u j ∘ g) (f ∘ g) K := by
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
  simpa only [comp_def] using (h.tendstoUniformlyOn.comp g).mono (subset_preimage_image g K)

def expansion (S : Finset (Fin n)) (U : Set (Space n)) (f : Space n → ℂ) :=
  ∃ c : (Fin n → ℤ) → ℂ, (∀ α j, j ∉ S → α j < 0 → c α = 0) ∧
    ∀ K ⊆ U, IsCompact K → HasSumUniformlyOn (fun α x => c α * p019_l03 x α) f K

private lemma ordinary_expansion (hB : shape B) (hf : definition_1_1_2 (region B ∅) f) :
    expansion ∅ (region B ∅) f := by
  let e := fun α : MultiIndex n => fun j => (α j : ℤ)
  have hi : Injective e := by
    intro α β h; funext j; exact Int.ofNat_inj.mp (congrFun h j)
  let c := p022_l31 f 0
  have h : p022_l06 0 (region B ∅) :=
    ⟨B,by ext x; simp [region,Set.pi],hB⟩
  refine ⟨extend e c 0,?_,?_⟩
  · intro α j _ hn
    apply Function.extend_apply' (f := e) c (fun _ => (0:ℂ))
    rintro ⟨β,rfl⟩
    exact (Int.natCast_nonneg _).not_gt hn
  intro K hK hk
  have ht := (exercise_1_2_3 h hf K hK hk).1
  unfold HasSumUniformlyOn at ht ⊢
  refine (hi.hasSum_iff ?_).mp ?_
  · intro β hβ
    simp [show Function.extend e c 0 β = 0 from Function.extend_apply' (f := e) c (fun _ => (0:ℂ)) β hβ]; rfl
  · simpa only [comp_def,hi.extend_apply, e, p019_l30, p019_l03, p018_l35, zpow_natCast,
      sub_zero,c] using ht

lemma expand (hB : shape B) (hf : definition_1_1_2 (region B S) f) :
    expansion S (region B S) f := by
  induction S using Finset.induction_on generalizing B f with
  | empty => exact ordinary_expansion hB hf
  | @insert i S hi ih =>
    let C := update B i univ
    have hC : shape C := by
      intro j
      by_cases e : j = i
      · left; simp [C,e]
      · simpa [C,update_of_ne e] using hB j
    obtain ⟨g,h,hg,hh,he⟩ := splitFactor (i := i) (S := S) hB hf
    obtain ⟨c,hc,hg'⟩ := ih hB hg
    obtain ⟨d,hd,hh'⟩ := ih hC hh
    refine ⟨fun α => c α + d (reverse i α),?_,?_⟩
    · intro α j hj hα
      simp only [Finset.mem_insert,not_or] at hj
      dsimp only; rw [hc α j hj.2 hα,hd _ j hj.2 (by simpa [reverse,update_of_ne hj.1]),zero_add]
    intro K hK hk
    have hs : K ⊆ region B S := fun x hx j => ⟨(hK hx j).1,
      fun h => (hK hx j).2 (Finset.mem_insert_of_mem h)⟩
    have hm : invert i '' K ⊆ region C S := by
      rintro _ ⟨x,hx,rfl⟩ j
      by_cases e : j = i
      · simp [C,invert,e,hi]
      · simpa [invert,C,update_of_ne e] using hs hx j
    have cont : ContinuousOn (invert i) K := by
      apply continuousOn_pi.mpr
      intro j
      by_cases e : j = i
      · simp only [invert,e,update_self]
        exact (continuous_apply i).continuousOn.inv₀ fun _ hx =>
          (hK hx i).2 (Finset.mem_insert_self ..)
      · simp only [invert,update_of_ne e]; exact (continuous_apply j).continuousOn
    have ht := pull (invert i) (hh' _ hm (hk.image_of_continuousOn cont))
    have hs' : HasSumUniformlyOn (fun α x => d (reverse i α) * p019_l03 x α)
        (h ∘ invert i) K := by
      unfold HasSumUniformlyOn at ht ⊢
      apply (reverse i).hasSum_iff.mp
      have inv (α) : reverse i (reverse i α) = α := (reverse i).left_inv α
      simpa only [comp_def,inv,invert_term] using ht
    have ht' : HasSumUniformlyOn (fun α x => c α * p019_l03 x α +
        d (reverse i α) * p019_l03 x α) (g + h ∘ invert i) K :=
      HasSum.add (hg' K hs hk) hs'
    simpa only [add_mul] using ht'.congr_right (he.mono hK)

-- The regular Laurent part in an unrestricted coordinate is also
-- useful for comparing the local primitives in Exercise 4.4.21.
def regularPart (i : Fin n) (f : Space n → ℂ) := project false i univ f

lemma regularPart_hol (i : Fin n) (o : IsOpen U) (v : IsOpen T)
    (hol : DifferentiableOn ℂ f U)
    (fibres : ∀ x ∈ T, ∀ t : ℂ, t ≠ 0 → update x i t ∈ U) :
    DifferentiableOn ℂ (regularPart i f) T := by
  apply joint v
  exact project_diff o (of_joint o hol) v (fun x hx =>
    ⟨fun t _ ht => fibres x hx t ht,‖x i‖ + 1,by positivity,subset_univ _,lt_add_one _⟩)

lemma regularPart_formula (i : Fin n) {x : Space n} (o : IsOpen U)
    (hol : DifferentiableOn ℂ f U) (fibres : ∀ t : ℂ, t ≠ 0 → update x i t ∈ U)
    {r : ℝ} (large : ‖x i‖ < r) :
    regularPart i f x =
      (2*π*I : ℂ)⁻¹ * (∮ t in C(0,r), (t-x i)⁻¹ * f (update x i t)) ∧
      CircleIntegrable (fun t => (t-x i)⁻¹ * f (update x i t)) 0 r := by
  have pos := (norm_nonneg _).trans_lt large
  constructor
  · unfold regularPart
    rw [panel_eq (of_joint o hol) (show fits i univ U x from fun t _ ht => fibres t ht)
      (show good false univ (x i) r from ⟨pos,subset_univ _,large⟩)]
    simp only [panel,kernel,Bool.false_eq_true,↓reduceIte,mul_comm (f _)]
  apply ContinuousOn.circleIntegrable pos.le
  intro t ht
  have size : ‖t‖ = r := by simpa [mem_sphere] using ht
  have nz : t ≠ 0 := norm_pos_iff.mp (size.trans_gt pos)
  have ne : t - x i ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e] at size; exact large.ne size)
  exact (((differentiableAt_id.sub_const (x i)).inv ne).mul
    (slice_at (of_joint o hol) (fibres t nz))).continuousAt.continuousWithinAt

-- If two holomorphic functions on a punctured line differ by an
-- entire function, their regular parts differ by that very function.
lemma regularPart_sub (i : Fin n) {x : Space n} {g h : Space n → ℂ}
    (o : IsOpen U) (v : IsOpen T) (left : DifferentiableOn ℂ f U)
    (right : DifferentiableOn ℂ g T)
    (fibres : ∀ t : ℂ, t ≠ 0 → update x i t ∈ U ∩ T)
    (entire : Differentiable ℂ (slice h x i))
    (agree : ∀ t : ℂ, t ≠ 0 → f (update x i t) - g (update x i t) = h (update x i t)) :
    regularPart i f x - regularPart i g x = h x := by
  let r := ‖x i‖+1
  have pos : 0 < r := by unfold r; positivity
  have size : ‖x i‖ < r := lt_add_one _
  obtain ⟨a,ia⟩ := regularPart_formula i o left (fun t ht => (fibres t ht).1) size
  obtain ⟨b,ib⟩ := regularPart_formula i v right (fun t ht => (fibres t ht).2) size
  rw [a,b,← mul_sub,← circleIntegral.integral_sub ia ib]
  have cauchy := entire.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    (mem_ball_zero_iff.mpr size)
  simp only [smul_eq_mul] at cauchy
  have value : slice h x i (x i) = h x := by simp [slice]
  refine Eq.trans ?_ (cauchy.trans value)
  congr 1
  apply circleIntegral.integral_congr pos.le
  intro t ht
  have nz : t ≠ 0 := norm_pos_iff.mp (show 0 < ‖t‖ by
    rw [show ‖t‖ = r by simpa [mem_sphere] using ht]; exact pos)
  simp only [slice,← mul_sub,agree t nz]

lemma regularPart_eq (i : Fin n) {x : Space n} (o : IsOpen U)
    (hol : DifferentiableOn ℂ f U) (fibres : ∀ t : ℂ, update x i t ∈ U) :
    regularPart i f x = f x := by
  have entire : Differentiable ℂ (slice f x i) :=
    fun t => slice_at (of_joint o hol) (fibres t)
  have size := lt_add_one ‖x i‖
  have cauchy := entire.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    (mem_ball_zero_iff.mpr size)
  rw [(regularPart_formula i o hol (fun t _ => fibres t) size).1]
  simpa [slice,smul_eq_mul] using cauchy

end Laurent

-- An integer index in an unpunctured direction contributes only when
-- nonnegative. Zero extension of the array keeps a common index type.
open Laurent in
theorem exercise_1_2_4 (a : Space n) (B : Fin n → Set ℂ) (S : Finset (Fin n))
    (hB : shape B) (f : Space n → ℂ)
    (hf : definition_1_1_2 {z | z-a ∈ region B S} f) :
    ∃ c : (Fin n → ℤ) → ℂ, (∀ α j, j ∉ S → α j < 0 → c α = 0) ∧
      ∀ K ⊆ {z | z-a ∈ region B S}, IsCompact K →
        HasSumUniformlyOn (fun α z => c α * p019_l03 (z-a) α) f K := by
  let g := fun x => f (x+a)
  have ho : IsOpen {z | z-a ∈ region B S} :=
    (region_open hB S).preimage (show Continuous (fun z => z-a) by fun_prop)
  have hg : definition_1_1_2 (region B S) g := of_joint (region_open hB S)
    ((joint ho hf).comp (show DifferentiableOn ℂ (fun x => x+a) (region B S) by fun_prop)
      (fun x hx => show x+a-a ∈ region B S by simpa))
  obtain ⟨c,hc,hs⟩ := expand hB hg
  refine ⟨c,hc,?_⟩
  intro K hK hk
  have hm : (fun z => z-a) '' K ⊆ region B S := image_subset_iff.mpr hK
  simpa only [comp_def,g,sub_add_cancel] using pull (fun z => z-a)
    (hs _ hm (hk.image (by fun_prop)))
abbrev LaurentExpansionOnPuncturedProducts := @exercise_1_2_4

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01

import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Consequences
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Int.Order.Units
import Mathlib.GroupTheory.Perm.Sign

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Function Metric Complex
open scoped ComplexConjugate Topology
variable {n : ℕ} {U : Set (Space n)} {F G : Space n → Space n}

-- An origin-fixing automorphism of either model preserves its defining norm.
private lemma linear_part (hu : p039_l04 U) (hb : Bornology.IsBounded U)
    (N : Space n → ℝ) (hN : ∀ z, 0 ≤ N z)
    (hs : ∀ (c : ℂ) z, N (c • z) = ‖c‖ * N z) (hU : ∀ z, z ∈ U ↔ N z < 1)
    (ha : (0 : Space n) ∈ U) (hf : definition_1_4_1 U U F G) (he : F 0 = 0) :
    ∃ L : Space n →L[ℂ] Space n, EqOn F L U ∧ ∀ z, N (L z) = N z := by
  let L := fderiv ℂ F 0
  let M := fderiv ℂ G 0
  have hL : EqOn F L U := corollary_1_5_2 hu hu hb ha hf he
  obtain ⟨hF,hG,mF,mG,lF,lG⟩ := hf
  have hM : EqOn G M U := corollary_1_5_2 hu hu hb ha
    ⟨hG,hF,mG,mF,lG,lF⟩ (by simpa [he] using lF ha)
  have hml : M.comp L = 1 := by
    have e : (⇑(M.comp L)) =ᶠ[𝓝 (0 : Space n)] id := by
      filter_upwards [hu.1.1.mem_nhds ha] with z hz
      rw [ContinuousLinearMap.comp_apply,← hL hz,← hM (mF hz),lF hz]; rfl
    exact (M.comp L).hasFDerivAt.unique ((hasFDerivAt_id (𝕜 := ℂ) _).congr_of_eventuallyEq e)
  have bound (P : Space n →L[ℂ] Space n) (hp : MapsTo P U U) (x) : N (P x) ≤ N x := by
    by_contra! h
    obtain ⟨r,hr,hr'⟩ := exists_between h
    have hr₀ := (hN x).trans_lt hr
    have e (z) : (r:ℂ)⁻¹ • z ∈ U ↔ N z < r := by
      rw [hU,hs,norm_inv,norm_real,Real.norm_of_nonneg hr₀.le,inv_mul_lt_iff₀ hr₀,mul_one]
    exact hr'.not_ge ((e _).mp (by rw [← map_smul]; exact hp ((e _).mpr hr))).le
  refine ⟨L,hL,fun z => le_antisymm (bound L (fun x hx => hL hx ▸ mF hx) z) ?_⟩
  have h := bound M (fun x hx => hM hx ▸ mG hx) (L z)
  rwa [← ContinuousLinearMap.comp_apply,hml,ContinuousLinearMap.one_apply] at h

private lemma center (hu : IsOpen U) (hf : definition_1_4_1 U U F G)
    (T : Space n → Space n) (ht : DifferentiableOn ℂ T U) (hm : MapsTo T U U)
    (hi : LeftInvOn T T U) (he : T 0 = G 0) (h0 : (0 : Space n) ∈ U) :
    definition_1_4_1 U U (F ∘ T) (T ∘ G) ∧ (F ∘ T) 0 = 0 := by
  obtain ⟨hF,hG,mF,mG,lF,lG⟩ := hf
  have hT := (map_iff hu).mpr ht
  exact ⟨⟨theorem_1_3_5 hu hu hT hF hm, theorem_1_3_5 hu hu hG hT mG,
    mF.comp hm,hm.comp mG, fun _ hx => by simp [lF (hm hx),hi hx],
    fun _ hx => by simp [hi (mG hx),lG hx]⟩, by rw [comp_apply,he,lG h0]⟩

def p039_l44 (a z : ℂ) := (a-z) / (1-conj a*z)
abbrev DiscInvolution := p039_l44

lemma disc_shift {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1-conj a*z ≠ 0 ∧ ‖p039_l44 a z‖ < 1 ∧ p039_l44 a (p039_l44 a z) = z := by
  have aux (w : ℂ) (h : ‖w‖ < 1) : 0 < 1 - ‖w‖^2 := by nlinarith [norm_nonneg w]
  have e : ‖1-conj a*z‖^2 - ‖a-z‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
    apply Complex.ofReal_injective
    simp only [ofReal_sub,ofReal_one,ofReal_mul,← (Chapter00.p006_l28 _).1,
      map_sub,map_one,map_mul,starRingEnd_self_apply]
    ring
  have ht : ‖a-z‖ < ‖1-conj a*z‖ := by
    nlinarith [norm_nonneg (1-conj a*z),mul_pos (aux a ha) (aux z hz)]
  have hp := (norm_nonneg _).trans_lt ht
  have hn := norm_pos_iff.mp hp
  have h : ‖p039_l44 a z‖ < 1 := by rw [p039_l44,norm_div,div_lt_one₀ hp]; exact ht
  have hn' : 1-conj a*p039_l44 a z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro eq
    have hl : ‖conj a * p039_l44 a z‖ < 1 := by
      rw [norm_mul,norm_conj]; exact mul_lt_one_of_nonneg_of_lt_one_left
        (norm_nonneg _) ha (by exact h.le)
    simp [← eq] at hl
  refine ⟨hn,h,?_⟩
  rw [p039_l44,div_eq_iff hn']
  unfold p039_l44; field_simp [hn]; ring_nf
  rw [mul_comm z] <;> field_simp [hn] <;> ring

private lemma axes (L : Space n →L[ℂ] Space n) (hL : ∀ z, ‖L z‖ = ‖z‖) :
    ∃ (σ : Equiv.Perm (Fin n)) (c : Space n), (∀ i, ‖c i‖ = 1) ∧
      ∀ i z, L z (σ i) = c i * z i := by
  let e (i : Fin n) : Space n := Pi.single i 1
  have he (i) : ‖L (e i)‖ = 1 := by rw [hL]; simp [e,Pi.norm_single]
  have hit (i) : ∃ j, ‖L (e i) j‖ = 1 := by
    by_contra! h
    have lt : ‖L (e i)‖ < 1 := (pi_norm_lt_iff one_pos).mpr fun j =>
      lt_of_le_of_ne ((norm_le_pi_norm _ j).trans_eq (he i)) (h j)
    exact lt.ne (he i)
  choose σ hσ using hit
  have zero (i k) (h : k ≠ i) : L (e k) (σ i) = 0 := by
    have hb (s : ℂ) (hs : ‖s‖ = 1) : ‖L (e i) (σ i) + s * L (e k) (σ i)‖ ≤ 1 := by
      have hin : ‖e i + s • e k‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro j; by_cases hj : j = i
        · simp [e,hj,Pi.single_apply,h.symm]
        · by_cases hk : j = k <;> simp [e,Pi.single_apply,hj,hk,hs] <;> grind
      simpa using (norm_le_pi_norm (L (e i + s • e k)) (σ i)).trans
        ((hL _).trans_le hin)
    have h₁ : ‖L (e i) (σ i) + L (e k) (σ i)‖ ≤ 1 := by simpa using hb 1 (by simp)
    have h₂ : ‖L (e i) (σ i) - L (e k) (σ i)‖ ≤ 1 := by
      simpa [sub_eq_add_neg] using hb (-1) (by simp)
    have eq := parallelogram_law_with_norm ℂ (L (e i) (σ i)) (L (e k) (σ i))
    rw [hσ i] at eq
    apply norm_eq_zero.mp
    nlinarith [sq_le_sq₀ (norm_nonneg _) zero_le_one |>.mpr h₁,
      sq_le_sq₀ (norm_nonneg _) zero_le_one |>.mpr h₂]
  have hi : Injective σ := by
    intro i k eq
    by_contra h
    have h' := zero k i h
    rw [← eq] at h'
    simpa [h'] using hσ i
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi),
    fun i => L (e i) (σ i),hσ,fun i z => ?_⟩
  have h : z = ∑ k, z k • e k := by
    funext j; simp [e,Finset.sum_apply,Pi.single_apply]
  change L z (σ i) = _
  rw [congrArg L h,map_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro k _ hk; simp [zero i k hk]
  · simp

theorem exercise_1_5_3 (hf : p037_l14 (UnitPolydisc n) F) :
    ∃ (a : Space n) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), a ∈ UnitPolydisc n ∧
      ∀ z ∈ UnitPolydisc n, ∀ i, F z (σ i) =
        exp ((θ i : ℂ)*I) * ((z i-a i)/(1-conj (a i)*z i)) := by
  obtain ⟨G,hG⟩ := hf
  have h0 : (0 : Space n) ∈ UnitPolydisc n := mem_ball_self one_pos
  let a := G 0
  have ha : a ∈ UnitPolydisc n := hG.2.2.2.1 h0
  let T (z : Space n) : Space n := fun i => p039_l44 (a i) (z i)
  have h z (hz : z ∈ UnitPolydisc n) i := disc_shift (p013_l32.mp ha i) (p013_l32.mp hz i)
  have hm : MapsTo T (UnitPolydisc n) (UnitPolydisc n) :=
    fun _ hz => p013_l32.mpr fun i => (h _ hz i).2.1
  have hi : LeftInvOn T T (UnitPolydisc n) := fun _ hz => funext fun i => (h _ hz i).2.2
  have hd : DifferentiableOn ℂ T (UnitPolydisc n) := by
    apply differentiableOn_pi.mpr
    intro i
    simp only [T,p039_l44,div_eq_mul_inv]
    apply DifferentiableOn.mul
    · fun_prop
    apply DifferentiableOn.inv
    · fun_prop
    exact fun _ hz => (h _ hz i).1
  obtain ⟨hc,he⟩ := center isOpen_ball hG T hd hm hi (by simp [T,p039_l44,a]) h0
  obtain ⟨hu,hb⟩ := (p039_l08 n).2.2
  obtain ⟨L,hl,hL⟩ := linear_part hu hb (fun z => ‖z‖) norm_nonneg (fun c z => norm_smul c z)
    (fun _ => mem_ball_zero_iff) h0 hc he
  obtain ⟨σ,c,hc',eq⟩ := axes L hL
  refine ⟨a,fun i => arg (-c i),σ,ha,fun z hz i => ?_⟩
  have e := hl (hm hz)
  rw [comp_apply,hi hz] at e
  have arg_eq : exp (arg (-c i) * I) = -c i := by
    simpa [hc' i] using norm_mul_exp_arg_mul_I (-c i)
  rw [e,eq,arg_eq]; simp only [T,p039_l44,← neg_sub (a i) (z i),neg_div,neg_mul_neg]
abbrev PolydiscAutomorphisms := @exercise_1_5_3

private lemma pairing_sub (u v w : Space n) :
    p013_l41 (u-v) w = p013_l41 u w - p013_l41 v w := by
  simp [p013_l41,sub_mul,Finset.sum_sub_distrib]

private lemma pairing_scale (c : ℂ) (u v : Space n) :
    p013_l41 (c • u) v = c * p013_l41 u v := by
  simp [p013_l41,mul_assoc,Finset.mul_sum]

private lemma pairing_swap (u v : Space n) : p013_l41 v u = conj (p013_l41 u v) := by
  simp [p013_l41,mul_comm]

private lemma ball_shift (a : Space n) (ha : a ∈ UnitBall n) :
    DifferentiableOn ℂ (p039_l57 a) (UnitBall n) ∧
    MapsTo (p039_l57 a) (UnitBall n) (UnitBall n) ∧
    LeftInvOn (p039_l57 a) (p039_l57 a) (UnitBall n) ∧ p039_l57 a 0 = a := by
  let s := Real.sqrt (1 - p013_l45 a ^ 2)
  have pos (z : Space n) (hz : z ∈ UnitBall n) : 0 < 1 - p013_l45 z ^ 2 := by
    rw [mem_ball_euclid,mem_ball_zero_iff] at hz
    rw [← norm_euclid]
    nlinarith [norm_nonneg (euclid n z)]
  have hs : 0 < s := Real.sqrt_pos.mpr (pos _ ha)
  have hs₀ : (s:ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hr : (1:ℂ) + s ≠ 0 := by exact_mod_cast (show (1:ℝ) + s ≠ 0 by positivity)
  have hsq : p013_l41 a a = 1 - (s:ℂ)^2 := by
    rw [(p014_l08 _).1,← ofReal_pow,show s^2 = _ from Real.sq_sqrt (pos _ ha).le]
    simp
  -- The numerator is a − A z. A is self-adjoint, fixes a, and
  -- A² z = s² z + ⟨z,a⟩ a. This also handles a = 0.
  let A := fun z : Space n => (s:ℂ) • z + (p013_l41 z a / (1+s:ℂ)) • a
  let d := fun z => 1 - p013_l41 z a
  let N := fun z => a - A z
  have form (z) : p039_l57 a z = (d z)⁻¹ • N z := by
    change (d z)⁻¹ • (a - p039_l54 a z - s • (z - p039_l54 a z)) = _
    congr 1
    by_cases h : a = 0
    · funext i; simp [N,A,p039_l54,h,Complex.real_smul]
    have hn : p013_l41 a a ≠ 0 := by
      rw [(p014_l08 _).1,← norm_euclid]
      exact ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr ((euclid n).map_ne_zero_iff.mpr h)))
    rw [hsq] at hn
    funext i
    simp only [N,A,p039_l54,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Complex.real_smul,
      smul_eq_mul,hsq]
    field_simp; ring
  have pair (z w : Space n) : p013_l41 (A z) w =
      (s:ℂ) * p013_l41 z w + p013_l41 z a / (1+s:ℂ) * p013_l41 a w := by
    simp [A,p013_l41,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have fix (z) : p013_l41 (A z) a = p013_l41 z a := by
    rw [pair,hsq]; field_simp; ring
  have defect (z) : ‖d z‖^2 - p013_l45 (N z)^2 =
      (1 - p013_l45 a^2) * (1 - p013_l45 z^2) := by
    apply Complex.ofReal_injective
    simp only [ofReal_sub,ofReal_mul,ofReal_one,← (p014_l08 _).1,
      ← (Chapter00.p006_l28 _).1,N,d]
    rw [pairing_sub,pairing_swap (a - A z) a,pairing_swap (a - A z) (A z),
      pairing_sub,pairing_sub,fix]
    rw [pair z (A z),pairing_swap (A z) a,fix,pairing_swap (A z) z,pair z z,
      pairing_swap z a,hsq]
    simp only [map_sub,map_add,map_mul,map_div₀,map_one,map_pow,
      conj_ofReal,starRingEnd_self_apply]
    field_simp; ring
  have lt (z) (hz : z ∈ UnitBall n) : p013_l45 (N z) < ‖d z‖ := by
    nlinarith [norm_nonneg (d z),defect z,mul_pos (pos _ ha) (pos _ hz)]
  have hn (z) (hz : z ∈ UnitBall n) : d z ≠ 0 :=
    norm_pos_iff.mp (lt_of_le_of_lt (Real.sqrt_nonneg _) (lt z hz))
  refine ⟨?_,?_,?_,by simp [p039_l57,p039_l54,p013_l41]⟩
  · rw [funext form]
    have h : Differentiable ℂ (fun z => p013_l41 z a) := by unfold p013_l41; fun_prop
    have hN : Differentiable ℂ N := by unfold N A; fun_prop
    exact (((differentiableOn_const _).sub h.differentiableOn).inv hn).smul hN.differentiableOn
  · intro z hz
    rw [form,mem_ball_euclid,mem_ball_zero_iff,map_smul,norm_smul,norm_inv,norm_euclid,
      inv_mul_lt_iff₀ (norm_pos_iff.mpr (hn z hz)),mul_one]
    exact lt z hz
  · intro z hz
    have hdz := hn z hz
    have e : p013_l41 (N z) a = 1 - (s:ℂ)^2 - p013_l41 z a := by
      unfold N; rw [pairing_sub,fix,hsq]
    have hd : d ((d z)⁻¹ • N z) = (s:ℂ)^2 / d z := by
      change 1 - p013_l41 _ a = _
      rw [pairing_scale,e]
      unfold d at hdz ⊢; field_simp; ring
    rw [form,form,hd]
    change ((s:ℂ)^2 / d z)⁻¹ • (a - ((s:ℂ) • ((d z)⁻¹ • N z) +
      (p013_l41 ((d z)⁻¹ • N z) a / (1+s:ℂ)) • a)) = z
    rw [pairing_scale,e]
    funext i
    simp only [N,A,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    unfold d at hdz ⊢; field_simp; ring

theorem exercise_1_5_4 (hf : p037_l14 (UnitBall n) F) :
    ∃ (a : Space n) (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)),
      a ∈ UnitBall n ∧ ∀ z ∈ UnitBall n, euclid n (F z) = L (euclid n (p039_l57 a z)) := by
  obtain ⟨G,hG⟩ := hf
  have h0 : (0 : Space n) ∈ UnitBall n := mem_ball_euclid.mpr (by simp [mem_ball])
  have ha : G 0 ∈ UnitBall n := hG.2.2.2.1 h0
  obtain ⟨hd,hm,hi,he⟩ := ball_shift (G 0) ha
  have hu := (p039_l08 n).1
  obtain ⟨hc,hc'⟩ := center hu.1.1 hG _ hd hm hi he h0
  obtain ⟨L,hL,hn⟩ := linear_part hu (p039_l08 n).2.1 (fun z => ‖euclid n z‖)
    (fun _ => norm_nonneg _) (by intros; rw [map_smul,norm_smul])
    (fun _ => mem_ball_euclid.trans mem_ball_zero_iff) h0 hc hc'
  let P : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toLinearMap := (euclid n).toLinearMap.comp (L.toLinearMap.comp (euclid n).symm.toLinearMap)
      norm_map' := fun x => by simpa using hn ((euclid n).symm x) }
  have hs : Surjective P := LinearMap.surjective_of_injective (f := P.toLinearMap) P.injective
  refine ⟨_,LinearIsometryEquiv.ofSurjective P hs,ha,fun z hz => ?_⟩
  have e := hL (hm hz)
  rw [comp_apply,hi hz] at e
  change _ = P _
  simp [P,e]
abbrev BallAutomorphisms := @exercise_1_5_4

-- A group-theoretic distinction, with equality taken on the domain:
-- every element of order dividing two is a square.
def involutionsHaveRoots (U : Set (Space n)) :=
  ∀ J, p037_l14 U J → LeftInvOn J J U → ∃ T, p037_l14 U T ∧ EqOn (T ∘ T) J U

private lemma pull_root {V : Set (Space n)} {J : Space n → Space n}
    (hu : IsOpen U) (hv : IsOpen V) (h : definition_1_4_1 U V F G)
    (hj : p037_l14 U J) (hi : LeftInvOn J J U)
    (root : p037_l14 V (F ∘ J ∘ G) → LeftInvOn (F ∘ J ∘ G) (F ∘ J ∘ G) V →
      ∃ T, p037_l14 V T ∧ EqOn (T ∘ T) (F ∘ J ∘ G) V) :
    ∃ T, p037_l14 U T ∧ EqOn (T ∘ T) J U := by
  obtain ⟨hf,hg,mf,mg,lf,lg⟩ := h
  obtain ⟨_,hJ,_,mJ,_⟩ := hj
  have hc := theorem_1_3_5 hv hu (theorem_1_3_5 hv hu hg hJ mg) hf (mJ.comp mg)
  have mc := mf.comp (mJ.comp mg)
  have ic : LeftInvOn (F ∘ J ∘ G) (F ∘ J ∘ G) V := fun x hx => by
    simp [lf (mJ (mg hx)),hi (mg hx),lg hx]
  obtain ⟨T,⟨S,hT,hS,mT,mS,lT,lS⟩,e⟩ := root ⟨_,hc,hc,mc,mc,ic,ic⟩ ic
  refine ⟨G ∘ T ∘ F,⟨G ∘ S ∘ F,?_,?_,mg.comp (mT.comp mf),mg.comp (mS.comp mf),?_,?_⟩,?_⟩
  · exact theorem_1_3_5 hu hv (theorem_1_3_5 hu hv hf hT mf) hg (mT.comp mf)
  · exact theorem_1_3_5 hu hv (theorem_1_3_5 hu hv hf hS mf) hg (mS.comp mf)
  · intro x hx; simp [lg (mT (mf hx)),lT (mf hx),lf hx]
  · intro x hx; simp [lg (mS (mf hx)),lS (mf hx),lf hx]
  · intro x hx
    have hs : T (T (F x)) = F (J x) := by simpa [lf hx] using e (mf hx)
    simp [lg (mT (mf hx)),hs,lf (mJ hx)]

private lemma fixed_involution {J : Space n → Space n} (hj : p037_l14 (UnitBall n) J)
    (hi : LeftInvOn J J (UnitBall n)) : ∃ x ∈ UnitBall n, J x = x := by
  obtain ⟨a,L,ha,h⟩ := exercise_1_5_4 hj
  have h₀ : (0 : Space n) ∈ UnitBall n := mem_ball_euclid.mpr (by simp [mem_ball])
  obtain ⟨_,_,hinv,hzero⟩ := ball_shift a ha
  have hz : p039_l57 a a = 0 := by simpa [hzero] using hinv h₀
  have hja : J a = 0 := (euclid n).injective (by rw [h a ha,hz]; simp)
  have hja' : J 0 = a := by simpa [hja] using hi ha
  have hL : L (euclid n a) = euclid n a := by simpa [hja',hzero] using (h 0 h₀).symm
  by_cases e : a = 0
  · exact ⟨0,h₀,hja'.trans e⟩
  let s := Real.sqrt (1 - p013_l45 a ^ 2)
  let t := (1 + s)⁻¹
  have ha' := mem_ball_zero_iff.mp (mem_ball_euclid.mp ha)
  have hs : 0 < 1 - p013_l45 a ^ 2 := by
    rw [← norm_euclid]; nlinarith [norm_nonneg (euclid n a)]
  have hs' : 0 < s := Real.sqrt_pos.mpr hs
  have ht : 0 < t := by unfold t; positivity
  have hx : (t:ℂ) • a ∈ UnitBall n := by
    rw [mem_ball_euclid,mem_ball_zero_iff,map_smul,norm_smul,norm_real,Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
      (by linarith : 1 ≤ 1+s))).trans_lt ha'
  have hp : p013_l41 a a ≠ 0 := by
    rw [(p014_l08 a).1,← norm_euclid]
    exact ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr ((euclid n).map_ne_zero_iff.mpr e)))
  have proj : p039_l54 a ((t:ℂ) • a) = (t:ℂ) • a := by
    rw [p039_l54,pairing_scale,mul_div_cancel_right₀ _ hp]
  have hd : 1 - p013_l41 ((t:ℂ) • a) a = (s:ℂ) := by
    have hsq : s^2 = 1 - p013_l45 a^2 := Real.sq_sqrt hs.le
    rw [pairing_scale,(p014_l08 a).1,← ofReal_mul,← ofReal_one,← ofReal_sub]
    apply congrArg Complex.ofReal
    unfold t; field_simp; nlinarith
  have fix : p039_l57 a ((t:ℂ) • a) = (t:ℂ) • a := by
    simp only [p039_l57,proj,hd,sub_self,smul_zero,sub_zero]
    have he : (s:ℂ)⁻¹ * (1-(t:ℂ)) = (t:ℂ) := by
      have hn := ofReal_ne_zero.mpr hs'.ne'
      have hn' := ofReal_ne_zero.mpr (show 1+s ≠ 0 by positivity)
      unfold t; push_cast at hn' ⊢; field_simp; ring
    rw [show a - (t:ℂ) • a = (1-(t:ℂ)) • a by
      rw [sub_smul,one_smul],smul_smul,he]
  refine ⟨_,hx,(euclid n).injective ?_⟩
  rw [h _ hx,fix,map_smul,map_smul,hL]

private lemma root_at_zero {J : Space n → Space n} (hj : p037_l14 (UnitBall n) J)
    (hi : LeftInvOn J J (UnitBall n)) (h0 : J 0 = 0) :
    ∃ T, p037_l14 (UnitBall n) T ∧ EqOn (T ∘ T) J (UnitBall n) := by
  obtain ⟨G,hG⟩ := hj
  have hu := (p039_l08 n).1
  have hz : (0 : Space n) ∈ UnitBall n := mem_ball_euclid.mpr (by simp [mem_ball])
  obtain ⟨L,hL,hn⟩ := linear_part hu (p039_l08 n).2.1 (fun z => ‖euclid n z‖)
    (fun _ => norm_nonneg _) (by intros; rw [map_smul,norm_smul])
    (fun _ => mem_ball_euclid.trans mem_ball_zero_iff) hz hG h0
  have mL : MapsTo L (UnitBall n) (UnitBall n) :=
    fun _ hx => hL hx ▸ hG.2.2.1 hx
  have e (x) (hx : x ∈ UnitBall n) : L (L x) = x := by
    rw [← hL (mL hx),← hL hx,hi hx]
  let T (x : Space n) := ((1+I)/2) • x + ((1-I)/2) • L x
  have commute (x) : L (T x) = T (L x) := by simp [T]
  have square (x) (hx : x ∈ UnitBall n) : T (T x) = L x := by
    change ((1+I)/2) • T x + ((1-I)/2) • L (T x) = L x
    rw [commute]
    funext i
    simp only [T,e x hx,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination (x i - L x i) / 2 * Complex.I_sq
  have mT : MapsTo T (UnitBall n) (UnitBall n) := by
    intro x hx
    have plus : T x + T (L x) = x + L x := by
      funext i; simp only [T,e x hx,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    have minus : T x - T (L x) = I • (x - L x) := by
      funext i; simp only [T,e x hx,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
    have law (v w : Space n) := parallelogram_law_with_norm ℂ (euclid n v) (euclid n w)
    have h := law (T x) (T (L x))
    rw [← map_add,← map_sub,plus,minus,map_smul,norm_smul,norm_I,one_mul,
      ← commute,hn,map_add,map_sub] at h
    have h' := law x (L x)
    rw [hn] at h'
    rw [mem_ball_euclid,mem_ball_zero_iff] at hx ⊢
    nlinarith [norm_nonneg (euclid n x)]
  have hT := (map_iff hu.1.1).mpr (show DifferentiableOn ℂ T (UnitBall n) by unfold T; fun_prop)
  have inv : LeftInvOn (L ∘ T) T (UnitBall n) :=
    fun x hx => by rw [comp_apply,square x hx,e x hx]
  have inv' : LeftInvOn T (L ∘ T) (UnitBall n) :=
    fun x hx => by rw [comp_apply,← commute,square x hx,e x hx]
  refine ⟨T,⟨L ∘ T,hT,(map_iff hu.1.1).mpr (by unfold T; fun_prop),mT,mL.comp mT,
    inv,inv'⟩,fun x hx => (square x hx).trans (hL hx).symm⟩

private lemma ball_roots (n : ℕ) : involutionsHaveRoots (UnitBall n) := by
  intro J hj hi
  obtain ⟨a,ha,he⟩ := fixed_involution hj hi
  obtain ⟨hd,hm,hT,h₀⟩ := ball_shift a ha
  have ho := (p039_l08 n).1.1.1
  have h := (map_iff ho).mpr hd
  apply pull_root ho ho ⟨h,h,hm,hm,hT,hT⟩ hj hi
  intro hc ic
  apply root_at_zero hc ic
  simpa [h₀,he] using hT (mem_ball_euclid.mpr (by simp [mem_ball]) : (0 : Space n) ∈ UnitBall n)

private lemma no_polydisc_roots (hn : 2 ≤ n) : ¬ involutionsHaveRoots (UnitPolydisc n) := by
  intro roots
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let τ := Equiv.swap i j
  let J (z : Space n) := z ∘ τ
  have hm : MapsTo J (UnitPolydisc n) (UnitPolydisc n) :=
    fun _ hx => p013_l32.mpr fun k => p013_l32.mp hx (τ k)
  have hi : LeftInvOn J J (UnitPolydisc n) := fun _ _ => by funext k; simp [J,τ]
  have hd := (map_iff (show IsOpen (UnitPolydisc n) from isOpen_ball)).mpr
    (show DifferentiableOn ℂ J (UnitPolydisc n) by unfold J; apply differentiableOn_pi.mpr; intro; fun_prop)
  obtain ⟨T,hT,e⟩ := roots J ⟨J,hd,hd,hm,hm,hi,hi⟩ hi
  obtain ⟨a,θ,σ,_,h⟩ := exercise_1_5_3 hT
  obtain ⟨_,_,_,mT,_⟩ := hT
  have eq : σ * σ = τ := by
    apply Equiv.ext; intro k
    by_contra hne
    let w : Space n := Pi.single (τ (σ (σ k))) (1/2)
    have hw : w ∈ UnitPolydisc n := p013_l32.mpr fun l => by
      by_cases e : l = τ (σ (σ k)) <;> norm_num [w,Pi.single_apply,e]
    have h0 : (0 : Space n) ∈ UnitPolydisc n := mem_ball_self one_pos
    have hk : k ≠ τ (σ (σ k)) := by
      intro e
      apply hne
      simpa [τ] using (congrArg τ e).symm
    have diff : T (T w) (σ (σ k)) = T (T 0) (σ (σ k)) := by
      rw [h _ (mT hw),h _ (mT h0),h _ hw,h _ h0]
      simp [w,Pi.single_apply,hk]
    change (T ∘ T) w _ = (T ∘ T) 0 _ at diff
    rw [e hw,e h0] at diff
    norm_num [J,w] at diff
  have hs := congrArg Equiv.Perm.sign eq
  rw [Equiv.Perm.sign_mul,Int.units_mul_self,Equiv.Perm.sign_swap hij] at hs
  have := congrArg Units.val hs
  norm_num at this

theorem exercise_1_5_5 (hn : 2 ≤ n) :
    involutionsHaveRoots (UnitBall n) ∧ ¬ involutionsHaveRoots (UnitPolydisc n) ∧
    ¬ p032_l27 (UnitPolydisc n) (UnitBall n) := by
  refine ⟨ball_roots n,no_polydisc_roots hn,?_⟩
  rintro ⟨hu,hv,F,G,h⟩
  exact no_polydisc_roots hn fun _ hj hi => pull_root hu.1 hv.1 h hj hi (ball_roots n _)
abbrev InvolutionsDistinguishAutomorphismGroups := @exercise_1_5_5

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01

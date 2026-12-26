import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Montel
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Inverses
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IsLUB

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter05
open scoped Topology
variable {U : Set ℂ} {p : ℂ} {f : ℂ → ℂ} {S : Set (ℂ → ℂ)} {c : ℝ}

def IntoDisc (U : Set ℂ) := {f | Holomorphic f U ∧ MapsTo f U disc}
def slopes (S : Set (ℂ → ℂ)) (p : ℂ) := (fun f => ‖deriv f p‖) '' S

lemma discDomain : PlaneDomain disc := by
  rw [unitDisc]
  exact ⟨isOpen_ball,⟨⟨0,mem_ball_self one_pos⟩,isPreconnected_ball⟩⟩

lemma discFamily (o : IsOpen U) : NormalFamily (IntoDisc U) U :=
  boundedNormal o (fun _ h => h.1) (M := 1) (fun _ h _ hz =>
    (show ‖_‖ < 1 from h.2 hz).le)

lemma slopeApprox {v : ℝ} (o : IsOpen U) (hp : p ∈ U) (i : S ⊆ IntoDisc U)
    {u : ℕ → ℝ} (m : ∀ n, u n ∈ slopes S p) (t : Tendsto u atTop (𝓝 v)) :
    ∃ F : ℕ → ℂ → ℂ, (∀ n, F n ∈ S) ∧ ∃ g, CompactLimit F g U ∧ Holomorphic g U ∧
      (∀ z ∈ U, ‖g z‖ ≤ 1) ∧ ‖deriv g p‖ = v := by
  choose G b e using m
  obtain ⟨σ,s,g,l⟩ := (discFamily o).2.2 G (fun n => i (b n))
  have d : ∀ n, Holomorphic ((G ∘ σ) n) U := fun n => (i (b (σ n))).1
  refine ⟨G ∘ σ,fun n => b (σ n),g,l,limitHolo o d l,fun z hz =>
    le_of_tendsto (pointLimit l hz).norm (Eventually.of_forall fun n =>
      (show ‖G (σ n) z‖ < 1 from (i (b (σ n))).2 hz).le),?_⟩
  exact tendsto_nhds_unique (pointLimit (derivativeLimit o d l) hp).norm
    ((t.comp s.tendsto_atTop).congr' (Eventually.of_forall fun n => (e (σ n)).symm))

lemma strictRange (u : PlaneDomain U) (d : Holomorphic f U) (m : ∀ z ∈ U, ‖f z‖ ≤ 1)
    (v : ¬∃ a, ‖a‖ = 1 ∧ ∀ z ∈ U, f z = a) : MapsTo f U disc := by
  intro z hz
  apply lt_of_le_of_ne (m z hz)
  intro e
  exact v ⟨f z,e,theorem_3_3_6 u.1 u.2.isPreconnected ((p027_l15 u.1).mp d) hz
    ((u.1.eventually_mem hz).mono fun w hw => (m w hw).trans e.ge)⟩

lemma notConstant (o : IsOpen U) (hp : p ∈ U) (v : deriv f p ≠ 0) :
    ¬∃ a, ∀ z ∈ U, f z = a := by
  rintro ⟨a,k⟩
  exact v ((hasDerivAt_const p a).congr_of_eventuallyEq
    ((o.eventually_mem hp).mono k)).deriv

def p155_l25 (c : ℝ) : Set (ℂ → ℂ) :=
  {f ∈ IntoDisc disc | f 0 = 0 ∧ f (1/2) = c}
abbrev InterpolationClass := p155_l25

private lemma half : (1/2 : ℂ) ∈ disc := by simp [disc,norm_div]; norm_num

theorem exercise_6_2_6_a (h : 0 ≤ c) :
    (InterpolationClass c).Nonempty ↔ c ≤ 1/2 := by
  constructor
  · rintro ⟨f,⟨d,m⟩,e,v⟩
    have b := (lemma_3_5_1 d m e).1 _ half
    rw [v] at b
    simpa [Complex.norm_real,norm_div,Real.norm_of_nonneg h,abs_of_nonneg h] using b
  intro b
  refine ⟨fun z => 2*(c:ℂ)*z,⟨fun z _ => by fun_prop,fun z hz => ?_⟩,by simp,by ring⟩
  change ‖2*(c:ℂ)*z‖ < 1
  rw [norm_mul,norm_mul,norm_real,Real.norm_of_nonneg h,norm_ofNat]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) (by linarith)) hz
abbrev InterpolationFeasible := @exercise_6_2_6_a

def p155_l30 (c : ℝ) := sInf (slopes (InterpolationClass c) 0)
abbrev LeastSlope := p155_l30

theorem exercise_6_2_6_b (h : c ∈ Icc (0:ℝ) (1/2)) :
    ∃ f ∈ InterpolationClass c, ‖deriv f 0‖ = LeastSlope c ∧
      ∀ g ∈ InterpolationClass c, ‖deriv f 0‖ ≤ ‖deriv g 0‖ := by
  have n := ((exercise_6_2_6_a h.1).mpr h.2).image (fun f => ‖deriv f 0‖)
  have b : BddBelow (slopes (InterpolationClass c) 0) := by
    refine ⟨0,?_⟩; rintro _ ⟨f,_,rfl⟩; exact norm_nonneg _
  obtain ⟨u,_,l,m⟩ := exists_seq_tendsto_sInf n b
  obtain ⟨F,k,f,t,d,w,e⟩ := slopeApprox discOpen zeroDisc
    (show InterpolationClass c ⊆ IntoDisc disc from fun _ hx => hx.1) m l
  have z : f 0 = 0 := tendsto_nhds_unique (pointLimit t zeroDisc)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (k i).2.1.symm))
  refine ⟨f,⟨⟨d,strictRange discDomain d w ?_⟩,z,?_⟩,e,fun g hg =>
    e.le.trans (csInf_le b (mem_image_of_mem _ hg))⟩
  · rintro ⟨a,r,v⟩
    rw [← v 0 zeroDisc,z,norm_zero] at r
    exact zero_ne_one r
  exact tendsto_nhds_unique (pointLimit t half)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (k i).2.2.symm))
abbrev InterpolationAttainsMinimum := @exercise_6_2_6_b

theorem exercise_6_2_6_c_feasible (h : c ∈ Icc (0:ℝ) (1/2)) :
    (0 < LeastSlope c ↔ 1/4 < c) ∧ (LeastSlope c = 0 ↔ c ≤ 1/4) := by
  obtain ⟨f,⟨⟨d,m⟩,z,v⟩,e,b⟩ := exercise_6_2_6_b h
  have eq : LeastSlope c = 0 ↔ c ≤ 1/4 := by
    constructor
    · intro q
      obtain ⟨a,y,k⟩ := p087_l03 d m z
      have u : dslope f 0 0 = 0 := y.trans (norm_eq_zero.mp (e.trans q))
      have j : MapsTo (dslope f 0) disc disc := by
        apply strictRange discDomain a (fun x hx => (k x hx).2)
        rintro ⟨w,r,t⟩
        rw [← t _ zeroDisc,u,norm_zero] at r; exact zero_ne_one r
      have r := (lemma_3_5_1 a j u).1 _ half
      have l := congrArg norm (v.symm.trans (k _ half).1)
      norm_num [norm_mul,norm_div,Real.norm_of_nonneg h.1] at l r
      linarith
    intro q
    let g := fun z : ℂ => 4*(c:ℂ)*z^2
    have g₀ : g ∈ InterpolationClass c := by
      refine ⟨⟨fun z _ => by unfold g; fun_prop,fun z hz => ?_⟩,by simp [g],by unfold g; ring⟩
      change ‖4*(c:ℂ)*z^2‖ < 1
      rw [norm_mul,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg h.1,norm_ofNat]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (sq_nonneg _) (by linarith))
        (pow_lt_one₀ (norm_nonneg _) hz (by decide))
    have l := b g g₀
    have j : deriv g 0 = 0 := by
      simpa [g] using ((hasDerivAt_pow 2 (0:ℂ)).const_mul (4*(c:ℂ))).deriv
    rw [j,norm_zero] at l
    exact e.symm.trans (le_antisymm l (norm_nonneg _))
  exact ⟨by rw [← not_le (a := c),← eq,← e]; exact norm_pos_iff.trans norm_ne_zero_iff.symm,eq⟩
abbrev QuarterThreshold := @exercise_6_2_6_c_feasible

theorem exercise_6_2_6_c_counterexample :
    InterpolationClass (3/4) = ∅ ∧ LeastSlope (3/4) = 0 := by
  have a : InterpolationClass (3/4) = ∅ :=
    not_nonempty_iff_eq_empty.mp (by rw [exercise_6_2_6_a (by norm_num)]; norm_num)
  exact ⟨a,by simp [LeastSlope,p155_l30,slopes,a]⟩
abbrev EmptySlopeSet := exercise_6_2_6_c_counterexample

lemma slopeUpper (o : IsOpen U) (hp : p ∈ U) (i : S ⊆ IntoDisc U) :
    BddAbove (slopes S p) := by
  obtain ⟨M,_,b⟩ := p154_l22 (exercise_6_2_1 (exercise_6_2_4 (discFamily o))) hp
  refine ⟨M,?_⟩
  rintro _ ⟨f,m,rfl⟩
  exact b _ (mem_image_of_mem _ (i m))

lemma maximalSequence (u : PlaneDomain U) (hp : p ∈ U) (i : S ⊆ IntoDisc U)
    (w : ∃ f ∈ S, deriv f p ≠ 0) :
    ∃ F : ℕ → ℂ → ℂ, (∀ n, F n ∈ S) ∧ ∃ g, CompactLimit F g U ∧
      g ∈ IntoDisc U ∧ deriv g p ≠ 0 ∧ ‖deriv g p‖ = sSup (slopes S p) ∧
      ∀ f ∈ S, ‖deriv f p‖ ≤ ‖deriv g p‖ := by
  obtain ⟨f,hf,v⟩ := w
  have b := slopeUpper u.1 hp i
  obtain ⟨r,_,t,m⟩ := exists_seq_tendsto_sSup
    (show (slopes S p).Nonempty from ⟨_,mem_image_of_mem _ hf⟩) b
  obtain ⟨F,a,g,l,d,y,e⟩ := slopeApprox u.1 hp i m t
  have k : ∀ f ∈ S, ‖deriv f p‖ ≤ ‖deriv g p‖ :=
    fun _ h => (le_csSup b (mem_image_of_mem _ h)).trans e.ge
  have j := norm_pos_iff.mp ((norm_pos_iff.mpr v).trans_le (k f hf))
  exact ⟨F,a,g,l,⟨d,strictRange u d y fun ⟨c,_,r⟩ =>
    notConstant u.1 hp j ⟨c,r⟩⟩,j,e,k⟩

private lemma boundedSlopeWitness (u : PlaneDomain U) (hp : p ∈ U)
    (d : Holomorphic f U) {M : ℝ} (b : ∀ z ∈ U, ‖f z‖ ≤ M)
    (v : ¬∃ a, ∀ z ∈ U, f z = a) : ∃ g ∈ IntoDisc U, deriv g p ≠ 0 := by
  let h := fun z => f z-f p
  have D : Holomorphic h U := fun z hz => (d z hz).sub_const _
  have n : ¬ h =ᶠ[𝓝 p] 0 := fun e => v ⟨f p,propagate u.1 u.2.isPreconnected
    ((p027_l15 u.1).mp d) hp (e.mono fun _ hx => sub_eq_zero.mp hx)⟩
  obtain ⟨k,g,t,dg,w,r⟩ := globalFactor u.1 D hp (sub_self _) n
  let G := fun z => (z-p)*g z
  have dG : Holomorphic G U := fun z hz => (differentiableAt_fun_id.sub_const _).mul (dg z hz)
  obtain ⟨δ,y,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (u.1.mem_nhds hp)
  obtain ⟨A,a⟩ := (isCompact_closedBall ..).exists_bound_of_continuousOn
    ((proposition_2_1_3 dG).mono s)
  let B := (M+M)/δ^(k-1)
  let L := |A|+|B|+1
  have l : 0 < L := by unfold L; positivity
  have L₀ : (L:ℂ) ≠ 0 := by exact_mod_cast l.ne'
  refine ⟨fun z => G z/L,⟨fun z hz => (dG z hz).div_const _,fun z hz => ?_⟩,?_⟩
  · change ‖G z/L‖ < 1
    rw [norm_div,norm_real,Real.norm_of_nonneg l.le,div_lt_one l]
    by_cases j : z ∈ closedBall p δ
    · unfold L; linarith [a z j,le_abs_self A,abs_nonneg B]
    have q : δ ≤ ‖z-p‖ := le_of_not_ge fun e => j (mem_closedBall_iff_norm.mpr e)
    have eq : (z-p)^(k-1)*G z = h z := by
      rw [r z hz,show G z = (z-p)*g z from rfl,← mul_assoc,← pow_succ,Nat.sub_add_cancel t]
    have m : ‖G z‖ ≤ B := by
      apply (le_div_iff₀ (by positivity : 0 < δ^(k-1))).mpr
      rw [mul_comm]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ y.le q _) (norm_nonneg _)).trans ?_
      rw [← norm_pow,← norm_mul,eq]
      exact (norm_sub_le _ _).trans (add_le_add (b z hz) (b p hp))
    unfold L; linarith [le_abs_self B,abs_nonneg A]
  have e := (((hasDerivAt_id' p).sub_const p).mul (dg p hp).hasDerivAt).div_const (L:ℂ)
  rw [show deriv (fun z => G z/(L:ℂ)) p = g p/L by simpa [G] using e.deriv]
  exact div_ne_zero w L₀

theorem exercise_6_2_7_a (u : PlaneDomain U) (hp : p ∈ U)
    (d : Holomorphic f U) {M : ℝ} (b : ∀ z ∈ U, ‖f z‖ ≤ M)
    (v : ¬∃ a, ∀ z ∈ U, f z = a) :
    ∃ g ∈ IntoDisc U, deriv g p ≠ 0 ∧ ∀ h ∈ IntoDisc U, ‖deriv h p‖ ≤ ‖deriv g p‖ := by
  obtain ⟨_,_,g,_,i,j,_,k⟩ := maximalSequence u hp (Subset.refl (IntoDisc U))
    (boundedSlopeWitness u hp d b v)
  exact ⟨g,i,j,k⟩
abbrev ExtremalDiscDerivative := @exercise_6_2_7_a

theorem exercise_6_2_7_b (hp : p ∈ U) (i : f ∈ IntoDisc U) (j : deriv f p ≠ 0)
    (k : ∀ h ∈ IntoDisc U, ‖deriv h p‖ ≤ ‖deriv f p‖) : f p = 0 := by
  have a := i.2 hp
  have u := (exercise_3_5_4_iii a).1
  have l := k (Shift (f p) ∘ f) ⟨fun z hz => (u.2.1 _ (i.2 hz)).comp z
    (i.1 z hz),u.1.mapsTo.comp i.2⟩
  have r : 0 < 1-‖f p‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) a (by decide))
  rw [deriv_comp p (u.2.1 _ a) (i.1 p hp),(exercise_3_5_4_i a).2.2.2,norm_mul,
    norm_div,norm_one,← ofReal_pow,← ofReal_one,← ofReal_sub,norm_real,Real.norm_of_nonneg r.le,
    one_div,inv_mul_le_iff₀ r] at l
  by_contra n
  nlinarith [mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr n)) (norm_pos_iff.mpr j)]
abbrev MaximalSlopeCentersImage := @exercise_6_2_7_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06

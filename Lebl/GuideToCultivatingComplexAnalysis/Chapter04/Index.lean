import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Following

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Filter Set Metric Bornology Chapter01 Chapter02 Chapter03
open scoped Real
open scoped Topology
variable {U S K : Set ℂ} {A B : List (ℤ × Track U)} {z p q : ℂ} {r R : ℝ}

lemma alongDiff {f g : ℂ → ℂ} (c : ContinuousOn f (trace A)) (d : ContinuousOn g (trace A)) :
    Along A (fun w => f w - g w) = Along A f - Along A g := by
  obtain ⟨F,C,e⟩ := p059_l15 _ (traceCompact A).isClosed c
  obtain ⟨G,D,j⟩ := p059_l15 _ (traceCompact A).isClosed d
  rw [← alongCongr (A := A) (g := fun w => F w-G w) (f := fun w => f w-g w)
    (fun w hw => by dsimp only; rw [e hw,j hw]),alongSub A C.continuousOn D.continuousOn,
    alongCongr e, alongCongr j]

lemma alongMultiple (A : List (ℤ × Track U)) (a : ℂ) (f : ℂ → ℂ) :
    Along A (fun z => a*f z) = a * Along A f := by
  induction A with
  | nil => simp [p058_l113]
  | cons w A ih =>
    simp only [Along,p058_l90,List.map_cons,List.sum_cons,Track.run,Line,definition_3_1_3,
      mul_assoc,intervalIntegral.integral_const_mul] at ih ⊢
    rw [ih]; ring

def CauchySum (A : List (ℤ × Track U)) (f : ℂ → ℂ) (z : ℂ) :=
  Along A (fun w => f w / (w-z))

lemma sumHolo {f : ℂ → ℂ} (c : ContinuousOn f (trace A)) :
    Holomorphic (CauchySum A f) (trace A)ᶜ := by
  refine corollary_3_4_2 (Ψ := fun z w => f w / (w-z)) (traceCompact A).isClosed.isOpen_compl A
    ((c.comp continuousOn_snd (fun _ h => h.2)).div
      (continuousOn_snd.sub continuousOn_fst) (fun _ h => sub_ne_zero.mpr
        (ne_of_mem_of_not_mem h.2 h.1))) ?_
  exact fun w hw z hz => (differentiableAt_const _).div
    ((differentiableAt_const _).sub differentiableAt_id) (sub_ne_zero.mpr
      (ne_of_mem_of_not_mem hw hz))

theorem p095_l79 (A : List (ℤ × Track U)) :
    ContinuousOn (Winding A) (trace A)ᶜ := by
  have h := sumHolo (A := A) (f := fun _ => 1) continuousOn_const
  intro z hz
  apply ContinuousAt.continuousWithinAt
  unfold Winding definition_4_1_1
  simpa [Pi.mul_def,CauchySum,show (fun p => poleAt p) = (fun p w => (w-p)⁻¹) from rfl,one_div] using!
    (continuousAt_const (y := τ⁻¹)).mul (h z hz).continuousAt
abbrev IndexContinuousOffTrace := @p095_l79

lemma normTau : ‖τ‖ = 2*π := by simp [τ,norm_mul,Real.pi_pos.le]

theorem p096_l03 (d : ℝ) (hd : 0 < d) (m : ∀ w ∈ trace A, d ≤ ‖w-p‖)
    (l : ‖p-q‖ < d/2) :
    ‖Winding A p - Winding A q‖ ≤ weight A (fun _ => 1) / (π*d^2) * ‖p-q‖ := by
  have k (w) (hw : w ∈ trace A) : d/2 ≤ ‖w-q‖ := by
    have j := norm_sub_le_norm_sub_add_norm_sub w q p
    rw [norm_sub_rev q p] at j
    linarith [m w hw]
  have N : p ∉ trace A := fun h => by simpa using hd.trans_le (m p h)
  have M : q ∉ trace A := fun h => by simpa using (half_pos hd).trans_le (k q h)
  have c := poleContinuous N
  have b := poleContinuous M
  have h := (proposition_3_1_14 (A := A) (c.sub b)).2 (‖p-q‖/(d*(d/2))) (by
    intro w hw
    have i := norm_pos_iff.mp (hd.trans_le (m w hw))
    have j := norm_pos_iff.mp ((half_pos hd).trans_le (k w hw))
    simp only [Pi.sub_apply]
    rw [show poleAt p w - poleAt q w = (p-q)/((w-p)*(w-q)) by
      unfold poleAt; field_simp; ring,norm_div,norm_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (mul_le_mul (m w hw) (k w hw) (by positivity) (norm_nonneg _)))
  simp only [Pi.sub_def] at h
  rw [alongDiff c b] at h
  unfold Winding definition_4_1_1
  rw [← mul_sub,norm_mul,norm_inv,normTau]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2*π)⁻¹)).trans_eq (by
    field_simp)
abbrev LocalIndexEstimate := @p096_l03

theorem p096_l44 (d : ℝ) (hd : 0 < d) (m : ∀ w ∈ trace A, d ≤ ‖w-p‖) :
    ‖Winding A p‖ ≤ weight A (fun _ => 1)/(2*π*d) := by
  have N : p ∉ trace A := fun h => by simpa using hd.trans_le (m p h)
  have l := (proposition_3_1_14 (A := A) (poleContinuous N)).2 d⁻¹
    (fun w hw => by
      rw [poleAt,norm_inv,← one_div,← one_div d]
      exact one_div_le_one_div_of_le hd (m w hw))
  rw [Winding,definition_4_1_1,norm_mul,norm_inv,normTau]
  exact (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (2*π)⁻¹)).trans_eq (by ring)
abbrev FarIndexEstimate := @p096_l44

lemma largePoint {S : Set ℂ} (h : ¬ IsBounded S) (d : ℝ) : ∃ x ∈ S, d < ‖x‖ := by
  by_contra! k
  exact h (isBounded_iff_forall_norm_le.mpr ⟨d,k⟩)

lemma indexConstant (h : Cycle A) (s : IsPreconnected S) (sub : S ⊆ (trace A)ᶜ)
    (x : p ∈ S) (y : q ∈ S) : Winding A p = Winding A q :=
  countableConstant s ((p095_l79 A).mono sub) (countable_range (fun k : ℤ => (k:ℂ)))
    (fun _ j => by obtain ⟨k,e⟩ := proposition_4_1_2 h (sub j); exact ⟨k,e.symm⟩) x y

lemma vanishesFar (h : Cycle A) : ∀ᶠ z in cobounded ℂ, z ∉ trace A ∧ Winding A z = 0 := by
  obtain ⟨R,k⟩ := isBounded_iff_forall_norm_le.mp (traceCompact A).isBounded
  let d := |weight A (fun _ => 1)| + 1
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (R+d))] with z hz
  have m (w) (hw : w ∈ trace A) : d ≤ ‖w-z‖ := by
    rw [norm_sub_rev]; linarith [norm_sub_norm_le z w,k w hw]
  have N : z ∉ trace A := fun j => by simpa using hd.trans_le (m z j)
  refine ⟨N,?_⟩
  have v := p096_l44 d hd m
  have u : ‖Winding A z‖ < 1 := v.trans_lt ((div_lt_one (by positivity)).mpr (by
    have b : weight A (fun _ => 1) < d := by unfold d; linarith [le_abs_self (weight A (fun _ => 1))]
    nlinarith [Real.pi_gt_three]))
  obtain ⟨i,e⟩ := proposition_4_1_2 h N
  rw [e,Complex.norm_intCast] at u
  have t : |i| < (1:ℤ) := by exact_mod_cast u
  rw [e,show i = 0 by have := abs_lt.mp t; omega,Int.cast_zero]

theorem proposition_4_1_3 (h : Cycle A) (n : p ∉ trace A) :
    (∀ z ∈ connectedComponentIn (trace A)ᶜ p, Winding A z = Winding A p) ∧
    (¬ IsBounded (connectedComponentIn (trace A)ᶜ p) → Winding A p = 0) := by
  have e (z) (hz : z ∈ connectedComponentIn (trace A)ᶜ p) :=
    indexConstant h isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hz
      (mem_connectedComponentIn n)
  refine ⟨e, fun b => ?_⟩
  by_contra j
  apply b
  exact (vanishesFar h).mono fun z hz hm => j ((e z hm).symm.trans hz.2)
abbrev IndexOnComponents := @proposition_4_1_3

lemma outerConnected (p : ℂ) (hr : 0 ≤ r) : IsPreconnected (closedBall p r)ᶜ := by
  let g := fun q : ℝ × ℝ => p + polar q.1 q.2
  have e : (closedBall p r)ᶜ = g '' (Ioi r ×ˢ univ) := by
    ext z
    simp only [mem_compl_iff,mem_closedBall,dist_eq_norm,not_le]
    constructor
    · intro h
      exact ⟨(‖z-p‖,(z-p).arg),⟨h,trivial⟩,by simp [g,(p015_l36 _).1]⟩
    · rintro ⟨⟨s,t⟩,⟨hs,_⟩,rfl⟩
      change r < s at hs
      simpa [g,polar,norm_mul,norm_exp,abs_of_pos (hr.trans_lt hs)] using hs
  rw [e]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by unfold g polar; fun_prop)

def Exterior (K S : Set ℂ) := (∃ p ∈ Kᶜ, S = connectedComponentIn Kᶜ p) ∧ ¬ IsBounded S

lemma containsOutside (b : Exterior K S) (hr : 0 ≤ r) (m : K ⊆ closedBall 0 r) :
    (closedBall 0 r)ᶜ ⊆ S := by
  obtain ⟨⟨p,_,rfl⟩,b⟩ := b
  obtain ⟨z,j,k⟩ := largePoint b r
  rw [connectedComponentIn_eq j]
  exact (outerConnected 0 hr).subset_connectedComponentIn
    (by simpa [mem_closedBall] using k) (compl_subset_compl.mpr m)

theorem p095_l68 (h : IsCompact K) : ∃! S, Exterior K S := by
  obtain ⟨R,m⟩ := (isBounded_iff_subset_closedBall 0).mp h.isBounded
  let r := |R|+1
  have hr : 0 ≤ r := by unfold r; positivity
  have j := m.trans (closedBall_subset_closedBall (show R ≤ r by
    unfold r; linarith [le_abs_self R]))
  let p : ℂ := r+1
  have l : p ∈ (closedBall (0:ℂ) r)ᶜ := by
    rw [mem_compl_iff,mem_closedBall,dist_zero_right,not_le]
    change r < ‖(r:ℂ)+1‖
    rw [← ofReal_one,← ofReal_add,norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ r+1)]
    linarith
  have sub := compl_subset_compl.mpr j
  refine ⟨connectedComponentIn Kᶜ p,⟨⟨p,sub l,rfl⟩,?_⟩,?_⟩
  · intro b
    have H := b.subset ((outerConnected 0 hr).subset_connectedComponentIn l sub)
    obtain ⟨C,hC⟩ := H.exists_norm_le
    let t := |C| + r + 1
    have u : ‖(t:ℂ)‖ = t := by simp [abs_of_nonneg (show 0 ≤ t by unfold t; positivity)]
    have lt : r < t := by unfold t; linarith [abs_nonneg C]
    have v := hC t (by simpa [mem_closedBall,u] using lt.trans_le (le_abs_self t))
    rw [u] at v
    unfold t at v; linarith [le_abs_self C]
  · intro S b
    have u := containsOutside b hr j l
    obtain ⟨⟨x,_,rfl⟩,_⟩ := b
    exact connectedComponentIn_eq u
abbrev UniqueExterior := @p095_l68

def circleTrack (hr : 0 < r) (m : sphere p r ⊆ U) : Track U :=
  ⟨0,2*π,circleMap p r,(p056_l47 p hr).1.1.1,fun _ _ => m (circleMap_mem_sphere _ hr.le _)⟩

def roundChain (hr : 0 < r) (m : sphere p r ⊆ U) : List (ℤ × Track U) :=
  [(1,circleTrack hr m)]

lemma roundCycle (hr : 0 < r) (m : sphere p r ⊆ U) : Cycle (roundChain hr m) := by
  refine ⟨_,fun _ _ => rfl,?_⟩
  intro w hw
  rw [roundChain,List.mem_singleton] at hw
  subst w; exact (p056_l47 p hr).1.1.2

lemma roundAlong (hr : 0 < r) (m : sphere p r ⊆ U) (f : ℂ → ℂ) :
    Along (roundChain hr m) f = circleIntegral f p r := by
  simpa [Along,p058_l90,roundChain,circleTrack,Track.run] using (p056_l47 p hr).2.2 f

theorem exercise_4_1_6 (hr : 0 < r) (m : sphere p r ⊆ U) :
    (z ∈ ball p r → Winding (roundChain hr m) z = 1) ∧
    (z ∉ closedBall p r → Winding (roundChain hr m) z = 0) := by
  rw [Winding,definition_4_1_1,roundAlong]
  constructor
  · intro hz
    rw [show circleIntegral (poleAt z) p r = τ from circleIntegral.integral_sub_inv_of_mem_ball hz,
      inv_mul_cancel₀ tau_ne]
  · intro hz
    have h : DiffContOnCl ℂ (poleAt z) (ball p r) :=
      ⟨fun x hx => (poleHolo hz x (ball_subset_closedBall hx)).differentiableWithinAt,
        (poleContinuous hz).mono closure_ball_subset_closedBall⟩
    rw [h.circleIntegral_eq_zero hr.le,mul_zero]
abbrev CircleIndex := @exercise_4_1_6

theorem exercise_4_1_7 (hr : 0 < r) (n : ℤ) (hz : z ∈ ball p r) :
    τ⁻¹ * Line (revolutions p r n) 0 (2*π) (poleAt z) = n := by
  by_cases h : n = 0
  · subst n; unfold revolutions; simp [Line,definition_3_1_3]
  let T : Track univ := ⟨0,2*π,_,(revPath p hr h).1,fun _ _ => trivial⟩
  let A : List (ℤ × Track univ) := [(1,T)]
  have c : Cycle A := ⟨A,fun _ _ => rfl,fun w hw => by
    simp [A] at hw; subst w; exact (revPath p hr h).2⟩
  have m : ball p r ⊆ (trace A)ᶜ := by
    intro x hx j
    obtain ⟨w,hw,t,_,rfl⟩ := mem_iUnion₂.mp j
    simp [A] at hw; subst w
    exact (mem_ball.mp hx).ne (mem_sphere.mp (revSphere p hr n t))
  have e := indexConstant c (convex_ball p r).isPreconnected m hz (mem_ball_self hr)
  simpa [A,T,Winding,definition_4_1_1,Along,p058_l90,Track.run,revIntegral p hr,
    mul_comm (n:ℂ) τ,inv_mul_cancel_left₀ tau_ne] using e
abbrev SignedRepeatedCircle := @exercise_4_1_7

theorem p094_l39 (n : ℤ) : τ⁻¹ * Line (revolutions 0 1 n) 0 (2*π) (poleAt 0) = n :=
  exercise_4_1_7 one_pos n (mem_ball_self one_pos)
abbrev UnitOrientationExamples := p094_l39

def difference (A B : List (ℤ × Track U)) := A ++ scale (-1) B
lemma subtractAlong (A B : List (ℤ × Track U)) (f : ℂ → ℂ) :
    Along (difference A B) f = Along A f - Along B f := by
  rw [difference,(p059_l03 _ _ 0 _).1,(p059_l03 B [] _ _).2]
  simp [sub_eq_add_neg]

lemma windSub (A B : List (ℤ × Track U)) (z : ℂ) :
    Winding (difference A B) z = Winding A z - Winding B z := by
  simp only [Winding,definition_4_1_1,subtractAlong,mul_sub]

theorem exercise_4_1_8 (hr : 0 < r) (l : r < R) (m : sphere p r ⊆ U) (M : sphere p R ⊆ U) :
    let A := difference (roundChain (hr.trans l) M) (roundChain hr m)
    (dist z p < r → Winding A z = 0) ∧
    (r < dist z p → dist z p < R → Winding A z = 1) ∧
    (R < dist z p → Winding A z = 0) := by
  intro A
  have h := exercise_4_1_6 (z := z) hr m
  have H := exercise_4_1_6 (z := z) (hr.trans l) M
  unfold A
  rw [windSub]
  exact ⟨fun t => by rw [H.1 (t.trans l),h.1 t,sub_self],
    fun u v => by rw [H.1 v,h.2 (not_le.mpr u),sub_zero],
    fun v => by rw [H.2 (not_le.mpr v),h.2 (not_le.mpr (l.trans v)),sub_self]⟩
abbrev AnnularBoundaryIndex := @exercise_4_1_8

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04

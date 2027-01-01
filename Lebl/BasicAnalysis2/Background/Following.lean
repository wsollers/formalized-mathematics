import Lebl.BasicAnalysis2.Background.Parameters
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Lemmas

/-! Supporting results for this book, which imports nothing from the source. The proofs were
carried over from Lebl.GuideToCultivatingComplexAnalysis, modules Chapter04.Logarithms,
Chapter04.Following, Chapter04.Index, Chapter04.Dixon. -/

noncomputable section
namespace Lebl.BasicAnalysis2.Background.PlaneCycles

section
open Complex Filter Set Metric PlaneMaps PlaneCalculus PlanePaths
open scoped Real
open scoped Topology
variable {U : Set ℂ} {p z w : ℂ} {f L : ℂ → ℂ}

abbrev Slit := slitPlane

def Logs (z : ℂ) : Set ℂ :=
  (fun t : ℝ => (Real.log ‖z‖ : ℂ) + t * I) '' Arguments z

theorem logsAreFibers : w ∈ Logs z ↔ exp w = z := by
  constructor
  · rintro ⟨t,⟨nz,h⟩,rfl⟩
    rw [exp_add,← ofReal_exp,Real.exp_log (norm_pos_iff.mpr nz)]
    exact h
  · rintro rfl
    refine ⟨w.im, ⟨exp_ne_zero _, ?_⟩, ?_⟩
    · rw [norm_exp]; exact (splitExponent w).symm
    · dsimp only; rw [norm_exp,Real.log_exp,re_add_im]

def LogBranch (p : ℂ) (U : Set ℂ) (L : ℂ → ℂ) :=
  Primitive L (fun z => (z-p)⁻¹) U ∧ ∀ z ∈ U, L z ∈ Logs (z-p)

lemma liftDerivative (o : IsOpen U) (c : ContinuousOn L U)
    (e : EqOn (exp ∘ L) f U) (hz : z ∈ U) {v : ℂ} (d : HasDerivAt f v z) :
    HasDerivAt L (v / f z) z := by
  have h := HasDerivAt.of_comp_left (c.continuousAt (o.mem_nhds hz))
    (hasDerivAt_exp (L z)) d (exp_ne_zero _) (e.eventuallyEq_of_mem (o.mem_nhds hz))
  rwa [show exp (L z) = f z from e hz] at h

theorem continuousChoiceIsBranch (o : IsOpen U) (c : ContinuousOn L U)
    (e : ∀ z ∈ U, L z ∈ Logs (z-p)) : LogBranch p U L := by
  refine ⟨fun z hz => ?_,e⟩
  simpa only [one_div] using liftDerivative o c
    (f := fun x => x-p) (fun x hx => logsAreFibers.mp (e x hx)) hz
    ((hasDerivAt_id' z).sub_const p)

lemma liftOn {X : Type*} [TopologicalSpace X] {S : Set X}
    [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] {g : X → ℂ}
    (c : ContinuousOn g S) (nz : ∀ x ∈ S, g x ≠ 0) {x : X} (hx : x ∈ S)
    (h : exp w = g x) :
    ∃ F : X → ℂ, ContinuousOn F S ∧ F x = w ∧ EqOn (exp ∘ F) g S := by
  classical
  obtain ⟨F,⟨e,t⟩,_⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (a₀ := ⟨x,hx⟩) (⟨S.restrict g, continuousOn_iff_continuous_restrict.mp c⟩ : C(S,ℂ))
    h (fun y => nz _ y.property)
  refine ⟨fun y => if hy : y ∈ S then F ⟨y,hy⟩ else 0, ?_,by simpa [hx] using e,?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    simpa [Set.restrict] using
      (show Continuous (fun y : S => if hy : y.val ∈ S then F ⟨y,hy⟩ else 0) from
        by simpa using F.continuous)
  · intro y hy
    simpa [hy,Set.restrict] using congrFun t ⟨y,hy⟩

theorem starLogBranch (o : IsOpen U) (s : StarLike U) (hp : p ∉ U) :
    ∃ L, LogBranch p U L := by
  obtain ⟨a,ha,h⟩ := s
  letI := h.contractibleSpace ⟨a,ha⟩
  letI := o.locallyPathConnectedSpace
  have n : ∀ z ∈ U, z-p ≠ 0 := fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hp)
  obtain ⟨L,c,_,e⟩ := liftOn (g := fun z => z-p) (by fun_prop) n ha (exp_log (n a ha))
  exact ⟨L,continuousChoiceIsBranch o c (fun z hz => logsAreFibers.mpr (e hz))⟩

lemma countableConstant {X : Type*} [TopologicalSpace X] {S : Set X}
    {Y : Type*} [MetricSpace Y] {g : X → Y} {T : Set Y}
    (s : IsPreconnected S) (c : ContinuousOn g S) (k : T.Countable) (m : MapsTo g S T)
    {x y} (hx : x ∈ S) (hy : y ∈ S) : g x = g y :=
  k.isTotallyDisconnected _ m.image_subset (s.image g c)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

lemma differenceConstant {X : Type*} [TopologicalSpace X] {S : Set X} {F G : X → ℂ}
    (s : IsPreconnected S) (c : ContinuousOn F S) (d : ContinuousOn G S)
    (e : ∀ x ∈ S, exp (F x) = exp (G x)) {x y} (hx : x ∈ S) (hy : y ∈ S) :
    F x - G x = F y - G y := by
  refine countableConstant s (c.sub d) (countable_range turn) ?_ hx hy
  intro a ha
  obtain ⟨k,h⟩ := exp_eq_one_iff.mp (exp_eq_exp_iff_exp_sub_eq_one.mp (e a ha))
  exact ⟨k,h.symm⟩

end

section
open Complex Filter Set Metric PlaneMaps PlaneCalculus PlanePaths
open scoped Real
open scoped Topology
variable {a b r : ℝ} {γ L : ℝ → ℂ} {p z : ℂ} {U : Set ℂ}

def poleAt (p w : ℂ) := (w-p)⁻¹

lemma poleContinuous (hp : p ∉ U) : ContinuousOn (poleAt p) U :=
  (continuousOn_id.sub continuousOn_const).inv₀ fun _ h =>
    sub_ne_zero.mpr (ne_of_mem_of_not_mem h hp)

def follows (γ : ℝ → ℂ) (p : ℂ) (a b : ℝ) (F : ℝ → ℂ) :=
  ContinuousOn F (Icc a b) ∧ ∀ t ∈ Icc a b, exp (F t) = γ t - p

theorem followFromChosenSheet (l : a ≤ b) (c : ContinuousOn γ (Icc a b)) (n : p ∉ γ '' Icc a b)
    (e : exp z = γ a - p) : ∃ F, follows γ p a b F ∧ F a = z := by
  letI := (convex_Icc a b).contractibleSpace (nonempty_Icc.mpr l)
  letI := (convex_Icc a b).locallyPathConnectedSpace
  obtain ⟨F,d,k,h⟩ := liftOn (g := fun t => γ t-p) (c.sub continuousOn_const)
    (fun t ht => sub_ne_zero.mpr (fun E => n ⟨t,ht,E⟩)) (left_mem_Icc.mpr l) e
  exact ⟨F,⟨d,fun _ ht => h ht⟩,k⟩

inductive CutUp (P : ℝ → ℝ → Prop) (a : ℝ) : ℝ → Prop
  | start : CutUp P a a
  | step {s t} : CutUp P a s → s < t → P s t → CutUp P a t

theorem strictSubordinatePartition {ι : Type*} {V : ι → Set ℂ} (l : a ≤ b)
    (c : ContinuousOn γ (Icc a b)) (o : ∀ i, IsOpen (V i))
    (cover : γ '' Icc a b ⊆ ⋃ i, V i) :
    CutUp (fun s t => ∃ i, MapsTo γ (Icc s t) (V i)) a b := by
  let W := fun i => (Icc a b).restrict γ ⁻¹' V i
  obtain ⟨u,h₀,m,⟨N,hN⟩,sub⟩ := exists_monotone_Icc_subset_open_cover_Icc l
    (c := W) (fun i => (o i).preimage (continuousOn_iff_continuous_restrict.mp c))
    (fun t _ => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (mem_image_of_mem _ t.property))
      exact mem_iUnion.mpr ⟨i,hi⟩)
  have h (n : ℕ) : CutUp (fun s t => ∃ i, MapsTo γ (Icc s t) (V i)) a (u n) := by
    induction n with
    | zero => rw [h₀]; exact .start
    | succ n ih =>
      rcases (m (Nat.le_succ n)).eq_or_lt with e|e
      · rw [← e]; exact ih
      obtain ⟨i,hi⟩ := sub n
      refine .step ih e ⟨i,?_⟩
      intro x hx
      exact hi (show (⟨x,le_trans (u n).property.1 hx.1,
        le_trans hx.2 (u (n+1)).property.2⟩ : Icc a b) ∈ Icc (u n) (u (n+1)) from hx)
  simpa [hN N le_rfl] using h N

theorem branchTelescoping (h : RegularPath γ a b) (n : p ∉ γ '' Icc a b) (F : follows γ p a b L) :
    Line γ a b (poleAt p) = L b - L a := by
  let V := fun z : ℂ => ball z (dist z p)
  have cover : γ '' Icc a b ⊆ ⋃ z, V z := fun z hz =>
    mem_iUnion.mpr ⟨z,mem_ball_self (dist_pos.mpr (ne_of_mem_of_not_mem hz n))⟩
  have k := strictSubordinatePartition h.lt.le (continuousAcrossCorners h) (V := V) (fun _ => isOpen_ball) cover
  have aux {t} (q : CutUp (fun s t => ∃ i, MapsTo γ (Icc s t) (V i)) a t)
      (u : t ≤ b) : a ≤ t ∧ Line γ a t (poleAt p) = L t - L a := by
    induction q with
    | start => simp [Line]
    | @step s t _ lt m ih =>
      obtain ⟨le,r⟩ := ih (lt.le.trans u)
      obtain ⟨i,mi⟩ := m
      have j := mi (left_mem_Icc.mpr lt.le)
      have o : IsOpen (V i) := isOpen_ball
      have n' : p ∉ V i := by simp [V,mem_ball,dist_comm p i]
      obtain ⟨B,d,e⟩ := starLogBranch o
        ⟨_,j,(convex_ball i _).starConvex j⟩ n'
      have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc le u
      have C : ContinuousOn B (V i) := fun x hx => (d x hx).continuousAt.continuousWithinAt
      have E := differenceConstant isPreconnected_Icc (F.1.mono sub)
        (C.comp ((continuousAcrossCorners h).mono sub) mi)
        (fun x hx => (F.2 x (sub hx)).trans (logsAreFibers.mp (e _ (mi hx))).symm)
        (right_mem_Icc.mpr lt.le) (left_mem_Icc.mpr lt.le)
      change L t - B (γ t) = L s - B (γ s) at E
      refine ⟨le.trans lt.le,?_⟩
      rw [← lineSplit h (poleContinuous n) (left_mem_Icc.mpr h.lt.le)
        ⟨le,lt.le.trans u⟩ ⟨le.trans lt.le,u⟩,r,
        endpointFormula (Pieces.sub h le lt u) mi (poleContinuous n') d]
      linear_combination -E
  exact (aux k le_rfl).2
variable {A : List (ℤ × Track U)}

def Winding (A : List (ℤ × Track U)) (p : ℂ) := τ⁻¹ * Along A (poleAt p)

lemma stopPoints (A : List (ℤ × Track U)) :
    ∃ S : Finset ℂ, ∀ w ∈ A, w.2.curve w.2.start ∈ S ∧ w.2.curve w.2.stop ∈ S := by
  classical
  induction A with
  | nil => exact ⟨∅, by simp⟩
  | cons w A ih =>
    obtain ⟨S,h⟩ := ih
    refine ⟨insert (w.2.curve w.2.start) (insert (w.2.curve w.2.stop) S),?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · simp
    · simp [(h v hv).1,(h v hv).2]

lemma individualTrace {w} (hw : w ∈ A) : w.2.trace ⊆ trace A :=
  fun _ h => mem_iUnion₂.mpr ⟨w,hw,h⟩

theorem integerWinding (h : Cycle A) (n : p ∉ trace A) :
    ∃ k : ℤ, Winding A p = k := by
  classical
  obtain ⟨S,m⟩ := stopPoints A
  let P := Lagrange.interpolate S id (fun z => log (z-p))
  let f := fun z => P.derivative.eval z
  have d : Primitive (fun z => P.eval z) f U := fun z _ => P.hasDerivAt z
  have c : ContinuousOn f U := P.derivative.continuous.continuousOn
  have e : Along A f = 0 := exactCycleVanishes h c d
  have q (w) (hw : w ∈ A) : ∃ k : ℤ, w.2.run (poleAt p) - w.2.run f = k * τ := by
    let T := w.2
    have N : p ∉ T.trace := fun j => n (individualTrace hw j)
    have v (x) (hx : x ∈ T.trace) (i : x ∈ S) : exp (P.eval x) = x-p := by
      have E : P.eval x = log (x-p) := Lagrange.eval_interpolate_at_node
        (fun z => log (z-p)) (injOn_id (s := (S:Set ℂ))) i
      rw [E,exp_log (sub_ne_zero.mpr (ne_of_mem_of_not_mem hx N))]
    have l := Pieces.lt T.path
    obtain ⟨F,H,E⟩ := followFromChosenSheet l.le (continuousAcrossCorners T.path) N
      (v _ (mem_image_of_mem _ (left_mem_Icc.mpr l.le)) (m w hw).1)
    obtain ⟨k,K⟩ := exp_eq_exp_iff_exists_int.mp
      ((H.2 _ (right_mem_Icc.mpr l.le)).trans
      (v _ (mem_image_of_mem _ (right_mem_Icc.mpr l.le)) (m w hw).2).symm)
    refine ⟨k,?_⟩
    change Line T.curve T.start T.stop _ - Line T.curve T.start T.stop _ = _
    rw [branchTelescoping T.path N H, endpointFormula T.path T.inside c d,K,E]
    unfold τ; ring
  have aux (B : List (ℤ × Track U)) (sub : B ⊆ A) :
      ∃ k : ℤ, Along B (poleAt p) - Along B f = k * τ := by
    induction B with
    | nil => exact ⟨0,by simp [emptyChain]⟩
    | cons w B ih =>
      obtain ⟨k,hk⟩ := q w (sub (by simp))
      obtain ⟨j,hj⟩ := ih (fun _ u => sub (by simp [u]))
      refine ⟨w.1*k+j,?_⟩
      change (w.1:ℂ)*w.2.run _ + Along B _ - ((w.1:ℂ)*w.2.run _ + Along B _) = _
      push_cast
      linear_combination (w.1:ℂ)*hk + hj
  obtain ⟨k,hk⟩ := aux A (by exact fun _ u => u)
  rw [e,sub_zero] at hk
  exact ⟨k,by rw [Winding,hk,mul_comm _ τ,inv_mul_cancel_left₀ tau_ne]⟩

end

section
open Complex Filter Set Metric Bornology PlaneMaps PlaneCalculus PlanePaths
open scoped Real
open scoped Topology
variable {U S K : Set ℂ} {A B : List (ℤ × Track U)} {z p q : ℂ} {r R : ℝ}

def CauchySum (A : List (ℤ × Track U)) (f : ℂ → ℂ) (z : ℂ) :=
  Along A (fun w => f w / (w-z))

lemma sumHolo {f : ℂ → ℂ} (c : ContinuousOn f (trace A)) :
    Holomorphic (CauchySum A f) (trace A)ᶜ := by
  refine holomorphicChainIntegral (Ψ := fun z w => f w / (w-z)) (traceCompact A).isClosed.isOpen_compl A
    ((c.comp continuousOn_snd (fun _ h => h.2)).div
      (continuousOn_snd.sub continuousOn_fst) (fun _ h => sub_ne_zero.mpr
        (ne_of_mem_of_not_mem h.2 h.1))) ?_
  exact fun w hw z hz => (differentiableAt_const _).div
    ((differentiableAt_const _).sub differentiableAt_id) (sub_ne_zero.mpr
      (ne_of_mem_of_not_mem hw hz))

theorem indexContinuousOffTrace (A : List (ℤ × Track U)) :
    ContinuousOn (Winding A) (trace A)ᶜ := by
  have h := sumHolo (A := A) (f := fun _ => 1) continuousOn_const
  intro z hz
  apply ContinuousAt.continuousWithinAt
  unfold Winding
  simpa [Pi.mul_def,CauchySum,show (fun p => poleAt p) = (fun p w => (w-p)⁻¹) from rfl,one_div] using!
    (continuousAt_const (y := τ⁻¹)).mul (h z hz).continuousAt

lemma normTau : ‖τ‖ = 2*π := by simp [τ,norm_mul,Real.pi_pos.le]

theorem farIndexEstimate (d : ℝ) (hd : 0 < d) (m : ∀ w ∈ trace A, d ≤ ‖w-p‖) :
    ‖Winding A p‖ ≤ weight A (fun _ => 1)/(2*π*d) := by
  have N : p ∉ trace A := fun h => by simpa using hd.trans_le (m p h)
  have l := (chainTriangleAndML (A := A) (poleContinuous N)).2 d⁻¹
    (fun w hw => by
      rw [poleAt,norm_inv,← one_div,← one_div d]
      exact one_div_le_one_div_of_le hd (m w hw))
  rw [Winding,norm_mul,norm_inv,normTau]
  exact (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (2*π)⁻¹)).trans_eq (by ring)

lemma largePoint {S : Set ℂ} (h : ¬ IsBounded S) (d : ℝ) : ∃ x ∈ S, d < ‖x‖ := by
  by_contra! k
  exact h (isBounded_iff_forall_norm_le.mpr ⟨d,k⟩)

lemma indexConstant (h : Cycle A) (s : IsPreconnected S) (sub : S ⊆ (trace A)ᶜ)
    (x : p ∈ S) (y : q ∈ S) : Winding A p = Winding A q :=
  countableConstant s ((indexContinuousOffTrace A).mono sub) (countable_range (fun k : ℤ => (k:ℂ)))
    (fun _ j => by obtain ⟨k,e⟩ := integerWinding h (sub j); exact ⟨k,e.symm⟩) x y

lemma vanishesFar (h : Cycle A) : ∀ᶠ z in cobounded ℂ, z ∉ trace A ∧ Winding A z = 0 := by
  obtain ⟨R,k⟩ := isBounded_iff_forall_norm_le.mp (traceCompact A).isBounded
  let d := |weight A (fun _ => 1)| + 1
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (R+d))] with z hz
  have m (w) (hw : w ∈ trace A) : d ≤ ‖w-z‖ := by
    rw [norm_sub_rev]; linarith [norm_sub_norm_le z w,k w hw]
  have N : z ∉ trace A := fun j => by simpa using hd.trans_le (m z j)
  refine ⟨N,?_⟩
  have v := farIndexEstimate d hd m
  have u : ‖Winding A z‖ < 1 := v.trans_lt ((div_lt_one (by positivity)).mpr (by
    have b : weight A (fun _ => 1) < d := by unfold d; linarith [le_abs_self (weight A (fun _ => 1))]
    nlinarith [Real.pi_gt_three]))
  obtain ⟨i,e⟩ := integerWinding h N
  rw [e,Complex.norm_intCast] at u
  have t : |i| < (1:ℤ) := by exact_mod_cast u
  rw [e,show i = 0 by have := abs_lt.mp t; omega,Int.cast_zero]

theorem indexOnComponents (h : Cycle A) (n : p ∉ trace A) :
    (∀ z ∈ connectedComponentIn (trace A)ᶜ p, Winding A z = Winding A p) ∧
    (¬ IsBounded (connectedComponentIn (trace A)ᶜ p) → Winding A p = 0) := by
  have e (z) (hz : z ∈ connectedComponentIn (trace A)ᶜ p) :=
    indexConstant h isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hz
      (mem_connectedComponentIn n)
  refine ⟨e, fun b => ?_⟩
  by_contra j
  apply b
  exact (vanishesFar h).mono fun z hz hm => j ((e z hm).symm.trans hz.2)

lemma outerConnected (p : ℂ) (hr : 0 ≤ r) : IsPreconnected (closedBall p r)ᶜ := by
  let g := fun q : ℝ × ℝ => p + polar q.1 q.2
  have e : (closedBall p r)ᶜ = g '' (Ioi r ×ˢ univ) := by
    ext z
    simp only [mem_compl_iff,mem_closedBall,dist_eq_norm,not_le]
    constructor
    · intro h
      exact ⟨(‖z-p‖,(z-p).arg),⟨h,trivial⟩,by simp [g,(polarDecomposition _).1]⟩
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

theorem uniqueExterior (h : IsCompact K) : ∃! S, Exterior K S := by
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

end

section
open Complex Metric Filter Set Bornology PlaneCalculus PlanePaths
open scoped Topology
variable {U V : Set ℂ} {A B : List (ℤ × Track U)} {f : ℂ → ℂ} {p q z : ℂ}

lemma indexLocal (h : Cycle A) (n : z ∉ trace A) :
    ∀ᶠ w in 𝓝 z, w ∉ trace A ∧ Winding A w = Winding A z := by
  have o := (traceCompact A).isClosed.isOpen_compl
  filter_upwards [o.connectedComponentIn.mem_nhds (mem_connectedComponentIn n)] with w hw
  exact ⟨connectedComponentIn_subset _ _ hw,(indexOnComponents h n).1 w hw⟩

end

end Lebl.BasicAnalysis2.Background.PlaneCycles

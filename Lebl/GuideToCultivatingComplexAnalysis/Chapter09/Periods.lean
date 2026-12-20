import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.BoundaryPoles
import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Enlargements
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Argument
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Primitives

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04 Chapter05 Chapter08
open scoped Topology
variable {U V S : Set ℂ} {f g : ℂ → ℂ} {μ : ℂ → ℕ}

def integralPeriods (g : ℂ → ℂ) (V : Set ℂ) :=
  ∀ T : Track V, T.closed → ∃ n : ℤ, T.run g = n*τ

lemma integerResidues (u : Simply U) (h : WithPoles g U S)
    (r : ∀ p ∈ S, Res g p = (μ p : ℂ)) : integralPeriods g (U \ S) := by
  classical
  intro T c
  let W : Track U := ⟨T.start,T.stop,T.curve,T.path,fun _ j => (T.inside j).1⟩
  let A : List (ℤ × Track U) := [(1,W)]
  have a : Cycle A := by
    refine ⟨A,fun _ _ => rfl,?_⟩
    intro q hq; simp [A] at hq; subst q; exact c
  have t : trace A ⊆ U \ S := by
    apply iUnion₂_subset
    intro w hw; simp [A] at hw; subst w; exact T.inside.image_subset
  have b := u.2 A a
  have j := finiteCompact (sparsePoles u.1.1 h) (coreSub b) (coreCompact a)
  let F := j.toFinset
  have m (z) : z ∈ F ↔ z ∈ core A ∧ z ∈ S := by simp [F]
  let V := U \ (S \ (↑F : Set ℂ))
  have o : IsOpen V := sparseOpen u.1.1 fun p hp =>
    (sparsePoles u.1.1 h p hp).mono fun _ v y => v y.1
  have v : core A ⊆ V := fun z hz =>
    ⟨coreSub b hz,fun y => y.2 ((m z).mpr ⟨hz,y.1⟩)⟩
  have i : ↑F ⊆ V := fun z hz => v ((m z).mp hz).1
  have n : NullIn A V := fun z hz => by_contra fun l => hz (v (fun e => l e.2))
  have e : V \ ↑F = U \ S := by
    ext z
    have l : z ∈ (↑F : Set ℂ) → z ∈ S := fun y => ((m z).mp y).2
    simp only [V,Set.mem_sdiff]; tauto
  have D := theorem_5_3_2 F o sdiff_subset i a n (by rwa [e])
    (f := g) (by rw [e]; exact h.2.2.2.1)
  have I (p) (hp : p ∈ F) : ∃ k : ℤ, Winding A p * Res g p = k := by
    have l := ((m p).mp hp).2
    obtain ⟨k,q⟩ := proposition_4_1_2 a (fun y => (t y).2 l)
    exact ⟨k*(μ p:ℤ),by rw [q,r p l]; push_cast; rfl⟩
  choose! k q using I
  rw [Finset.sum_congr rfl q,← Int.cast_sum] at D
  refine ⟨∑ p ∈ F, k p,?_⟩
  rw [← D,mul_comm _ τ,mul_inv_cancel_left₀ tau_ne]
  simp [Along,p058_l90,A,W,Track.run]

def logarithmicData (U S : Set ℂ) (μ : ℂ → ℕ) (g : ℂ → ℂ) :=
  WithPoles g U S ∧ (∀ p ∈ S, AnalyticAt ℂ (fun z => g z-(μ p:ℂ)/(z-p)) p) ∧
    integralPeriods g (U \ S)

theorem exercise_9_4_6_a (u : Simply U) (s : S ⊆ U) (h : sparse U S)
    (m : ∀ p ∈ S, 0 < μ p) : ∃ g, logarithmicData U S μ g := by
  classical
  let a := fun p => if hp : p ∈ S then simpleData (μ p)
    (by exact_mod_cast (m p hp).ne') else simpleData 1 one_ne_zero
  obtain ⟨g,w,t⟩ := theorem_9_4_1 u.1.1 s h a
  have l (p) (hp : p ∈ S) : AnalyticAt ℂ (fun z => g z-(μ p:ℂ)/(z-p)) p := by
    simpa only [a,dif_pos hp,simplePolar] using (t p hp).2
  refine ⟨g,w,l,integerResidues (μ := μ) u w fun p hp => ?_⟩
  let G := fun z => g z-(μ p:ℂ)/(z-p)
  let H := fun _ : ℂ => (μ p:ℂ)
  let X := fun z => z-p
  have v : AnalyticAt ℂ H p := analyticAt_const
  have i : Isolated (H/X) p := (v.meromorphicAt.div (centeredSimple p).2.1.meromorphicAt).eventually_analyticAt.mono fun _ j => j.differentiableAt
  have eq : g = G + H/X := by ext z; simp [G,H,X]
  rw [eq,proposition_5_3_3 (show AnalyticAt ℂ G p from l p hp) i,
    proposition_5_3_5 v (centeredSimple p)]
  simp [H,X]
abbrev IntegerLogarithmicPeriods := @exercise_9_4_6_a

lemma expIndependent (c : ContinuousOn g V) (h : integralPeriods g V)
    {x y v w : ℂ} (a : travel V g x y v) (b : travel V g x y w) : exp v = exp w := by
  have l : travel V g y x (-w) := by
    rcases b with ⟨rfl,rfl⟩|⟨T,i,j,rfl⟩
    · exact .inl ⟨rfl,neg_zero⟩
    exact .inr ⟨T.back,by simp [Track.back,j],by simp [Track.back,i],(p060_l44 T g).1⟩
  apply exp_eq_exp_iff_exp_sub_eq_one.mpr
  rw [sub_eq_add_neg]
  rcases travelJoin c a l with ⟨_,t⟩|⟨T,i,j,t⟩
  · rw [t,exp_zero]
  obtain ⟨n,e⟩ := h T (i.trans j.symm)
  rw [← t,e,τ,exp_int_mul_two_pi_mul_I]

lemma integrateExp (o : IsOpen V) (d : Holomorphic g V) (h : integralPeriods g V) :
    ∃ f : ℂ → ℂ, ∀ z ∈ V, f z ≠ 0 ∧ HasDerivAt f (f z*g z) z := by
  classical
  let B := fun z => connectedComponentIn V z
  let base := fun z => pick (B z)
  have D := (p027_l15 o).mp d
  have j (z) (hz : z ∈ V) : ∃ w, travel V g (base z) z w := by
    have u : PlaneDomain (B z) := ⟨o.connectedComponentIn,isConnected_connectedComponentIn_iff.mpr hz⟩
    have s : B z ⊆ V := connectedComponentIn_subset _ _
    obtain ⟨w,t⟩ := p100_l17 u (D.continuousOn.mono s) (pickMem u.2.nonempty)
      (mem_connectedComponentIn hz)
    refine ⟨w,?_⟩
    rcases t with l|⟨T,i,y,v⟩
    · exact Or.inl l
    exact Or.inr ⟨⟨_,_,_,T.path,fun _ a => s (T.inside a)⟩,i,y,v⟩
  choose! F m using j
  refine ⟨fun z => exp (F z),fun z hz => ⟨exp_ne_zero _,?_⟩⟩
  obtain ⟨r,b,s⟩ := Metric.isOpen_iff.mp o z hz
  obtain ⟨H,k⟩ := (D.mono s).isExactOn_ball
  have l := (((k z (mem_ball_self b)).sub_const (H z)).const_add (F z)).cexp
  simp only [sub_self,add_zero] at l
  apply l.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds z b] with y hy
  have p := (convex_ball z r).segment_subset (mem_ball_self b) hy
  have q := travelJoin D.continuousOn (m z hz) (travelSide (p.trans s))
  rw [sidePrimitive p (D.mono s).continuousOn (F := H)
    (fun w hw => (k w hw).hasDerivWithinAt)] at q
  have t : base z = base y := congrArg pick
    (connectedComponentIn_eq (isPreconnected_ball.subset_connectedComponentIn
      (mem_ball_self b) s hy))
  rw [t] at q
  exact expIndependent D.continuousOn h (m y (s hy)) q

lemma extendExp {p : ℂ} {k : ℕ} (v : 0 < k)
    (a : AnalyticAt ℂ (fun z => g z - (k:ℂ)/(z-p)) p)
    (b : ∀ᶠ z in 𝓝[≠] p, f z ≠ 0 ∧ HasDerivAt f (f z*g z) z)
    (e : f p = 0) : ZeroOfOrder f p k := by
  let G := fun z => g z - (k:ℂ)/(z-p)
  obtain ⟨r,l,t⟩ := Metric.mem_nhds_iff.mp
    (a.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp b))
  have D : DifferentiableOn ℂ G (ball p r) := fun _ hz =>
    (t hz).1.differentiableAt.differentiableWithinAt
  obtain ⟨H,j⟩ := D.isExactOn_ball
  let R := fun z => (z-p)^k * exp (H z)
  let V := ball p r \ {p}
  have n (z) (hz : z ∈ V) : R z ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hz.2)) (exp_ne_zero _)
  have y (z) (hz : z ∈ V) : HasDerivAt (f/R) 0 z := by
    have q := (t hz.1).2 hz.2
    have w : z-p ≠ 0 := sub_ne_zero.mpr hz.2
    have L : HasDerivAt R (R z*g z) z := by
      convert! ((((hasDerivAt_id' z).sub_const p).pow k).mul (j z hz.1).cexp) using 1
      unfold R G
      have u : (z-p)^(k-1) = (z-p)^k / (z-p) := by
        rw [pow_sub₀ _ w v,pow_one,div_eq_mul_inv]
      rw [u]; simp only [Pi.pow_apply]; field_simp; ring
    convert! q.2.div L (n z hz) using 1
    ring
  obtain ⟨C,c⟩ := proposition_2_2_1 (isOpen_ball.sdiff isClosed_singleton)
    (puncturedConnected p l) (fun z hz => (y z hz).differentiableAt) (fun z hz => (y z hz).deriv)
  obtain ⟨x,hx⟩ : V.Nonempty := (show ∀ᶠ z in 𝓝[≠] p, z ∈ V from
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p l)) self_mem_nhdsWithin).exists
  have cn : C ≠ 0 := (c x hx) ▸ div_ne_zero ((t hx.1).2 hx.2).1 (n x hx)
  let W := fun z => exp (H z)*C
  have A : AnalyticAt ℂ W p :=
    (((show DifferentiableOn ℂ H (ball p r) from fun z hz =>
      (j z hz).differentiableAt.differentiableWithinAt).analyticAt (ball_mem_nhds p l)).cexp).mul analyticAt_const
  have E : f =ᶠ[𝓝 p] fun z => (z-p)^k*W z := by
    filter_upwards [ball_mem_nhds p l] with z hz
    by_cases i : z = p
    · simp [i,e,zero_pow v.ne']
    rw [(div_eq_iff (n z ⟨hz,i⟩)).mp (c z ⟨hz,i⟩)]
    unfold R W; ring
  have B : AnalyticAt ℂ f p := (((analyticAt_id.sub analyticAt_const).pow k).mul A).congr E.symm
  exact ⟨v,B,B.analyticOrderAt_eq_natCast.mpr ⟨W,A,mul_ne_zero (exp_ne_zero _) cn,E⟩⟩

theorem exercise_9_4_6_b (u : Simply U) (s : S ⊆ U) (h : sparse U S)
    (m : ∀ p, μ p ≠ 0 ↔ p ∈ S) :
    ∃ g f, logarithmicData U S μ g ∧ realizes U μ f ∧
      ∀ z ∈ U \ S, f z ≠ 0 ∧ deriv f z / f z = g z := by
  classical
  obtain ⟨g,a⟩ := exercise_9_4_6_a (μ := μ) u s h
    (fun p hp => Nat.pos_of_ne_zero ((m p).mpr hp))
  obtain ⟨F,b⟩ := integrateExp a.1.2.1 a.1.2.2.2.1 a.2.2
  let f := fun z => if z ∈ S then 0 else F z
  have e (z) (hz : z ∈ U \ S) : f z ≠ 0 ∧ HasDerivAt f (f z*g z) z := by
    have i : f =ᶠ[𝓝 z] F := (a.1.2.1.eventually_mem hz).mono fun w hw => if_neg hw.2
    rw [i.eq_of_nhds]
    exact ⟨(b z hz).1,(b z hz).2.congr_of_eventuallyEq i⟩
  have v (p) (hp : p ∈ S) : ZeroOfOrder f p (μ p) := by
    apply extendExp (Nat.pos_of_ne_zero ((m p).mpr hp)) (a.2.1 p hp) _ (by simp [f,hp])
    filter_upwards [(u.1.1.eventually_mem (s hp)).filter_mono nhdsWithin_le_nhds,
      h p (s hp)] with z hz n
    exact e z ⟨hz,n⟩
  have D : Holomorphic f U := by
    intro z hz
    by_cases k : z ∈ S
    · exact (v z k).2.1.differentiableAt
    exact (e z ⟨hz,k⟩).2.differentiableAt
  refine ⟨g,f,a,⟨D,fun z hz => ?_⟩,fun z hz =>
    ⟨(e z hz).1,by rw [(e z hz).2.deriv,mul_div_cancel_left₀ _ (e z hz).1]⟩⟩
  by_cases k : z ∈ S
  · exact (v z k).2.2
  rw [(analytic u.1.1 D z hz).analyticOrderAt_eq_zero.mpr (e z ⟨hz,k⟩).1,
    not_ne_iff.mp (mt (m z).mp k),Nat.cast_zero]
abbrev WeierstrassByExponentiatingIntegrals := @exercise_9_4_6_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09

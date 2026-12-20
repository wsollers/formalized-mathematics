import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Homology
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Reversal
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Inverse

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Filter Chapter01 Chapter02 Chapter03
open scoped Topology
variable {U V : Set ℂ} {f g : ℂ → ℂ} {x y z p : ℂ}

def travel (U : Set ℂ) (f : ℂ → ℂ) (x y v : ℂ) :=
  (x = y ∧ v = 0) ∨ ∃ T : Track U, T.curve T.start = x ∧ T.curve T.stop = y ∧ T.run f = v

lemma travelSide (m : segment ℝ x y ⊆ U) : travel U f x y (side x y f) := by
  by_cases e : x = y
  · subst y
    exact Or.inl ⟨rfl,by simp [side,Line,definition_3_1_3,(edgeD _ _ _).deriv]⟩
  exact Or.inr ⟨⟨0,1,_,p060_l03 e,fun _ h => m (edgeMem h)⟩,
    by simp [Edge,definition_3_1_12],by simp [Edge,definition_3_1_12],rfl⟩

lemma travelJoin {a b : ℂ} (c : ContinuousOn f U) (l : travel U f x y a)
    (r : travel U f y z b) : travel U f x z (a+b) := by
  rcases l with ⟨rfl,rfl⟩|⟨T,h,i,rfl⟩
  · simpa using r
  rcases r with ⟨rfl,rfl⟩|⟨S,j,k,rfl⟩
  · rw [add_zero]; exact .inr ⟨T,h,i,rfl⟩
  have X : Linked U x y [(1,T)] := by rw [← h,← i]; exact .single T
  have Y : Linked U y z [(1,S)] := by rw [← j,← k]; exact .single S
  obtain ⟨W,hW,gW,E⟩ := p059_l45 (X.append Y)
  exact .inr ⟨W,hW,gW,by simpa [Along,p058_l90] using (E f c).symm⟩

theorem p100_l17 (o : PlaneDomain U) (c : ContinuousOn f U) (a : x ∈ U) (b : y ∈ U) :
    ∃ v, travel U f x y v := by
  apply o.2.isPreconnected.induction₂' (fun x y => ∃ v, travel U f x y v) _ _ a b
  · intro u hu
    obtain ⟨r,l,m⟩ := Metric.isOpen_iff.mp o.1 u hu
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u l)] with w hw
    exact ⟨⟨_,travelSide (((convex_ball _ _).segment_subset (mem_ball_self l) hw).trans m)⟩,
      ⟨_,travelSide (((convex_ball _ _).segment_subset hw (mem_ball_self l)).trans m)⟩⟩
  · rintro _ _ _ _ _ _ ⟨_,u⟩ ⟨_,v⟩; exact ⟨_,travelJoin c u v⟩
abbrev ConnectByTracks := @p100_l17

theorem p100_l23 (s : Simply U) (d : Holomorphic f U) {v w : ℂ}
    (l : travel U f x y v) (r : travel U f x y w) : v = w := by
  have c := ((p027_l15 s.1.1).mp d).continuousOn
  have b : travel U f y x (-w) := by
    rcases r with ⟨rfl,rfl⟩|⟨T,h,i,rfl⟩
    · exact .inl ⟨rfl,neg_zero⟩
    exact .inr ⟨T.back,by simp [Track.back,i],by simp [Track.back,h],(p060_l44 T f).1⟩
  have e : v + -w = 0 := by
    rcases travelJoin c l b with ⟨_,k⟩|⟨T,h,i,k⟩
    · exact k
    have j : Cycle [(1,T)] := by
      refine ⟨[(1,T)],fun _ _ => rfl,?_⟩
      intro q hq; simp at hq; subst q; exact h.trans i.symm
    rw [← k]
    simpa [Along,p058_l90] using theorem_4_3_2 s d j
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using e)
abbrev TrackIndependence := @p100_l23

theorem theorem_4_3_3 (s : Simply U) (d : Holomorphic f U) : IsExactOn f U := by
  classical
  obtain ⟨x,hx⟩ := s.1.2.nonempty
  have c := ((p027_l15 s.1.1).mp d).continuousOn
  choose F hF using fun y hy => p100_l17 s.1 c hx hy
  let G := fun y => if hy : y ∈ U then F y hy else 0
  have j (y) (hy : y ∈ U) : travel U f x y (G y) := by simp [G,hy,hF]
  refine ⟨G,fun z hz => ?_⟩
  obtain ⟨r,hr,m⟩ := Metric.isOpen_iff.mp s.1.1 z hz
  have D := ((p027_l15 s.1.1).mp d).mono m
  obtain ⟨H,k⟩ := D.isExactOn_ball
  apply (((k z (mem_ball_self hr)).sub_const (H z)).const_add (G z)).congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds z hr] with y hy
  have l := (convex_ball z r).segment_subset (mem_ball_self hr) hy
  have e := p100_l23 s d (j y (m hy)) (travelJoin c (j z hz) (travelSide (l.trans m)))
  rwa [sidePrimitive l D.continuousOn (F := H)
    (fun w hw => (k w hw).hasDerivWithinAt)] at e
abbrev GlobalPrimitive := @theorem_4_3_3

def AllExact (U : Set ℂ) := ∀ f, Holomorphic f U → IsExactOn f U
def AllLogs (U : Set ℂ) := ∀ f, Holomorphic f U → (∀ z ∈ U, f z ≠ 0) →
  ∃ g, Holomorphic g U ∧ EqOn (exp ∘ g) f U
def ExactPoles (U : Set ℂ) := ∀ p ∉ U, IsExactOn (poleAt p) U
def Vanishing (U : Set ℂ) := ∀ f, Holomorphic f U → ∀ A : List (ℤ × Track U),
  Cycle A → Along A f = 0
def VanishingPoles (U : Set ℂ) := ∀ p ∉ U, ∀ A : List (ℤ × Track U), Cycle A →
  Along A (poleAt p) = 0

theorem p101_l09 (o : PlaneDomain U) (d : Holomorphic f U) (m : ∀ z ∈ U, f z ≠ 0)
    (k : Primitive g (fun z => deriv f z / f z) U) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ z ∈ U, exp (g z) / f z = C := by
  have j (z) (hz : z ∈ U) : HasDerivAt (fun x => exp (g x) / f x) 0 z := by
    convert! ((k z hz).cexp.div (d z hz).hasDerivAt (m z hz)) using 1
    field_simp [m z hz]; ring
  obtain ⟨C,e⟩ := proposition_2_2_1 o.1 o.2.isPreconnected
    (fun z hz => (j z hz).differentiableAt) (fun z hz => (j z hz).deriv)
  obtain ⟨a,ha⟩ := o.2.nonempty
  exact ⟨C,(e a ha) ▸ div_ne_zero (exp_ne_zero _) (m a ha),e⟩
abbrev LogDerivativeQuotient := @p101_l09

lemma logsFromExact (o : PlaneDomain U) (k : AllExact U) : AllLogs U := by
  intro f d n
  have D := (p027_l15 o.1).mp d
  obtain ⟨g,h⟩ := k _ ((p027_l15 o.1).mpr ((D.deriv o.1).div D n))
  obtain ⟨C,m,e⟩ := p101_l09 o d n h
  refine ⟨fun z => g z-log C,fun z hz => ((h z hz).sub_const _).differentiableAt,?_⟩
  intro z hz
  rw [Function.comp_apply,exp_sub,exp_log m,div_eq_iff m,mul_comm]
  exact (div_eq_iff (n z hz)).mp (e z hz)

theorem corollary_4_3_4 (s : Simply U) : AllLogs U :=
  logsFromExact s.1 (fun _ => theorem_4_3_3 s)
abbrev HolomorphicLogarithms := @corollary_4_3_4

lemma branchFromLogs (o : IsOpen U) (h : AllLogs U) (hp : p ∉ U) : ∃ L, LogBranch p U L := by
  obtain ⟨L,d,e⟩ := h (fun z => z-p) (fun _ _ => differentiableAt_id.sub_const _)
    (fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hp))
  exact ⟨L,p092_l09 o ((p027_l15 o).mp d).continuousOn (fun _ hz => p092_l14.mpr (e hz))⟩

theorem p100_l57 (s : Simply U) (n : p ∉ U) : ∃ L, LogBranch p U L :=
  branchFromLogs s.1.1 (corollary_4_3_4 s) n
abbrev TranslatedBranch := @p100_l57

theorem corollary_4_3_5 (s : Simply U) (d : Holomorphic f U) (n : ∀ z ∈ U, f z ≠ 0)
    (k : ℕ) (hk : 0 < k) : ∃ g, Holomorphic g U ∧ ∀ z ∈ U, (g z)^k = f z := by
  obtain ⟨g,j,e⟩ := corollary_4_3_4 s f d n
  refine ⟨fun z => exp (g z/k),fun z hz => ((j z hz).div_const _).cexp,fun z hz => ?_⟩
  rw [← exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
  exact e hz
abbrev NonvanishingRoots := @corollary_4_3_5

lemma simplyOfExactPoles (o : PlaneDomain U) (k : ExactPoles U) : Simply U := by
  refine ⟨o,fun A a z hz => ?_⟩
  rw [Winding,definition_4_1_1,exactCycle a o.1 (k z hz),mul_zero]

theorem proposition_4_3_6 (o : PlaneDomain U) :
    (Simply U ↔ AllExact U) ∧ (Simply U ↔ AllLogs U) ∧ (Simply U ↔ ExactPoles U) ∧
    (Simply U ↔ Vanishing U) ∧ (Simply U ↔ VanishingPoles U) := by
  have l : AllLogs U → ExactPoles U := fun h p hp => by
    obtain ⟨L,j,_⟩ := branchFromLogs o.1 h hp; exact ⟨L,j⟩
  have b : VanishingPoles U → Simply U := fun h => ⟨o,fun A a z hz => by
    rw [Winding,definition_4_1_1,h z hz A a,mul_zero]⟩
  exact ⟨⟨fun s _ => theorem_4_3_3 s,fun k => simplyOfExactPoles o (l (logsFromExact o k))⟩,
    ⟨corollary_4_3_4,fun k => simplyOfExactPoles o (l k)⟩,
    ⟨fun s => l (corollary_4_3_4 s),simplyOfExactPoles o⟩,
    ⟨fun s _ d _ => theorem_4_3_2 s d, fun k => b (fun _ hp => k _ (poleHolo hp))⟩,
    ⟨fun s _ hp _ => theorem_4_3_2 s (poleHolo hp),b⟩⟩
abbrev SixSimpleConnectivityTests := @proposition_4_3_6

theorem exercise_4_3_2 (o : PlaneDomain U) (h : Biholomorphic U (ball 0 1)) : Simply U := by
  obtain ⟨u,b,d,v,i,e⟩ := h
  have m := i.1.mapsTo b.surjOn
  have s := exercise_4_3_1_a (U := ball (0:ℂ) 1) isOpen_ball
    ⟨0,mem_ball_self one_pos,(convex_ball _ _).starConvex (mem_ball_self one_pos)⟩
  apply (proposition_4_3_6 o).2.1.mpr
  intro f k n
  obtain ⟨L,j,r⟩ := corollary_4_3_4 s (f ∘ v) (fun x hx => (k _ (m hx)).comp _ (e x hx))
    (fun _ hx => n _ (m hx))
  exact ⟨L ∘ u,fun _ hx => (j _ (b.mapsTo hx)).comp _ (d _ hx),fun x hx =>
    (r (b.mapsTo hx)).trans (congrArg f (i.1 hx))⟩
abbrev DiscEquivalenceCriterion := @exercise_4_3_2

theorem exercise_4_3_6 (u : Simply U) (v : Simply V) (i : IsConnected (U ∩ V)) :
    Simply (U ∪ V) := by
  classical
  apply simplyOfExactPoles ⟨u.1.1.union v.1.1,u.1.2.union i.nonempty v.1.2⟩
  intro p hp
  obtain ⟨F,h⟩ := theorem_4_3_3 u (poleHolo (p := p) (fun j => hp (Or.inl j)))
  obtain ⟨G,k⟩ := theorem_4_3_3 v (poleHolo (p := p) (fun j => hp (Or.inr j)))
  obtain ⟨C,w⟩ := proposition_3_2_2 ⟨u.1.1.inter v.1.1,i⟩ (f := poleAt p)
    (F := F) (g := G) (fun z hz => h z hz.1) (fun z hz => k z hz.2)
  refine ⟨fun z => if z ∈ U then F z else G z+C,?_⟩
  rintro z (hz|hz)
  · exact (h z hz).congr_of_eventuallyEq ((eventually_mem_set.mpr (u.1.1.mem_nhds hz)).mono fun _ j => if_pos j)
  · apply ((k z hz).add_const C).congr_of_eventuallyEq
    filter_upwards [v.1.1.mem_nhds hz] with x hx
    exact ite_eq_right_iff.mpr fun hy => w x ⟨hy,hx⟩
abbrev UnionByPrimitiveGluing := @exercise_4_3_6

theorem exercise_4_3_7 (u : Simply U) (v : Simply V) (i : IsConnected (U ∩ V)) :
    Simply (U ∩ V) := by
  apply simplyOfExactPoles ⟨u.1.1.inter v.1.1,i⟩
  intro p hp
  by_cases h : p ∈ U
  · obtain ⟨F,D⟩ := theorem_4_3_3 v (poleHolo (p := p) (fun j => hp ⟨h,j⟩))
    exact ⟨F,fun z hz => D _ hz.2⟩
  obtain ⟨F,D⟩ := theorem_4_3_3 u (poleHolo h)
  exact ⟨F,fun z hz => D _ hz.1⟩
abbrev PlaneIntersectionCriterion := @exercise_4_3_7

theorem exercise_4_3_9 (u : Simply U) (n : 0 ∉ U)
    (k : IsConnected (ofReal '' Ioi 0 ∩ U)) (r : ℝ) :
    ∃ f, Holomorphic f U ∧ ∀ x : ℝ, 0 < x → (x:ℂ) ∈ U → f x = (↑(x^r) : ℂ) := by
  obtain ⟨F,D,E⟩ := p100_l57 u n
  obtain ⟨a,ha⟩ := k.nonempty
  have m : ofReal '' Ioi 0 ∩ U ⊆ slitPlane := by
    rintro _ ⟨⟨x,hx,rfl⟩,_⟩; exact ofReal_mem_slitPlane.mpr hx
  let C := F a - log a
  refine ⟨fun z => exp ((F z-C)*r),
    fun _ hz => (((D _ hz).sub_const C).mul_const _).cexp.differentiableAt,?_⟩
  intro x hx h
  have e := differenceConstant k.isPreconnected
    (F := F) (G := log) (fun z hz => (D z hz.2).continuousAt.continuousWithinAt)
    (fun z hz => (continuousAt_clog (m hz)).continuousWithinAt)
    (fun z hz => by rw [p092_l14.mp (E z hz.2),sub_zero,exp_log (slitPlane_ne_zero (m hz))])
    (show (x:ℂ) ∈ ofReal '' Ioi 0 ∩ U from ⟨⟨x,hx,rfl⟩,h⟩) ha
  dsimp only; rw [show F x-C = log x by unfold C; linear_combination e,
    ofReal_cpow hx.le,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne')]
abbrev PositiveAxisPowerBranch := @exercise_4_3_9

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04

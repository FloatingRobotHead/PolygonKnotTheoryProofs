import KnotRemanence
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv



namespace KnotRemanence.Oriented
open Set Filter Topology
open scoped Topology ContDiff
noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
abbrev Curve := AddCircle (1 : ℝ) → Point3

/-- A positive change of clock has an increasing degree-one lift. -/
def PositiveClock (e : AddCircle (1:ℝ) ≃ₜ AddCircle (1:ℝ)) : Prop :=
  ∃ f : ℝ → ℝ, StrictMono f ∧ (∀ t, f (t+1) = f t+1) ∧
    ∀ t : ℝ, e (t : AddCircle (1:ℝ)) = (f t : AddCircle (1:ℝ))

def SameOrientedType (K J : Curve) : Prop :=
  ∃ e : AddCircle (1:ℝ) ≃ₜ AddCircle (1:ℝ), PositiveClock e ∧ AmbientRelated K (J ∘ e)

def Invariant {G : Type*} (v : Curve → G) : Prop :=
  ∀ K J, IsEmbedding K → SameOrientedType K J → v K = v J

theorem same_of_ambient {K J : Curve} (h : AmbientRelated K J) : SameOrientedType K J :=
  ⟨Homeomorph.refl _, ⟨id, strictMono_id, fun _ => rfl, fun _ => rfl⟩, h⟩

def polygon {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Point3) : Curve :=
  letI : NeZero n := ⟨by omega⟩
  closedSource 1 0 (gridPolyline (cyclicSamples p) (1/(n:ℝ)))

/-- One smooth periodic knot shadow with all its transverse double points
listed exactly once. The marked crossings switch independently. A height
function at each cube vertex realizes that over/under assignment. -/
structure ClosedCrossingCube (m : ℕ) where
  count : ℕ
  shadow : ℝ → ProjectionPlane
  periodic : Function.Periodic shadow 1
  smooth : ContDiff ℝ ∞ shadow
  regular : ∀ t, deriv shadow t ≠ 0
  visit : Fin count × Bool → ℝ
  inPeriod : ∀ a, visit a ∈ Ico 0 1
  distinctVisits : Function.Injective visit
  paired : ∀ j, shadow (visit (j, false)) = shadow (visit (j, true))
  transverse : ∀ j,
    pullPlaneDet (deriv shadow (visit (j, false))) (deriv shadow (visit (j, true))) ≠ 0
  complete : ∀ s ∈ Ico 0 1, ∀ t ∈ Ico 0 1, s ≠ t → shadow s = shadow t →
    ∃ j e, s = visit (j, e) ∧ t = visit (j, !e)
  mark : Fin m ↪ Fin count
  height : Cube m → ℝ → ℝ
  heightPeriodic : ∀ b, Function.Periodic (height b) 1
  heightSmooth : ∀ b, ContDiff ℝ ∞ (height b)
  switched : ∀ b i,
    if b i then height b (visit (mark i, true)) < height b (visit (mark i, false))
    else height b (visit (mark i, false)) < height b (visit (mark i, true))
  fixedOver : Fin count → Bool
  fixed : ∀ b j, j ∉ range mark →
    if fixedOver j then height b (visit (j, true)) < height b (visit (j, false))
    else height b (visit (j, false)) < height b (visit (j, true))


def resolved {m : ℕ} (C : ClosedCrossingCube m) (b : Cube m) : Curve :=
  closedSource 1 0 (fun t => pullPoint (C.shadow t).1 (C.shadow t).2 (C.height b t))

def unknot : Curve := closedSource 1 0 (fun t =>
  pullPoint (Real.cos (2*Real.pi*t)) (Real.sin (2*Real.pi*t)) 0)

def system (d : ℕ) : ResolutionSystem Curve (ClosedCrossingCube (d+1)) d :=
  ⟨unknot, resolved⟩

/-- A detecting inscription and compatible insertions of one vertex at each step. -/
def DetectionWithPadding {G : Type*} (d : ℕ) (v : Curve → G) (γ : ℝ → Point3) : Prop :=
    ∃ (n : ℕ) (hn : 3 ≤ n), n ≤ 4*d ∧
      ∃ u : (k : ℕ) → Fin (n+k) → ℝ,
        (∀ k, u k ∈ orderedParameterChamber (n+k) 0 1) ∧
        (∀ k, range (u k) ⊆ range (u (k+1))) ∧
        (∀ k, (numberedPolygon (by omega : 3 ≤ n+k) (γ ∘ u k)).HasSimpleEdges) ∧
        (∀ k, SameOrientedType (polygon hn (γ ∘ u 0)) (polygon (by omega) (γ ∘ u k))) ∧
        v (polygon hn (γ ∘ u 0)) ≠ v unknot

/-- The oriented theorem, with no nonplanarity premise on the source. -/
def Manuscript4d {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G) : Prop :=
  1 ≤ d → Invariant v → HasOrder (system d) v →
  ∀ γ : ℝ → Point3, Function.Periodic γ 1 → InjOn γ (Ico 0 1) →
    (∀ i t, AnalyticAt ℝ (fun s => γ s i) t) → (∀ t, sourceVelocity γ t ≠ 0) →
    v (closedSource 1 0 γ) ≠ v unknot →
    DetectionWithPadding d v γ

theorem generic_oriented_approximation
    (γ v : ℝ → Point3) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) (hper : Function.Periodic γ 1)
    (hi : InjOn γ (Ico 0 1)) (hd : ∀ t, HasDerivAt γ (v t) t) (hv : Continuous v)
    (hreg : ∀ t, v t ≠ 0) :
    ∃ (n : ℕ) (hn : 4 ≤ n) (u : Fin n → ℝ), u ∈ orderedParameterChamber n 0 1 ∧
      u ∉ coplanarityWalls γ n ∧ AmbientRelated (closedSource 1 0 γ)
        (polygon (by omega) (fun i => γ (u i))) := by
  have hL : 0 < 1 := Fact.out
  obtain ⟨n,h,ε,hn,hh,hε,hlen,happrox⟩ :=
    fine_grid_ambient_approximation 1 γ v hper hi hd hv hreg
  letI : NeZero n := ⟨by omega⟩
  let mesh (i : Fin n) := (i.val:ℝ)*h
  let O := orderedParameterChamber n 0 1 ∩
    {u | ∀ i : Fin n, ‖γ (u i)-γ (mesh i)‖ < ε}
  have hcon : Continuous γ := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hopen : IsOpen O := by
    apply (orderedParameterChamber_open n 0 1).inter
    change IsOpen {u : Fin n → ℝ | ∀ i, ‖γ (u i)-γ (mesh i)‖ < ε}
    have he : {u : Fin n → ℝ | ∀ i, ‖γ (u i)-γ (mesh i)‖ < ε} =
        ⋂ i : Fin n, {u : Fin n → ℝ | ‖γ (u i)-γ (mesh i)‖ < ε} := by ext u; simp
    rw [he]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt
      (((hcon.comp (continuous_apply i)).sub continuous_const).norm) continuous_const)
  have hO : O.Nonempty := by
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Fin n, ‖γ (mesh i+t)-γ (mesh i)‖ < ε := by
      apply eventually_all.mpr
      intro i
      have hc : Continuous (fun t : ℝ => ‖γ (mesh i+t)-γ (mesh i)‖) :=
        ((hcon.comp (continuous_const.add continuous_id)).sub continuous_const).norm
      exact hc.continuousAt (x := 0) (Iio_mem_nhds (by simpa using hε))
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnear
    let t := min δ h/2
    have ht : 0 < t := by dsimp [t]; positivity
    have htd : t < δ := (half_lt_self (lt_min hδ hh)).trans_le (min_le_left _ _)
    have hth : t < h := (half_lt_self (lt_min hδ hh)).trans_le (min_le_right _ _)
    refine ⟨fun i => mesh i+t,⟨?_,?_⟩,hball (by simpa [Real.dist_eq,abs_of_pos ht] using htd)⟩
    · intro i j hij
      have hlt : (i.val:ℝ) < (j.val:ℝ) := by
        have h : i.val < j.val := hij
        exact_mod_cast h
      dsimp [mesh]
      linarith [mul_lt_mul_of_pos_right hlt hh]
    · intro i
      have h₀ : 0 ≤ mesh i := mul_nonneg (Nat.cast_nonneg _) hh.le
      have hiN : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
      have he := mul_le_mul_of_nonneg_right hiN hh.le
      exact ⟨by linarith,by dsimp [mesh]; linarith [hlen]⟩
  have hdense := (nonplanar_coplanarityWalls_closed_dense_compl γ hγ hplane n).2
  obtain ⟨u,hu,hw⟩ := hdense.inter_open_nonempty O hopen hO
  have he : ∀ k ≤ n, ‖cyclicSamples (fun i => γ (u i)) k-γ ((k:ℝ)*h)‖ ≤ ε := by
    intro k hk
    rcases lt_or_eq_of_le hk with hlt | he'
    · let i : Fin n := ⟨k,hlt⟩
      change ‖cyclicSamples (fun i => γ (u i)) i.val-γ (mesh i)‖ ≤ ε
      rw [cyclicSamples_value]
      exact (hu.2 i).le
    · subst k
      rw [hlen,cyclicSamples_period_end]
      have hn0 : γ 1 = γ 0 := by simpa using hper 0
      rw [hn0]
      have he := (hu.2 (0 : Fin n)).le
      simpa [cyclicSamples,mesh] using he
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have eh : 1/(n:ℝ) = h := (div_eq_iff hpos.ne').mpr (by linarith [mul_comm h (n:ℝ)])
  refine ⟨n,hn,u,hu.1,hw,?_⟩
  unfold polygon
  rw [eh]
  exact happrox _ (cyclicSamples_period_end _) he

theorem oriented_witness {G : Type*} (v : Curve → G) (hv : Invariant v)
    (γ vel : ℝ → Point3) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) (hper : Function.Periodic γ 1)
    (hi : InjOn γ (Ico 0 1)) (hd : ∀ t, HasDerivAt γ (vel t) t)
    (hc : Continuous vel) (hr : ∀ t, vel t ≠ 0) (hs : v (closedSource 1 0 γ) ≠ v unknot) :
    ∃ (n : ℕ) (hn : 3 ≤ n) (u : Fin n → ℝ), u ∈ orderedParameterChamber n 0 1 ∧
      u ∉ coplanarityWalls γ n ∧ VertexGeneralPosition (γ ∘ u) ∧
      v (polygon hn (γ ∘ u)) ≠ v unknot := by
  obtain ⟨n,hn,u,hu,hw,rel⟩ := generic_oriented_approximation γ vel hγ hplane hper hi hd hc hr
  have emb := closedSource_isClosedEmbedding 1 0 γ
    (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
    (by simpa using (hper 0).symm) (by simpa using hi)
  exact ⟨n,by omega,u,hu,hw,vertexGeneralPosition_of_off_walls γ u hn hw,
    fun eq => hs ((hv _ _ emb.isEmbedding (same_of_ambient rel)).trans eq)⟩

noncomputable local instance {n r : ℕ} (D : IndependentDeletion (Fin n) r) :
    Fintype (DeletionGaussLabel D) := Fintype.ofFinite _

def deletionCurve {n r : ℕ} (hn : 5 ≤ n) (D : IndependentDeletion (Fin n) r)
    (p : Fin n → Point3) (x : Cube r) : Curve :=
  if x = zeroCube r then polygon (by omega) p else
    polygon (D.three_vertices_remain (by simpa using hn) x)
      (fun i => p (D.retainedIndexOrder x i).val)

def BoundedPolygonGaussFormula {G : Type*} [AddCommGroup G]
    (d : ℕ) (v : Curve → G) (weight : ArrowShape → G) : Prop :=
  ∀ {n r : ℕ} (hn : 5 ≤ n) (D : IndependentDeletion (Fin n) r)
    (hrot : D.next = finRotate n)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (t : ℝ),
    VertexGeneralPosition (p t) → D.RegularGaussSlice p hp N j hj t →
    ∀ x (B : DiagramData (DeletionGaussLabel D)),
      (D.gaussMotion p hp N j hj).Represents D.gaussPool t x B →
      v (deletionCurve hn D (p t) x) = shapeValue weight d B

/-- The exact minimality premise among generic, cyclically ordered polygons. -/
def SmallerOrderedValuesZero {G : Type*} [Zero G] (γ : ℝ → Point3) (a b : ℝ)
    (v : Curve → G) (n : ℕ) : Prop :=
  ∀ m (hm : 3 ≤ m), m < n → ∀ w : Fin m → ℝ,
    w ∈ orderedParameterChamber m a b → w ∉ coplanarityWalls γ m →
    VertexGeneralPosition (fun i => γ (w i)) →
    v (polygon hm (fun i => γ (w i))) = 0

theorem orderedDeletion_value_zero {G : Type*} [Zero G] {n r : ℕ}
    (γ : ℝ → Point3) (a b : ℝ) (v : Curve → G)
    (small : SmallerOrderedValuesZero γ a b v n)
    (u : Fin n → ℝ) (hu : u ∈ orderedParameterChamber n a b)
    (hw : u ∉ coplanarityWalls γ n)
    (D : IndependentDeletion (Fin n) r) (hrot : D.next = finRotate n) (hn : 5 ≤ n)
    (x : Cube r) (hx : x ≠ zeroCube r) :
    v (deletionCurve hn D (γ ∘ u) x) = 0 := by
  rw [deletionCurve, ite_eq_right hx]
  let emb := fun i => (D.retainedIndexOrder x i).val
  have mono : StrictMono emb := D.retainedIndexOrder_strictMono x
  apply small _ _ (by simpa using D.vertices_strictly_smaller x hx) (u ∘ emb)
    ⟨hu.1.comp mono, fun i => hu.2 (emb i)⟩
  · rintro ⟨q,hq,hz⟩
    exact hw ⟨emb ∘ q,mono.injective.comp hq,hz⟩
  · exact (vertexGeneralPosition_of_off_walls γ u (by omega) hw).restrict emb mono.injective

/-- At every transverse crossing, abundance of deletions follows after
rotating the two protected edges for the selection procedure. The smaller
states are checked against ordered-source minimality. -/
theorem oriented_crossing_cancellation {G : Type*} [AddCommGroup G]
    {n d : ℕ} (hd : 1 ≤ d) (hn : 4*d < n)
    (γ : ℝ → Point3) (u : ℝ → Fin n → ℝ) (a b τ : ℝ)
    (hp : ∀ i, Continuous (fun t => γ (u t i)))
    (hinj : Function.Injective (fun i => γ (u τ i)))
    (hb : u τ ∉ badConfigurations γ n)
    (hoff : ∀ᶠ t in 𝓝 τ, t ≠ τ → u t ∉ coplanarityWalls γ n)
    (P : CyclicPolygon (Fin n) Point3) (hP : P.next = finRotate n)
    (e : PolygonCrossingEvent P (fun t i => γ (u t i)) τ)
    (v : Curve → G) (weight : ArrowShape → G)
    (formula : BoundedPolygonGaussFormula d v weight)
    (small : SmallerOrderedValuesZero γ a b v n) :
    ∃ U ∈ 𝓝 τ, ∀ t ∈ U, ∀ w ∈ U, t ≠ τ → w ≠ τ →
      u t ∈ orderedParameterChamber n a b → u w ∈ orderedParameterChamber n a b →
      v (polygon (show 3 ≤ n by omega) (fun i => γ (u t i))) =
        v (polygon (show 3 ≤ n by omega) (fun i => γ (u w i))) := by
  let hn3 : 3 ≤ n := by omega
  have hn5 : 5 ≤ n := by omega
  obtain ⟨r,hr,D,hD,hl,hln,hR,hRn⟩ := arbitrary_protected_selection hd hn
    (P.withPoints (fun i => γ (u τ i))) hP e.nonadjacent
  have hrot : D.next = finRotate n := hD.trans hP
  obtain ⟨N,j,hj,U,hU,hregular,marked,_,hC⟩ := e.exists_deletion_gauss P γ u τ hp hinj hb hoff D
    hD hrot hn5 hl hln hR hRn
  let V := U ∩ {t | t ≠ τ → u t ∉ coplanarityWalls γ n}
  refine ⟨V,inter_mem hU hoff,?_⟩
  intro t ht w hw htτ hwτ htD hwD
  have htW := ht.2 htτ
  have hwW := hw.2 hwτ
  let plus (x : Cube r) := v (deletionCurve hn5 D (γ ∘ u t) x)
  let minus (x : Cube r) := v (deletionCurve hn5 D (γ ∘ u w) x)
  have hgp (s : ℝ) (hs : u s ∉ coplanarityWalls γ n) :
      VertexGeneralPosition (fun i => γ (u s i)) :=
    vertexGeneralPosition_of_off_walls γ (u s) (by omega) hs
  obtain ⟨C,_,hplus,hminus⟩ := hC t ht.1 w hw.1
  have hpval (x : Cube r) : plus x = shapeValue weight d (C.plus.diagram x) :=
    formula hn5 D hrot _ hp N j hj t (hgp t htW) (hregular t ht.1) x _ (hplus x)
  have hmval (x : Cube r) : minus x = shapeValue weight d (C.minus.diagram x) :=
    formula hn5 D hrot _ hp N j hj w (hgp w hwW) (hregular w hw.1) x _ (hminus x)
  have hz : altSum r (fun x => plus x-minus x) = 0 := by
    simpa only [hpval,hmval,shapeValue] using shape_formula_jump_cancels C weight hr
  have hzero := origin_eq_zero_of_cancellation _ hz (by
    intro x hx
    have ht0 : plus x = 0 :=
      orderedDeletion_value_zero γ a b v small _ htD htW D hrot hn5 x hx
    have hw0 : minus x = 0 :=
      orderedDeletion_value_zero γ a b v small _ hwD hwW D hrot hn5 x hx
    rw [ht0,hw0,sub_self])
  simpa [plus,minus,deletionCurve,Function.comp_def] using sub_eq_zero.mp hzero


/-- The same ambient motion carries corresponding points of the two directed edge lists. -/
theorem ambient_polygon {n : ℕ} (hn : 3 ≤ n) (p q : Fin n → Point3)
    (rel : AmbientRelated (numberedPolygon hn p).realization (numberedPolygon hn q).realization) :
    AmbientRelated (polygon hn p) (polygon hn q) := by
  obtain ⟨H,hh⟩ := rel
  refine ⟨H, fun x => ?_⟩
  letI : NeZero n := ⟨by omega⟩
  let t := (AddCircle.equivIco (1:ℝ) 0 x : ℝ)
  let h := 1/(n:ℝ)
  have hp : 0 < h := by dsimp [h]; positivity
  have ht : t ∈ Ico 0 1 := by simpa [t] using (AddCircle.equivIco (1:ℝ) 0 x).property
  let k := ⌊t/h⌋₊
  have hfloor := (Nat.floor_eq_iff (div_nonneg ht.1 hp.le)).mp (show ⌊t/h⌋₊ = k from rfl)
  have hk : k < n := by
    apply (Nat.floor_lt (div_nonneg ht.1 hp.le)).mpr
    apply (div_lt_iff₀ hp).mpr
    simpa [h, (by exact_mod_cast (show n ≠ 0 by omega) : (n:ℝ) ≠ 0)] using ht.2
  let i : Fin n := ⟨k,hk⟩
  let z := (t-(k:ℝ)*h)/h
  have hz : z ∈ Icc 0 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr ((le_div_iff₀ hp).mp hfloor.1)) hp.le
    · apply (div_le_iff₀ hp).mpr
      have hb := (div_lt_iff₀ hp).mp hfloor.2
      linarith
  let y := Quotient.mk (cyclicEdgeSetoid (finRotate n)) (i,(⟨z,hz⟩ : unitInterval))
  have ev (r : Fin n → Point3) : polygon hn r x = (numberedPolygon hn r).realization y := by
    change AffineMap.lineMap (cyclicSamples r i.val) (cyclicSamples r (i.val+1)) z = _
    rw [cyclicSamples_value,cyclicSamples_next]
    rfl
  rw [ev p,ev q]
  exact hh y

/-- Extend an invariant from embeddings to arbitrary circle maps by zero elsewhere. -/
def extended {G : Type*} [Zero G] (v : Curve → G) (K : Curve) : G := by
  classical exact if IsEmbedding K then v K else 0

theorem extended_ambient {G : Type*} [Zero G] (v : Curve → G) (hv : Invariant v)
    {K J : Curve} (h : AmbientRelated K J) : extended v K = extended v J := by
  by_cases hk : IsEmbedding K
  · simpa [extended,hk,ambientRelated_isEmbedding h hk] using hv K J hk (same_of_ambient h)
  · have hj : ¬ IsEmbedding J := fun hj => hk (ambientRelated_isEmbedding (ambientRelated_symm h) hj)
    simp [extended,hk,hj]

/-- The value of a minimal large witness survives every coordinate step of
the certified motion. At a wall the local Gauss cancellation supplies the
missing equality between nearby regular values. -/
theorem coordinateStep_ordered_value_eq {G : Type*} [AddCommGroup G] {m n d : ℕ}
    (hd : 1 ≤ d) (hn : 4*d < n) (γ : ℝ → Point3)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (a b : ℝ) (hinj : InjOn γ (Ioo a b))
    (left right : Fin m) (j : Fin n) (anchors : (Fin m × Fin n) → ℝ)
    (hD : ∀ t, staircasePath left right anchors t ∈ orderedParameterChamber n a b)
    (hB : ∀ t, staircasePath left right anchors t ∉ badConfigurations γ n)
    (hC : ∀ k : Fin (n+1), corner left right k.val anchors ∉ coplanarityWalls γ n)
    (v : Curve → G) (hv : (∀ K J : Curve, AmbientRelated K J → v K = v J))
    (weight : ArrowShape → G) (formula : BoundedPolygonGaussFormula d v weight)
    (small : SmallerOrderedValuesZero γ a b v n) :
    v (polygon (show 3 ≤ n by omega) (fun i => γ (corner left right j.val anchors i))) =
      v (polygon (show 3 ≤ n by omega) (fun i => γ (corner left right (j.val+1) anchors i))) := by
  let u := coordinateStep left right j anchors
  let p (t : ℝ) (i : Fin n) := γ (u t i)
  let P := numberedPolygon (show 3 ≤ n by omega) (p 0)
  let value (t : unitInterval) := v (polygon (by omega) (p t))
  let W := pathWallTimes γ (coordinateStepPath left right j anchors)
  have hstart : corner left right j.val anchors ∉ coplanarityWalls γ n :=
    hC ⟨j.val,by omega⟩
  have hend : corner left right (j.val+1) anchors ∉ coplanarityWalls γ n :=
    hC ⟨j.val+1,by have := j.isLt; omega⟩
  have hW : W.Finite := coordinateStepPath_finite_wall_times γ hγ left right j anchors hstart
  have hw₀ : (0 : unitInterval) ∉ W := by
    unfold W pathWallTimes
    change (coordinateStepPath left right j anchors) 0 ∉ coplanarityWalls γ n
    rw [Path.source]
    exact hstart
  have hw₁ : (1 : unitInterval) ∉ W := by
    unfold W pathWallTimes
    change (coordinateStepPath left right j anchors) 1 ∉ coplanarityWalls γ n
    rw [Path.target]
    exact hend
  have hcont : Continuous γ := continuous_pi (fun i =>
    continuous_iff_continuousAt.mpr (fun t => (hγ i t).continuousAt))
  have huc : Continuous u := coordinateStep_continuous left right j anchors
  have hp (i : Fin n) : Continuous (fun t => p t i) :=
    hcont.comp ((continuous_apply i).comp huc)
  have huD (t : unitInterval) : u t ∈ orderedParameterChamber n a b := by
    obtain ⟨r,hr⟩ := coordinateStep_mem_staircase left right anchors j t.val t.property
    change staircasePath left right anchors r = u t at hr
    rw [← hr]
    exact hD r
  have hinj' (t : unitInterval) : Function.Injective (p t) := by
    intro i k h
    exact (huD t).1.injective (hinj ((huD t).2 i) ((huD t).2 k) h)
  have hval : value 0 = value 1 := by
    apply wall_free_value_gluing value W hW _ hw₀ hw₁
    intro t
    obtain ⟨z,hz⟩ := coordinateStep_mem_staircase left right anchors j t.val t.property
    have htB : u t ∉ badConfigurations γ n := by
      change staircasePath left right anchors z = u t at hz
      rw [← hz]
      exact hB z
    have hder (q : Fin 4 → Fin n) (hq : Function.Injective q)
        (hzero : configurationVolume γ q (u t) = 0) :
        ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt (fun s => configurationVolume γ q (u s)) c t := by
      exact ⟨_,stepVolume_event_derivative_ne_zero γ left right j anchors hstart q hq t.val htB hzero,
        stepVolume_hasDerivAt γ hγ left right j anchors q t.val⟩
    have hoff := eventual_off_walls_of_transverse_zeros γ u t.val
      (fun q => ((continuous_configurationVolume γ hγ q).comp huc).continuousAt) hder
    have hE := regular_polygon_event P (by omega) γ u t.val hγ huc (hinj' t) htB hder
    dsimp only at hE
    rcases hE with hstable | hEvent
    · let U : Set ℝ := {s | AmbientRelated (P.withPoints (p t)).realization
          (P.withPoints (p s)).realization}
      refine ⟨Subtype.val ⁻¹' U,continuous_subtype_val.continuousAt hstable,?_⟩
      intro s hs w hw _ _
      have hs' := ambient_polygon (by omega) (p t) (p s) hs
      have hw' := ambient_polygon (by omega) (p t) (p w) hw
      exact (hv _ _ hs').symm.trans (hv _ _ hw')
    · obtain ⟨event⟩ := hEvent
      obtain ⟨U,hU,hh⟩ := oriented_crossing_cancellation hd hn γ u a b t.val hp
        (hinj' t) htB hoff P rfl event v weight formula small
      refine ⟨Subtype.val ⁻¹' U,continuous_subtype_val.continuousAt hU,?_⟩
      intro s hs w hw hsW hwW
      have htW : t ∈ W := by
        have hnotsimple : u t ∈ coplanarityWalls γ n := by
          obtain ⟨x,hL,hR⟩ := event.collision
          let q : Fin 4 → Fin n := ![event.left,P.next event.left,event.right,P.next event.right]
          exact ⟨q,(P.withPoints (p t)).nonadjacent_indices_injective event.nonadjacent,
            (P.withPoints (p t)).collision_zero_volume γ (u t) rfl event.left event.right x hL hR⟩
        exact hnotsimple
      have hsne : s.val ≠ t.val := fun h => hsW (Subtype.ext h ▸ htW)
      have hwne : w.val ≠ t.val := fun h => hwW (Subtype.ext h ▸ htW)
      exact hh s hs w hw hsne hwne (huD s) (huD w)
  have h₀ : u 0 = corner left right j.val anchors := (coordinateStepPath left right j anchors).source
  have h₁ : u 1 = corner left right (j.val+1) anchors := (coordinateStepPath left right j anchors).target
  change v (polygon (show 3 ≤ n by omega) (fun i => γ (u 0 i))) =
    v (polygon (show 3 ≤ n by omega) (fun i => γ (u 1 i))) at hval
  rw [h₀,h₁] at hval
  exact hval

theorem motion_value_eq {G : Type*} [AddCommGroup G] {n d : ℕ}
    (hd : 1 ≤ d) (hn : 4*d < n) (γ : ℝ → Point3)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (a b : ℝ) (hinj : InjOn γ (Ioo a b))
    (v : Curve → G) (hv : (∀ K J : Curve, AmbientRelated K J → v K = v J))
    (weight : ArrowShape → G) (formula : BoundedPolygonGaussFormula d v weight)
    (small : SmallerOrderedValuesZero γ a b v n)
    {x y : Fin n → ℝ} (M : SourceMotion γ (orderedParameterChamber n a b) x y) :
    v (polygon (show 3 ≤ n by omega) (fun i => γ (x i))) =
      v (polygon (show 3 ≤ n by omega) (fun i => γ (y i))) := by
  let value (u : Fin n → ℝ) := v (polygon (show 3 ≤ n by omega) (fun i => γ (u i)))
  change value x = value y
  induction M with
  | wallFree p _ hW =>
    let p₀ (t : unitInterval) (i : Fin n) := γ (p t i)
    let P := numberedPolygon (show 3 ≤ n by omega) (p₀ 0)
    have hc : Continuous γ := continuous_pi (fun i =>
      continuous_iff_continuousAt.mpr (fun t => (hγ i t).continuousAt))
    have hp (i : Fin n) : Continuous (fun t => p₀ t i) :=
      hc.comp ((continuous_apply i).comp p.continuous)
    have hs (t : unitInterval) : (P.withPoints (p₀ t)).HasSimpleEdges :=
      (P.withPoints (p₀ t)).simple_edges_of_general_position
        (vertexGeneralPosition_of_off_walls γ (p t) (by omega) (hW t))
    obtain ⟨H,hH⟩ := P.simple_motion_extends_ambient p₀ hp hs
    have ht := ambient_polygon (by omega) (p₀ 0) (p₀ 1) ⟨H,hH 1⟩
    have he := hv _ _ ht
    change value (p 0) = value (p 1) at he
    simpa using he
  | staircase left right anchors hD hB hC =>
    have he (j : Fin n) : value (corner left right j.val anchors) =
        value (corner left right (j.val+1) anchors) :=
      coordinateStep_ordered_value_eq hd hn γ hγ a b hinj left right j anchors hD hB hC v hv
        weight formula small
    have hc : ∀ k ≤ n, value (corner left right 0 anchors) = value (corner left right k anchors) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans (he ⟨k,by omega⟩)
    simpa only [corner_zero,corner_end] using hc n le_rfl
  | trans _ _ ih ih' => exact ih.trans ih'

/-- The minimality argument runs on generic polygons in the increasing
source chamber. Smaller deletion witnesses qualify in the same chamber. -/
theorem ordered_4d_compression {G : Type*} [AddCommGroup G] {d : ℕ}
    (hd : 1 ≤ d) (γ : ℝ → Point3) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) (a b : ℝ) (hi : InjOn γ (Ioo a b))
    (hr : ∀ x ∈ Ioo a b, sourceVelocity γ x ≠ 0)
    (v : Curve → G) (hv : (∀ K J : Curve, AmbientRelated K J → v K = v J)) (weight : ArrowShape → G)
    (formula : BoundedPolygonGaussFormula d v weight)
    (zeroEnd : ∀ n, 5 ≤ n → ∃ (h₃ : 3 ≤ n) (u : Fin n → ℝ),
      u ∈ orderedParameterChamber n a b ∧ u ∉ coplanarityWalls γ n ∧
      v (polygon h₃ (fun i => γ (u i))) = 0)
    (witness : ∃ (n : ℕ) (hn : 3 ≤ n) (u : Fin n → ℝ),
      u ∈ orderedParameterChamber n a b ∧ u ∉ coplanarityWalls γ n ∧
      VertexGeneralPosition (fun i => γ (u i)) ∧
      v (polygon hn (fun i => γ (u i))) ≠ 0) :
    ∃ (n : ℕ) (hn : 3 ≤ n) (u : Fin n → ℝ), n ≤ 4*d ∧
      u ∈ orderedParameterChamber n a b ∧ u ∉ coplanarityWalls γ n ∧
      VertexGeneralPosition (fun i => γ (u i)) ∧
      v (polygon hn (fun i => γ (u i))) ≠ 0 := by
  classical
  let n := Nat.find witness
  obtain ⟨hn,u,hu,hw,hgp,hvne⟩ := Nat.find_spec witness
  by_cases hbound : n ≤ 4*d
  · exact ⟨n,hn,u,hbound,hu,hw,hgp,hvne⟩
  have hlarge : 4*d < n := lt_of_not_ge hbound
  have hsmall : SmallerOrderedValuesZero γ a b v n := by
    intro m hm hmn w hw hW hgp
    by_contra hne
    exact Nat.find_min witness hmn ⟨hm,w,hw,hW,hgp,hne⟩
  obtain ⟨hm,w,hw',hW,hzero⟩ := zeroEnd n (by omega)
  obtain ⟨M⟩ := ordered_fixed_source_motion (n := n) (by omega)
    γ hγ hplane a b hi hr u w hu hw' hw hW
  exact (hvne ((motion_value_eq hd hlarge γ hγ a b hi v hv weight formula hsmall M).trans hzero)).elim



theorem same_trans {K J P : Curve} (h : SameOrientedType K J) (h' : SameOrientedType J P) :
    SameOrientedType K P := by
  obtain ⟨e,⟨f,hf,hf1,hfe⟩,F,hF⟩ := h
  obtain ⟨e',⟨g,hg,hg1,hge⟩,G,hG⟩ := h'
  refine ⟨e.trans e', ⟨g ∘ f,hg.comp hf,fun t => ?_,fun t => ?_⟩, F.trans G,fun x => ?_⟩
  · simp only [Function.comp_apply,hf1,hg1]
  · change e' (e (t : AddCircle (1:ℝ))) = _
    rw [hfe,hge]
    rfl
  · change G.homeomorph 1 (F.homeomorph 1 (K x)) = _
    rw [hF]
    exact hG (e x)

theorem embedding_iff_of_same {K J : Curve} (h : SameOrientedType K J) :
    IsEmbedding K ↔ IsEmbedding J := by
  obtain ⟨e,_,he⟩ := h
  constructor
  · intro hk
    have hh := (ambientRelated_isEmbedding he hk).comp e.symm.isEmbedding
    simpa [Function.comp_assoc] using hh
  · intro hj
    exact ambientRelated_isEmbedding (ambientRelated_symm he) (hj.comp e.isEmbedding)

theorem extended_same {G : Type*} [Zero G] (v : Curve → G) (hv : Invariant v)
    {K J : Curve} (h : SameOrientedType K J) : extended v K = extended v J := by
  have he := embedding_iff_of_same h
  by_cases hk : IsEmbedding K
  · simpa [extended,hk,he.mp hk] using hv K J hk h
  · have hj : ¬ IsEmbedding J := fun hj => hk (he.mpr hj)
    simp [extended,hk,hj]

/-- Glue a strictly increasing traversal of the unit interval to a positive circle clock. -/
theorem clock_of_interval (g : ℝ → ℝ) (hc : Continuous g) (hm : StrictMono g)
    (h0 : g 0 = 0) (h1 : g 1 = 1) :
    ∃ e : AddCircle (1:ℝ) ≃ₜ AddCircle (1:ℝ), PositiveClock e ∧
      ∀ x : ℝ, x ∈ Ico 0 1 → e (x : AddCircle (1:ℝ)) = (g x : AddCircle (1:ℝ)) := by
  let A := AddCircle (1:ℝ)
  let f : A → A := AddCircle.liftIco 1 0 (fun t => (g t : A))
  have eval (x : ℝ) (hx : x ∈ Ico 0 1) : f (x : A) = (g x : A) :=
    AddCircle.liftIco_zero_coe_apply hx
  have c : Continuous f := AddCircle.liftIco_zero_continuous (by rw [h0,h1]; exact (AddCircle.coe_period (1:ℝ)).symm)
    (((AddCircle.continuous_mk' (1:ℝ)).comp hc).continuousOn)
  have mem {x : ℝ} (hx : x ∈ Ico 0 1) : g x ∈ Ico 0 1 :=
    ⟨h0 ▸ hm.monotone hx.1,h1 ▸ hm hx.2⟩
  have inj : Function.Injective f := by
    intro x y he
    let a := AddCircle.equivIco (1:ℝ) 0 x
    let b := AddCircle.equivIco (1:ℝ) 0 y
    have ha : a.val ∈ Ico 0 1 := by simpa using a.property
    have hb : b.val ∈ Ico 0 1 := by simpa using b.property
    have ea : (a.val : A) = x := AddCircle.coe_equivIco
    have eb : (b.val : A) = y := AddCircle.coe_equivIco
    rw [← ea,← eb,eval _ ha,eval _ hb] at he
    have eq := hm.injective ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (a := 0) (by simpa using mem ha) (by simpa using mem hb)).mp he)
    exact ea.symm.trans ((congrArg (fun t : ℝ => (t : A)) eq).trans eb)
  have sur : Function.Surjective f := by
    intro y
    let a := AddCircle.equivIco (1:ℝ) 0 y
    have ha : a.val ∈ Ico 0 1 := by simpa using a.property
    have has : a.val ∈ Icc (g 0) (g 1) := by rw [h0,h1]; exact Ico_subset_Icc_self ha
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn has
    have ht' : t < 1 := hm.lt_iff_lt.mp (by rw [eq,h1]; exact ha.2)
    exact ⟨(t : A), (eval _ ⟨ht.1,ht'⟩).trans ((congrArg (fun x : ℝ => (x : A)) eq).trans AddCircle.coe_equivIco)⟩
  let e := c.isClosedEmbedding inj |>.isEmbedding.toHomeomorphOfSurjective sur
  refine ⟨e,?_,eval⟩
  let lift := fun t : ℝ => (⌊t⌋ : ℝ) + g (Int.fract t)
  have fr (t : ℝ) : Int.fract t ∈ Ico 0 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  refine ⟨lift,?_,?_,?_⟩
  · intro a b hab
    by_cases eq : ⌊a⌋ = ⌊b⌋
    · have lt : Int.fract a < Int.fract b := by
        rw [← Int.self_sub_floor,← Int.self_sub_floor,eq]
        linarith
      simp only [lift,eq,add_lt_add_iff_left,hm.lt_iff_lt,lt]
    · have le : ⌊a⌋ + 1 ≤ ⌊b⌋ := by have := Int.floor_mono hab.le; omega
      have lr : (⌊a⌋ : ℝ) + 1 ≤ ⌊b⌋ := by exact_mod_cast le
      dsimp [lift]
      linarith [(mem (fr a)).2,(mem (fr b)).1]
  · intro t
    simp [lift,Int.floor_add_one,Int.fract_add_one]
    <;> ring
  · intro t
    change f (t : A) = (lift t : A)
    rw [← AddCircle.coe_fract t,eval _ (fr t)]
    have hz : (((⌊t⌋ : ℤ) : ℝ) : AddCircle (1:ℝ)) = 0 := by
      have h := AddCircle.coe_zsmul (p := (1:ℝ)) (n := ⌊t⌋) (x := (1:ℝ))
      simpa [zsmul_eq_mul, AddCircle.coe_period] using h
    simp [lift,AddCircle.coe_add,hz]

/-- Splitting the closing edge at its midpoint changes only the speed of traversal. -/
def MidpointSubdivision : Prop :=
  ∀ {k : ℕ} (hn : 3 ≤ k+1) (p : Fin (k+1) → Point3),
    (numberedPolygon hn p).HasSimpleEdges →
    SameOrientedType (polygon hn p) (polygon (by omega)
      (Fin.snoc p (AffineMap.lineMap (p (Fin.last k)) (p 0) (1/2 : ℝ))))


private theorem polygon_cell {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Point3)
    (i : Fin n) (s : ℝ) (hs : s ∈ Ico 0 1) :
    polygon hn p ((((i.val:ℝ)+s)/n : ℝ) : AddCircle (1:ℝ)) =
      AffineMap.lineMap (p i) (p (finRotate n i)) s := by
  letI : NeZero n := ⟨by omega⟩
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have mem : ((i.val:ℝ)+s)/n ∈ Ico 0 1 :=
    ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hs.1) hn0.le,
      (div_lt_one hn0).mpr (by linarith [hs.2])⟩
  unfold polygon closedSource
  rw [AddCircle.liftIco_zero_coe_apply mem]
  rw [gridPolyline_on_cell _ (one_div_pos.mpr hn0) i.val]
  · rw [cyclicSamples_value,cyclicSamples_next]
    congr 1
    field_simp
    <;> ring
  · constructor <;> push_cast <;> field_simp <;> linarith [hs.1,hs.2]

theorem midpoint_subdivision : MidpointSubdivision := by
  intro k hn p _
  let N : ℝ := k+1
  have hN : 0<N := by dsimp [N]; positivity
  have hD : 0<N+1 := by linarith
  let g := fun t : ℝ => (N*t + max 0 (N*t-k))/(N+1)
  have inc : StrictMono g := by
    intro a b h
    have h' := mul_lt_mul_of_pos_left h hN
    exact (div_lt_div_iff_of_pos_right hD).mpr
      (add_lt_add_of_lt_of_le h' (max_le_max_left _ (by linarith)))
  have z : g 0 = 0 := by simp [g]
  have one : g 1 = 1 := by dsimp [g,N]; rw [max_eq_right (by linarith)]; field_simp; ring
  obtain ⟨e,pos,ev⟩ := clock_of_interval g (by dsimp [g]; fun_prop) inc z one
  refine ⟨e,pos,AmbientIsotopy.refl _,fun x => ?_⟩
  let t := (AddCircle.equivIco (1:ℝ) 0 x).val
  have ht : t ∈ Ico 0 1 := by simpa [t] using (AddCircle.equivIco (1:ℝ) 0 x).property
  have eqx : (t : AddCircle (1:ℝ)) = x := AddCircle.coe_equivIco
  change polygon hn p x = polygon _ _ (e x)
  rw [← eqx,ev t ht]
  let j := ⌊N*t⌋₊
  have hj := (Nat.floor_eq_iff (mul_nonneg hN.le ht.1)).mp (show ⌊N*t⌋₊=j from rfl)
  have jlt : j < k+1 := by
    apply (Nat.floor_lt (mul_nonneg hN.le ht.1)).mpr
    have := mul_lt_mul_of_pos_left ht.2 hN
    simpa [N] using this
  let i : Fin (k+1) := ⟨j,jlt⟩
  let s := N*t-j
  have hs : s ∈ Ico 0 1 := ⟨by dsimp [s]; linarith [hj.1],by dsimp [s]; linarith [hj.2]⟩
  have trep : t = (i.val+s)/(k+1:ℕ) := by
    apply (eq_div_iff (by positivity)).mpr
    dsimp [i,s,N]; push_cast; ring
  have old := polygon_cell hn p i s hs
  rw [← trep] at old
  rw [old]
  let M := AffineMap.lineMap (p (Fin.last k)) (p 0) (1/2:ℝ)
  let q : Fin (k+2) → Point3 := Fin.snoc p M
  have new (a : Fin (k+2)) (b : ℝ) (hb : b ∈ Ico 0 1)
      (hg : g t = (a.val+b)/(k+2:ℕ)) :
      polygon (by omega) q (g t : AddCircle (1:ℝ)) =
        AffineMap.lineMap (q a) (q (finRotate _ a)) b := by
    rw [hg]; exact polygon_cell _ _ _ _ hb
  change _ = polygon (by omega) q _
  by_cases early : j < k
  · have ej : (j:ℝ)+1 ≤ k := by exact_mod_cast early
    have gt : N*t-k ≤ 0 := by linarith [hj.2]
    rw [new i.castSucc s hs (by
      dsimp [g]; rw [max_eq_left gt]; dsimp [i,s,N]; push_cast; ring_nf)]
    have r : finRotate (k+2) i.castSucc = (finRotate (k+1) i).castSucc := by
      apply Fin.ext
      simp [finRotate_apply,Fin.val_add,Fin.val_one, Fin.ext_iff,i,
        Nat.mod_eq_of_lt (by omega : j+1<k+1),Nat.mod_eq_of_lt (by omega : j+1<k+2),
        Nat.mod_eq_of_lt (by omega : 1<k+1),Nat.mod_eq_of_lt (by omega : 1<k+2)]
    simp [r,q]
  · have ji : j=k := by omega
    have il : i=Fin.last k := Fin.ext ji
    have gpos : 0 ≤ N*t-k := by rw [← ji]; linarith [hj.1]
    rw [il,finRotate_old_last]
    by_cases half : s < 1/2
    · have hb : 2*s ∈ Ico 0 1 := ⟨by linarith [hs.1],by linarith⟩
      rw [new (Fin.last k).castSucc (2*s) hb (by
        dsimp [g]; rw [max_eq_right gpos]; dsimp [s,N]; rw [ji]; push_cast; ring_nf)]
      have r : finRotate (k+2) (Fin.last k).castSucc = Fin.last (k+1) := by
        apply Fin.ext
        simp [finRotate_apply,Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (by omega : k+1<k+2),
          Nat.mod_eq_of_lt (by omega : 1<k+2)]
      rw [r]
      simp only [q,Fin.snoc_castSucc,Fin.snoc_last,M,AffineMap.lineMap_apply_module]
      module
    · have hb : 2*s-1 ∈ Ico 0 1 := ⟨by linarith,by linarith [hs.2]⟩
      rw [new (Fin.last (k+1)) (2*s-1) hb (by
        dsimp [g]; rw [max_eq_right gpos]; dsimp [s,N]; rw [ji]; push_cast; ring_nf)]
      rw [finRotate_old_last]
      have qz : q 0 = p 0 := by
        change q (Fin.castSucc (0 : Fin (k+1))) = _
        simp [q]
      have qlast : q (Fin.last (k+1)) = M := by simp [q]
      rw [qlast]
      rw [qz]
      simp only [M,AffineMap.lineMap_apply_module]
      module

variable {k : ℕ}
theorem oriented_padding_radius (splitMid : MidpointSubdivision) (hn : 3 ≤ k+1) (p : Fin (k+1) → Point3)
    (hs : (numberedPolygon hn p).HasSimpleEdges) :
    ∃ ε > 0, ∀ c : Point3, ‖c-p (Fin.last k)‖ < ε →
      (∀ i : Fin (k+1), i ≠ Fin.last k → i ≠ 0 →
        trianglePlaneValue (p (Fin.last k)) (p 0) c (p i) ≠ 0) →
      (numberedPolygon (show 3 ≤ k+2 by omega) (Fin.snoc p c)).HasSimpleEdges ∧
      SameOrientedType (polygon hn p) (polygon (by omega) (Fin.snoc p c)) := by
  obtain ⟨ε,hε,sep⟩ := closingEdge_uniform_separation hn p hs
  refine ⟨ε,hε,?_⟩
  intro c hc hplane
  let a := Fin.last k
  let A := p a
  let B := p 0
  let M := AffineMap.lineMap A B (1/2 : ℝ)
  let C (s : unitInterval) := AffineMap.lineMap M c (s:ℝ)
  let q (s : unitInterval) : Fin (k+2) → Point3 := Fin.snoc p (C s)
  let N := numberedPolygon (show 3 ≤ k+2 by omega) (q 0)
  have hA0 : a ≠ (0 : Fin (k+1)) := by
    intro h
    have h₂ := congrArg Fin.val h
    simp [a] at h₂
    omega
  have hNext0 : finRotate (k+1) 0 ≠ a := by
    intro h
    have h' := congrArg Fin.val h
    have h01 : (finRotate (k+1) 0).val = 1 := by simp [Nat.mod_eq_of_lt (show 1<k+1 by omega)]
    rw [h01] at h'
    change 1 = k at h'
    omega
  have hNextNe0 (i : Fin (k+1)) (hi : i ≠ a) : finRotate (k+1) i ≠ 0 := by
    intro h
    exact hi ((finRotate _).injective (h.trans (finRotate_old_last k).symm))
  have hB0 : A ≠ B := hs.1.ne hA0
  have hother := hplane _ hNext0 (hNextNe0 0 hA0.symm)
  have allsimple (s : unitInterval) : (N.withPoints (q s)).HasSimpleEdges := by
    let H := C s
    obtain ⟨hH,hnear⟩ := closingTriangle_controlled A B c s
    have hp : ProperEdgeSplit A H B := closingTriangle_split A B c _ hB0 hother s
    have hzv := trianglePlaneValue_vertices A B c
    have hh (i : Fin (k+1)) (hi : i ≠ a) (z : Point3)
        (hz : z ∈ segment ℝ A H ∪ segment ℝ H B)
        (hz' : z ∈ segment ℝ (p i) (p (finRotate (k+1) i))) :
        (finRotate (k+1) i = a ∧ z = A) ∨ (i = 0 ∧ z = B) := by
      have heq : trianglePlaneValue A B c z = 0 := by
        rcases hz with h | h
        · exact trianglePlaneValue_on_segment hzv.1 hH h
        · exact trianglePlaneValue_on_segment hH hzv.2.1 h
      by_cases hi0 : i = 0
      · subst i
        exact Or.inr ⟨rfl,trianglePlaneValue_segment_hits_endpoint hzv.2.1 hother hz' heq⟩
      by_cases hin : finRotate (k+1) i = a
      · rw [hin,segment_symm] at hz'
        exact Or.inl ⟨hin,trianglePlaneValue_segment_hits_endpoint hzv.1
          (hplane i hi hi0) hz' heq⟩
      obtain ⟨z',hzNear,hnorm⟩ := hnear z hz
      exact ((not_le_of_gt hc) ((sep i hi hi0 hin z' hzNear z hz').trans
        (by simpa [norm_sub_rev z' z] using hnorm))).elim
    change (numberedPolygon (show 3 ≤ k+2 by omega) (Fin.snoc p H)).HasSimpleEdges
    refine numberedPolygon_snoc_simple hn p H hs ?_ hp.intersection ?_ ?_
    · intro i he
      by_cases hi : i = a
      · exact hp.left_ne (he.trans (congrArg p hi))
      by_cases hi0 : i = 0
      · exact hp.right_ne (he.trans (congrArg p hi0))
      have hz : p i ∈ segment ℝ A H := he ▸ right_mem_segment ℝ A H
      rcases hh i hi (p i) (Or.inl hz) (left_mem_segment ℝ _ _) with h | h
      · exact hi (hs.1 h.2)
      · exact hi0 h.1
    · intro i hi z hz hz'
      rcases hh i hi z (Or.inl hz) hz' with h | h
      · exact h
      · exact (hp.left_avoids (h.2 ▸ hz)).elim
    · intro i hi z hz hz'
      rcases hh i hi z (Or.inr hz) hz' with h | h
      · exact (hp.right_avoids (h.2 ▸ hz)).elim
      · exact h
  have hq (i : Fin (k+2)) : Continuous (fun s => q s i) := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [q,Fin.snoc_last,C]
      exact (AffineMap.lineMap_continuous : Continuous (AffineMap.lineMap M c : ℝ → Point3)).comp
        (continuous_subtype_val : Continuous (fun t : unitInterval => t.val))
    · simp only [q,Fin.snoc_castSucc]
      exact continuous_const
  have hone : C 1 = c := AffineMap.lineMap_apply_one _ _
  have hzero : C 0 = M := AffineMap.lineMap_apply_zero _ _
  obtain ⟨F,hF⟩ := N.simple_motion_extends_ambient q hq allsimple
  have hrel : AmbientRelated ((N.withPoints (q 0)).realization)
      ((N.withPoints (q 1)).realization) := ⟨F,hF 1⟩
  have hdir := ambient_polygon (by omega : 3 ≤ k+2) (q 0) (q 1) hrel
  have startEq : q 0 = Fin.snoc p M := by simp [q,hzero]
  have endEq : q 1 = Fin.snoc p c := by simp [q,hone]
  have simple := allsimple 1
  change (numberedPolygon (by omega) (q 1)).HasSimpleEdges at simple
  rw [endEq] at simple
  rw [startEq,endEq] at hdir
  exact ⟨simple,same_trans (splitMid hn p hs) (same_of_ambient hdir)⟩

theorem oriented_padding_once (splitMid : MidpointSubdivision) {n : ℕ} (hn : 3 ≤ n) (γ : ℝ → Point3)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hplane : ¬ Coplanar ℝ (range γ))
    (a b : ℝ) (u : Fin n → ℝ) (hu : u ∈ orderedParameterChamber n a b)
    (hw : u ∉ coplanarityWalls γ n)
    (gp : VertexGeneralPosition (fun i => γ (u i))) :
    ∃ w : Fin (n+1) → ℝ, w ∈ orderedParameterChamber (n+1) a b ∧
      w ∉ coplanarityWalls γ (n+1) ∧ VertexGeneralPosition (fun i => γ (w i)) ∧
      range u ⊆ range w ∧ SameOrientedType (polygon hn (γ ∘ u)) (polygon (by omega) (γ ∘ w)) := by
  classical
  cases n with
  | zero => omega
  | succ k =>
    let p : Fin (k+1) → Point3 := γ ∘ u
    let t₀ := u (Fin.last k)
    have htc : t₀ < b := (hu.2 _).2
    let P := numberedPolygon hn p
    obtain ⟨ε,hε,hmove⟩ := oriented_padding_radius splitMid hn p (P.simple_edges_of_general_position gp)
    let Q := {q : Fin 3 → Fin (k+1) // Function.Injective q}
    let bad (q : Q) := {t ∈ Icc a b |
      scalarTriple (p (q.val 1)-p (q.val 0)) (p (q.val 2)-p (q.val 0)) (γ t-p (q.val 0)) = 0}
    have hb (q : Q) : (bad q).Finite := by
      apply finite_coplanarity_parameters γ hγ hplane _ _ _ _ _ isCompact_Icc
      have he := gp.triples q.val q.property
      convert he using 1
      funext i
      fin_cases i <;> rfl
    let Bad := ⋃ q : Q, bad q
    have hBad : Bad.Finite := finite_iUnion hb
    have hgc : Continuous γ := continuous_pi (fun i =>
      continuous_iff_continuousAt.mpr (fun t => (hγ i t).continuousAt))
    let U := Ioo t₀ b ∩ {t | ‖γ t-γ t₀‖ < ε}
    have hU : IsOpen U := isOpen_Ioo.inter (isOpen_lt ((hgc.sub continuous_const).norm) continuous_const)
    have hnU : U.Nonempty := by
      have hpε : 0 < ε := hε
      have he : ∀ᶠ t in 𝓝 t₀, ‖γ t-γ t₀‖ < ε :=
        ((hgc.sub continuous_const).norm).continuousAt (Iio_mem_nhds (by simpa using hpε))
      obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
      let s := min δ (b-t₀)/2
      have hs : 0 < s := half_pos (lt_min hδ (sub_pos.mpr htc))
      have hsδ : s < δ := (half_lt_self (lt_min hδ (sub_pos.mpr htc))).trans_le (min_le_left _ _)
      have hsb : s < b-t₀ := (half_lt_self (lt_min hδ (sub_pos.mpr htc))).trans_le (min_le_right _ _)
      have hmem : t₀+s ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos hs]
        exact hsδ
      exact ⟨t₀+s,⟨⟨by linarith,by linarith⟩,hball hmem⟩⟩
    obtain ⟨t,ht,htbad⟩ := (finite_complement_dense_connected Bad hBad).inter_open_nonempty U hU hnU
    have havoid (q : Fin 3 → Fin (k+1)) (hq : Function.Injective q) :
        scalarTriple (p (q 1)-p (q 0)) (p (q 2)-p (q 0)) (γ t-p (q 0)) ≠ 0 := by
      intro h
      exact htbad (mem_iUnion.mpr ⟨⟨q,hq⟩,⟨⟨((hu.2 _).1.trans ht.1.1).le,ht.1.2.le⟩,h⟩⟩)
    have htri (i : Fin (k+1)) (hi : i ≠ Fin.last k) (hi₀ : i ≠ 0) :
        trianglePlaneValue (p (Fin.last k)) (p 0) (γ t) (p i) ≠ 0 := by
      have hl : Fin.last k ≠ (0 : Fin (k+1)) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      have h := havoid ![Fin.last k,0,i] (three_indices_injective _ _ _ hl hi.symm hi₀.symm)
      intro he
      apply h
      change scalarTriple (p 0-p (Fin.last k)) (p i-p (Fin.last k)) (γ t-p (Fin.last k)) = 0
      unfold trianglePlaneValue at he
      simp only [scalarTriple] at he ⊢
      linear_combination -he
    let w : Fin (k+2) → ℝ := Fin.snoc u t
    have hw' : w ∉ coplanarityWalls γ (k+2) := snoc_avoids_walls γ u t hw havoid
    have hrel := (hmove (γ t) ht.2 htri).2
    have hpw : (fun i => γ (w i)) = Fin.snoc p (γ t) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [w]
      · simp [w,p]
    rw [← hpw] at hrel
    refine ⟨w,ordered_snoc_in_chamber a b u t hu ht.1,hw',
      vertexGeneralPosition_of_off_walls γ w (by omega) hw',?_,hrel⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castSucc,by simp [w]⟩


structure Placed (γ : ℝ → Point3) (n : ℕ) where
  times : Fin n → ℝ
  ordered : times ∈ orderedParameterChamber n 0 1
  offWall : times ∉ coplanarityWalls γ n
  general : VertexGeneralPosition (γ ∘ times)

theorem nested_padding (splitMid : MidpointSubdivision) {γ : ℝ → Point3}
    (ha : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hp : ¬ Coplanar ℝ (range γ)) {n : ℕ} (hn : 3 ≤ n) (p : Placed γ n) :
    ∃ seq : (j : ℕ) → Placed γ (n+j), seq 0 = p ∧
      (∀ j, range (seq j).times ⊆ range (seq (j+1)).times) ∧
      ∀ j, SameOrientedType (polygon hn (γ ∘ p.times))
        (polygon (by omega) (γ ∘ (seq j).times)) := by
  classical
  have step {m : ℕ} (hm : 3 ≤ m) (q : Placed γ m) :
      ∃ z : Placed γ (m+1), range q.times ⊆ range z.times ∧
        SameOrientedType (polygon hm (γ ∘ q.times)) (polygon (by omega) (γ ∘ z.times)) := by
    obtain ⟨w,hw,hW,gp,keep,rel⟩ := oriented_padding_once splitMid hm γ ha hp 0 1
      q.times q.ordered q.offWall q.general
    exact ⟨⟨w,hw,hW,gp⟩,keep,rel⟩
  let seq : (j : ℕ) → Placed γ (n+j) := Nat.rec p (fun j q => (step (by omega) q).choose)
  refine ⟨seq,rfl,fun j => (step (by omega) (seq j)).choose_spec.1,?_⟩
  intro j
  induction j with
  | zero => exact same_of_ambient (ambientRelated_refl _)
  | succ j ih => exact same_trans ih (step (by omega) (seq j)).choose_spec.2


theorem resolved_embedding {m : ℕ} (C : ClosedCrossingCube m) (b : Cube m) :
    IsEmbedding (resolved C b) := by
  let f := fun t => pullPoint (C.shadow t).1 (C.shadow t).2 (C.height b t)
  have hc : Continuous f := by
    have h := C.smooth.continuous
    have hh := (C.heightSmooth b).continuous
    apply continuous_pi
    intro i
    fin_cases i
    · exact h.fst
    · exact h.snd
    · exact hh
  have hp : Function.Periodic f 1 := fun t => by simp [f,C.periodic t,C.heightPeriodic b t]
  have hi : InjOn f (Ico 0 1) := by
    intro s hs t ht eq
    by_contra ne
    have es : C.shadow s = C.shadow t := Prod.ext (congrFun eq 0) (congrFun eq 1)
    have ez : C.height b s = C.height b t := congrFun eq 2
    obtain ⟨j,e,rfl,rfl⟩ := C.complete _ hs _ ht ne es
    have diff : C.height b (C.visit (j,false)) ≠ C.height b (C.visit (j,true)) := by
      by_cases mem : j ∈ range C.mark
      · obtain ⟨i,rfl⟩ := mem
        have lt := C.switched b i
        split at lt
        · exact lt.ne'
        · exact lt.ne
      · have lt := C.fixed b j mem
        split at lt
        · exact lt.ne'
        · exact lt.ne
    cases e
    · exact diff ez
    · exact diff ez.symm
  exact (closedSource_isClosedEmbedding 1 0 f hc.continuousOn
    (by simpa using (hp 0).symm) (by simpa using hi)).isEmbedding

theorem extended_centered_hasOrder {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (hft : HasOrder (system d) v) :
    HasOrder (system d) (extended (fun J => v J - v unknot)) := by
  intro C
  change altSum (d+1) (fun b => extended _ (resolved C b)) = 0
  simpa only [extended,resolved_embedding,ite_true] using
    (show altSum (d+1) (fun b => v (resolved C b)-v unknot) = 0 from
      normalizeValue_hasOrder (system d) v hft C)

/-- The planar statement proved by `Flat.planar_unknot` below. -/
def PlanarUnknot : Prop :=
  ∀ γ : ℝ → Point3, Function.Periodic γ 1 → InjOn γ (Ico 0 1) →
    (∀ i t, AnalyticAt ℝ (fun s => γ s i) t) → (∀ t, sourceVelocity γ t ≠ 0) →
    Coplanar ℝ (range γ) → SameOrientedType (closedSource 1 0 γ) unknot

/-- The geometric formula required of the normalized invariant on directed polygons.
    Its proof from crossing differences is outstanding. -/
def FiniteTypeFormula {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G) : Prop :=
  1 ≤ d → Invariant v → HasOrder (system d) v →
    ∃ weight, BoundedPolygonGaussFormula d (extended (fun K => v K - v unknot)) weight

theorem nonplanar_of_formula {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (formula : FiniteTypeFormula d v) (hd : 1 ≤ d) (hv : Invariant v) (ft : HasOrder (system d) v)
    (γ : ℝ → Point3) (per : Function.Periodic γ 1) (inj : InjOn γ (Ico 0 1))
    (ha : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (reg : ∀ t, sourceVelocity γ t ≠ 0)
    (hp : ¬ Coplanar ℝ (range γ)) (distinguishes : v (closedSource 1 0 γ) ≠ v unknot) :
    DetectionWithPadding d v γ := by
  classical
  let K := closedSource 1 0 γ
  let centered := fun J : Curve => v J - v unknot
  let f := extended centered
  have ci : Invariant centered := fun A B he h => congrArg (fun z => z-v unknot) (hv A B he h)
  have inv {A B : Curve} (h : SameOrientedType A B) : f A = f B := extended_same centered ci h
  have der (t : ℝ) : HasDerivAt γ (sourceVelocity γ t) t :=
    hasDerivAt_pi.mpr fun i => (ha i t).differentiableAt.hasDerivAt
  have cont := continuous_iff_continuousAt.mpr (fun t => (der t).continuousAt)
  have emb : IsEmbedding K := (closedSource_isClosedEmbedding 1 0 γ cont.continuousOn
    (by simpa using (per 0).symm) (by simpa using inj)).isEmbedding
  obtain ⟨weight,fw⟩ := formula hd hv ft
  obtain ⟨m,hm,u,hu,hwall,hrel⟩ := generic_oriented_approximation γ (sourceVelocity γ) ha hp per inj der
    (continuous_pi (fun i => continuous_iff_continuousAt.mpr (fun t => (ha i t).deriv.continuousAt))) reg
  have initial : f K ≠ 0 := by simpa [f,K,extended,centered,emb,K] using sub_ne_zero.mpr distinguishes
  have detected : f (polygon (by omega) (γ ∘ u)) ≠ 0 := fun h => initial ((inv (same_of_ambient hrel)).trans h)
  obtain ⟨a,ao,aw,ag,_⟩ := exists_inscribed_triangle γ ha hp (show (0:ℝ)<1 by norm_num)
  let tri : Placed γ 3 := ⟨a,ao,aw,ag⟩
  have small : ∃ (n : ℕ) (hn : 3 ≤ n) (p : Placed γ n),
      n ≤ 4*d ∧ f (polygon hn (γ ∘ p.times)) ≠ 0 := by
    by_cases hz : f (polygon le_rfl (γ ∘ a)) = 0
    · obtain ⟨seq,_,_,rel⟩ := nested_padding midpoint_subdivision ha hp le_rfl tri
      have ends (n : ℕ) (hn : 5 ≤ n) : ∃ (h3 : 3 ≤ n) (w : Fin n → ℝ),
          w ∈ orderedParameterChamber n 0 1 ∧ w ∉ coplanarityWalls γ n ∧
          f (polygon h3 (γ ∘ w)) = 0 := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ n)
        exact ⟨by omega,(seq j).times,(seq j).ordered,(seq j).offWall, (inv (rel j)).symm.trans hz⟩
      obtain ⟨n,hn,w,hb,ho,hw,gp,nonzero⟩ := ordered_4d_compression hd γ ha hp 0 1
        (inj.mono Ioo_subset_Ico_self) (fun t _ => reg t) f
        (fun _ _ h => inv (same_of_ambient h)) weight fw ends
        ⟨m,by omega,u,hu,hwall,vertexGeneralPosition_of_off_walls γ u hm hwall,detected⟩
      exact ⟨n,hn,⟨w,ho,hw,gp⟩,hb,nonzero⟩
    · exact ⟨3,le_rfl,tri,by omega,hz⟩
  obtain ⟨n,hn,p,hb,nonzero⟩ := small
  obtain ⟨seq,base,keep,rel⟩ := nested_padding midpoint_subdivision ha hp hn p
  refine ⟨n,hn,hb,fun j => (seq j).times,fun j => (seq j).ordered,keep,
    fun j => (numberedPolygon (by omega) _).simple_edges_of_general_position (seq j).general,
    ?_,?_⟩
  · intro j
    simp only [base]
    exact rel j
  · simp only [base]
    intro eq
    apply nonzero
    by_cases he : IsEmbedding (polygon hn (γ ∘ p.times)) <;> simp [f,extended,centered,he,eq]

theorem manuscript_of_inputs {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (formula : FiniteTypeFormula d v) (planar : PlanarUnknot) : Manuscript4d d v := by
  intro hd hv ft γ per inj ha reg distinguishes
  have cont : Continuous γ := continuous_pi (fun i => continuous_iff_continuousAt.mpr
    (fun t => (ha i t).continuousAt))
  have emb := (closedSource_isClosedEmbedding 1 0 γ cont.continuousOn
    (by simpa using (per 0).symm) (by simpa using inj)).isEmbedding
  have hp : ¬ Coplanar ℝ (range γ) :=
    fun h => distinguishes (hv _ _ emb (planar γ per inj ha reg h))
  exact nonplanar_of_formula d v formula hd hv ft γ per inj ha reg hp distinguishes

end
end KnotRemanence.Oriented

namespace KnotRemanence.Oriented.Flat
open Set Filter Topology
open scoped Topology ComplexConjugate
noncomputable section
/-- Remove the complete zero at a prescribed real parameter, retaining
a globally analytic vector-valued quotient. -/
theorem remove_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (A : AnalyticOnNhd ℝ f univ) (nonzero : ∃ s, f s≠0) (b : ℝ) :
    ∃ n : ℕ, ∃ g : ℝ → E, AnalyticOnNhd ℝ g univ ∧ g b≠0 ∧ ∀ s, f s=(s-b)^n • g s := by
  have ab := A b trivial
  have nt : analyticOrderAt f b ≠⊤ := by
    intro top
    have eq := A.eq_of_eventuallyEq (show AnalyticOnNhd ℝ (fun _ : ℝ => (0:E)) univ from fun _ _ => analyticAt_const)
      (analyticOrderAt_eq_top.mp top)
    obtain ⟨s,hs⟩ := nonzero
    exact hs (congrFun eq s)
  obtain ⟨v,av,vpos,rep⟩ := ab.analyticOrderAt_ne_top.mp nt
  let n := analyticOrderNatAt f b
  let g (s : ℝ) := if s=b then v b else ((s-b)^n)⁻¹ • f s
  have eq : g =ᶠ[𝓝 b] v := by
    filter_upwards [rep] with s hs
    by_cases h : s=b
    · simp [g,h]
    · change f s=(s-b)^n • v s at hs
      simp [g,h,hs,smul_smul,pow_ne_zero n (sub_ne_zero.mpr h)]
  refine ⟨n,g,?_,by simp [g,vpos],?_⟩
  · intro s _
    by_cases h : s=b
    · subst s;exact av.congr eq.symm
    · have near : g =ᶠ[𝓝 s] (fun x => ((x-b)^n)⁻¹ • f x) :=
        (eventually_ne_nhds h).mono fun x hx => if_neg hx
      exact (((analyticAt_id.sub analyticAt_const).pow n).inv (pow_ne_zero _ (sub_ne_zero.mpr h)) |>.smul (A s trivial)).congr near.symm
  · intro s
    by_cases h : s=b
    · subst s;simpa only [g,if_pos rfl] using rep.eq_of_nhds
    · simp [g,h,smul_smul,pow_ne_zero n (sub_ne_zero.mpr h)]

/-- A continuous nonzero complex multiplier makes each interior analytic
secant have nonzero real part, even if the secants vanish at both ends. -/
theorem separating_multiplier {f : ℝ → ℂ} (A : AnalyticOnNhd ℝ f univ)
    (apart : ∀ s ∈ Ioo (-1:ℝ) 1, f s≠0) :
    ∃ m : C(ℝ,ℂ), (∀ s, m s≠0) ∧ ∀ s ∈ Ioo (-1:ℝ) 1, (m s*f s).re≠0 := by
  have f0 := apart 0 (by constructor <;> norm_num)
  obtain ⟨n,g,ag,gl,fg⟩ := remove_zero A ⟨0,f0⟩ (-1)
  obtain ⟨k,h,ah,hr,gh⟩ := remove_zero ag ⟨-1,gl⟩ 1
  have all (s : ℝ) (hs : s∈Icc (-1:ℝ) 1) : h s≠0 := by
    intro z
    by_cases l : s= -1
    · subst s;exact gl (by rw [gh,z,smul_zero])
    by_cases r : s=1
    · subst s;exact hr z
    exact apart s ⟨lt_of_le_of_ne hs.1 (Ne.symm l),lt_of_le_of_ne hs.2 r⟩ (by rw [fg,gh,z,smul_zero,smul_zero])
  let clip := projIcc (-1:ℝ) 1 (by norm_num)
  have ch : Continuous h := continuous_iff_continuousAt.mpr fun x => (ah x trivial).continuousAt
  let m : C(ℝ,ℂ) := ⟨fun s => conj (h (clip s)),Complex.continuous_conj.comp
    (ch.comp (continuous_subtype_val.comp (LipschitzWith.projIcc (show (-1:ℝ)≤1 by norm_num)).continuous))⟩
  refine ⟨m,fun s => by change conj (h (clip s))≠0;simpa using all _ (clip s).property,?_⟩
  intro s hs
  have clipEq : (clip s).val=s := congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self hs))
  change (conj (h (clip s))*f s).re≠0
  rw [clipEq,fg,gh,smul_smul,mul_smul_comm,Complex.conj_mul']
  simp only [Complex.real_smul,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hs.1.ne')) (pow_ne_zero _ (sub_ne_zero.mpr hs.2.ne)))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (all s (Ioo_subset_Icc_self hs))))
def side (x : Point3) : ℂ := ⟨x 1,x 2⟩
theorem side_cont : Continuous side := by
  have h : side = fun x : Point3 => (x 1 : ℂ) + (x 2 : ℂ)*Complex.I := by funext x; apply Complex.ext <;> simp [side,Complex.mul_re,Complex.mul_im]
  rw [h]; fun_prop
@[simp] theorem side_re (x : Point3) : (side x).re=x 1 := rfl
@[simp] theorem side_im (x : Point3) : (side x).im=x 2 := by simp [side,Complex.real_smul,Complex.mul_im]
def pack (a : ℝ) (z : ℂ) : Point3 := ![a,z.re,z.im]
@[simp] theorem pack_zero (a : ℝ) (z : ℂ) : pack a z 0=a := rfl
@[simp] theorem pack_one (a : ℝ) (z : ℂ) : pack a z 1=z.re := rfl
@[simp] theorem pack_two (a : ℝ) (z : ℂ) : pack a z 2=z.im := rfl
@[simp] theorem side_pack (a : ℝ) (z : ℂ) : side (pack a z)=z := by apply Complex.ext <;> simp [pack]
@[simp] theorem pack_parts (x : Point3) : pack (x 0) (side x)=x := by ext i;fin_cases i <;> simp [pack]
theorem continuous_pack {B : Type*} [TopologicalSpace B] {a : B → ℝ} {z : B → ℂ} (ha : Continuous a) (hz : Continuous z) :
    Continuous (fun x => pack (a x) (z x)) := by
  apply continuous_pi;intro i;fin_cases i
  · exact ha
  · exact Complex.continuous_re.comp hz
  · exact Complex.continuous_im.comp hz

theorem frame_motion (m : C(ℝ,ℂ)) (nz : ∀ s, m s≠0) {X : Type*} (S : X → Point3) :
    AmbientRelated S (fun x => pack (S x 0) (m (S x 0)*side (S x))) := by
  let g (t : unitInterval) (s : ℝ) := Complex.exp ((t.val:ℂ)*Complex.log (m 0)) * (m (t.val*s)/m 0)
  have nonzero (t s) : g t s≠0 := mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (nz _) (nz _))
  have cg : Continuous (fun p : unitInterval × Point3 => g p.1 (p.2 0)) := by dsimp [g];fun_prop (disch := exact nz 0)
  let f (t : unitInterval) (x : Point3) := pack (x 0) (g t (x 0)*side x)
  let inv (t : unitInterval) (x : Point3) := pack (x 0) ((g t (x 0))⁻¹*side x)
  have cf : Continuous (fun p : unitInterval × Point3 => f p.1 p.2) := continuous_pack
    ((continuous_apply 0).comp continuous_snd) (cg.mul (side_cont.comp continuous_snd))
  have ci : Continuous (fun p : unitInterval × Point3 => inv p.1 p.2) := continuous_pack
    ((continuous_apply 0).comp continuous_snd) ((cg.inv₀ (fun p => nonzero _ _)).mul (side_cont.comp continuous_snd))
  let H (t : unitInterval) : Point3 ≃ₜ Point3 := {
    toFun := f t,invFun := inv t
    left_inv := fun x => by simp [f,inv,←mul_assoc,nonzero]
    right_inv := fun x => by simp [f,inv,←mul_assoc,nonzero]
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := ci.comp (continuous_const.prodMk continuous_id) }
  refine ⟨⟨H,cf,ci,?_⟩,fun x => ?_⟩
  · apply Homeomorph.ext
    intro x
    change f 0 x=x
    simp [f,g,nz]
  · change f 1 (S x)=_
    simp [f,g,Complex.exp_log (nz 0),nz,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem descend {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (p : C(X,ProjectionPlane)) (v : C(X,ℝ)) (fib : Function.FactorsThrough v p) :
    ∃ B : C(ProjectionPlane,ℝ), ∀ x, B (p x) = v x := by
  let pr : C(X,range p) := ⟨Set.rangeFactorization p,p.continuous.subtype_mk _⟩
  have quot : Topology.IsQuotientMap pr := IsQuotientMap.of_surjective_continuous
    (by rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩) pr.continuous
  have f : Function.FactorsThrough v pr := by intro a b e; exact fib (congrArg Subtype.val e)
  obtain ⟨B,h⟩ := (quot.lift v f).exists_restrict_eq (isCompact_range p.continuous).isClosed
  exact ⟨B,fun u => (DFunLike.congr_fun h (pr u)).trans (DFunLike.congr_fun (quot.lift_comp v f) u)⟩

theorem moveZ {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (a b c d : C(X,ℝ))
    (fib : ∀ s t, a s=a t → b s=b t → d s-c s=d t-c t) :
    AmbientRelated (fun x => pullPoint (a x) (b x) (c x)) (fun x => pullPoint (a x) (b x) (d x)) := by
  obtain ⟨B,hB⟩ := descend (⟨fun x => (a x,b x),a.continuous.prodMk b.continuous⟩ : C(X,ProjectionPlane))
    (d-c) (fun _ _ h => fib _ _ (congrArg Prod.fst h) (congrArg Prod.snd h))
  refine ⟨verticalAffineIsotopy (fun _ => 1) B continuous_const B.continuous (fun _ => zero_lt_one),fun x => ?_⟩
  change pullPoint (a x) (b x) (((1-1)+1*1)*c x+1*B (a x,b x))=_
  have eq : B (a x,b x)=d x-c x := hB x
  rw [eq]; congr 1; ring

theorem cycleRel {X : Type*} (a b c : X → ℝ) :
    AmbientRelated (fun x => pullPoint (a x) (b x) (c x)) (fun x => pullPoint (c x) (a x) (b x)) :=
  ⟨coordinateCycle,fun x => coordinateCycle_endpoint _⟩

theorem moveX {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (a b c d : C(X,ℝ))
    (fib : ∀ s t, b s=b t → c s=c t → d s-a s=d t-a t) :
    AmbientRelated (fun x => pullPoint (a x) (b x) (c x)) (fun x => pullPoint (d x) (b x) (c x)) :=
  ambientRelated_trans (ambientRelated_symm (cycleRel b c a)) (ambientRelated_trans (moveZ b c a d fib) (cycleRel b c d))

theorem moveY {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (a b c d : C(X,ℝ))
    (fib : ∀ s t, c s=c t → a s=a t → d s-b s=d t-b t) :
    AmbientRelated (fun x => pullPoint (a x) (b x) (c x)) (fun x => pullPoint (a x) (d x) (c x)) :=
  ambientRelated_trans (cycleRel a b c) (ambientRelated_trans (moveZ c a b d fib) (ambientRelated_symm (cycleRel a d c)))

end
end KnotRemanence.Oriented.Flat

namespace KnotRemanence.Oriented.Flat
open Set Topology
noncomputable section

theorem transverse_axis (γ : ℝ → Point3) (hp : Coplanar ℝ (range γ)) :
    ∃ a b : ℝ, pullPoint 1 a b ∉ vectorSpan ℝ (range γ) := by
  let V := vectorSpan ℝ (range γ)
  by_contra! h
  have all (p : Point3) : p ∈ V := by
    have A : pullPoint 1 0 0 ∈ V := h 0 0
    have B := V.sub_mem (h 1 0) A
    have C := V.sub_mem (h 0 1) A
    have H := V.add_mem (V.add_mem (V.smul_mem (p 0) A) (V.smul_mem (p 1) B)) (V.smul_mem (p 2) C)
    convert H using 1
    funext i; fin_cases i <;> simp [pullPoint]
  have top : V = ⊤ := top_unique (fun p _ => all p)
  have hh : Module.finrank ℝ V ≤ 2 := coplanar_iff_finrank_le_two.mp hp
  rw [top] at hh
  simpa using hh

theorem projection_faithful (γ : ℝ → Point3) {a b : ℝ}
    (hn : pullPoint 1 a b ∉ vectorSpan ℝ (range γ)) (s t : ℝ)
    (hy : γ s 1-a*γ s 0 = γ t 1-a*γ t 0) (hz : γ s 2-b*γ s 0 = γ t 2-b*γ t 0) :
    γ s=γ t := by
  let c := γ s 0-γ t 0
  have he : γ s - γ t = c • pullPoint 1 a b := by
    funext i; fin_cases i <;> simp [c,pullPoint] <;> linarith
  have mem : γ s-γ t ∈ vectorSpan ℝ (range γ) :=
    vsub_mem_vectorSpan ℝ (mem_range_self s) (mem_range_self t)
  have zero : c=0 := by
    by_contra nz
    rw [he] at mem
    have h := (vectorSpan ℝ (range γ)).smul_mem c⁻¹ mem
    exact hn (by simpa [smul_smul,nz] using h)
  exact sub_eq_zero.mp (by rw [he,zero,zero_smul])

def round (t : ℝ) := pullPoint (Real.cos (2*Real.pi*t)) (Real.sin (2*Real.pi*t)) 0

theorem round_inj : InjOn round (Ico 0 1) := by
  intro s hs t ht eq
  have he := Real.Angle.cos_sin_inj (show Real.cos (2*Real.pi*s)=Real.cos (2*Real.pi*t) from congrFun eq 0)
    (show Real.sin (2*Real.pi*s)=Real.sin (2*Real.pi*t) from congrFun eq 1)
  have pos : 0 < 2*Real.pi := by positivity
  letI : Fact (0<2*Real.pi) := ⟨pos⟩
  have mem (z : ℝ) (hz : z ∈ Ico 0 1) : 2*Real.pi*z ∈ Ico 0 (0+2*Real.pi) :=
    ⟨mul_nonneg pos.le hz.1,by simpa using mul_lt_mul_of_pos_left hz.2 pos⟩
  exact mul_left_cancel₀ pos.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (mem s hs) (mem t ht)).mp he)

theorem round_periodic : Function.Periodic round 1 := by
  intro t; funext i; fin_cases i <;>
    simp [round,pullPoint,mul_add,Real.cos_add_two_pi,Real.sin_add_two_pi]
end
end KnotRemanence.Oriented.Flat

namespace KnotRemanence.Oriented.Flat
open Set Topology
noncomputable section
abbrev I := Icc (-1:ℝ) 1
abbrev D := I ⊕ I
def xpos : D → ℝ := Sum.elim Subtype.val Subtype.val
structure AnalyticKnot where
  curve : ℝ → Point3
  periodic : Function.Periodic curve 1
  embedded : InjOn curve (Ico 0 1)
  analytic : ∀ i t, AnalyticAt ℝ (fun s => curve s i) t
noncomputable def leftTime (s : ℝ) := (s+1)/4
noncomputable def rightTime (s : ℝ) := 1-leftTime s
noncomputable def param : D → ℝ := Sum.elim (fun u => leftTime u) (fun u => rightTime u)
theorem continuous_param : Continuous param := Continuous.sumElim (by unfold leftTime;fun_prop) (by unfold rightTime leftTime;fun_prop)
def pos : D → ℝ := xpos
private theorem continuous_pos : Continuous pos := continuous_subtype_val.sumElim continuous_subtype_val
private theorem val_bounds (u : I) : 0≤leftTime u ∧ leftTime u≤1/2 := by
  dsimp [leftTime];constructor <;> linarith [u.property.1,u.property.2]
private theorem par_bounds (u : D) : param u ∈ Icc (0:ℝ) 1 := by
  cases u with
  | inl s => have h := val_bounds s;exact ⟨h.1,by change leftTime s≤1;linarith [h.2]⟩
  | inr s => have h := val_bounds s;change 0≤1-leftTime s ∧ 1-leftTime s≤1;constructor <;> linarith [h.1,h.2]
private theorem fold_time (u : D) : 1-4*|param u-1/2|=pos u := by
  cases u with
  | inl s =>
    change 1-4*|leftTime s-1/2|=s.val
    rw [abs_of_nonpos (sub_nonpos.mpr (val_bounds s).2)];dsimp [leftTime];ring
  | inr s =>
    change 1-4*|(1-leftTime s)-1/2|=s.val
    rw [abs_of_nonneg (by linarith [(val_bounds s).2])];dsimp [leftTime];ring
theorem cover_time {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : ∃ u : D,param u=t := by
  by_cases h : t≤1/2
  · refine ⟨.inl ⟨4*t-1,⟨by linarith [ht.1],by linarith⟩⟩,?_⟩;change (4*t-1+1)/4=t;ring
  · refine ⟨.inr ⟨4*(1-t)-1,⟨by linarith [ht.2],by linarith⟩⟩,?_⟩;change 1-(4*(1-t)-1+1)/4=t;ring

private theorem fold_equal (K : AnalyticKnot) {t s : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1)
    (eq : K.curve t=K.curve s) : 1-4*|t-1/2|=1-4*|s-1/2| := by
  let rep (x : ℝ) := if x=1 then 0 else x
  have mem {x : ℝ} (h : x∈Icc (0:ℝ) 1) : rep x ∈ Ico (0:ℝ) 1 := by
    by_cases z : x=1
    · simp [rep,z]
    · simpa [rep,z] using And.intro h.1 (lt_of_le_of_ne h.2 z)
  have cv (x : ℝ) : K.curve (rep x)=K.curve x := by
    by_cases h : x=1
    · subst x;simpa [rep] using (K.periodic 0).symm
    · simp [rep,h]
  have hv (x : ℝ) : |rep x-1/2|=|x-1/2| := by by_cases h : x=1 <;> simp [rep,h] <;> norm_num
  have e := K.embedded (mem ht) (mem hs) ((cv t).trans (eq.trans (cv s).symm))
  rw [←hv t,←hv s,e]

def profile : C(D,ℝ) :=
  ⟨Sum.elim (fun u : I => 1-u.val^2) (fun u : I => -(1-u.val^2)),
    Continuous.sumElim (by fun_prop) (by fun_prop)⟩

def compatible {E : Type*} (f : D → E) : Prop :=
  ∀ x : I, x.val = -1 ∨ x.val = 1 → f (.inl x)=f (.inr x)

def separates (f : D → ℝ) : Prop := ∀ x : I, -1<x.val → x.val<1 → f (.inl x)≠f (.inr x)

theorem profile_compat : compatible profile := by
  intro x hx
  rcases hx with h|h <;> change 1-x.val^2 = -(1-x.val^2) <;> rw [h] <;> norm_num
theorem profile_sep : separates profile := by
  intro x hl hr eq
  change 1-x.val^2 = -(1-x.val^2) at eq
  nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hl)]

theorem fibers {E : Type*} {y : D → ℝ} (sep : separates y) {g : D → E} (ends : compatible g)
    (s t : D) (h : pos s=pos t) (hy : y s=y t) : g s=g t := by
  have join (x : I) (eq : y (.inl x)=y (.inr x)) : x.val = -1 ∨ x.val = 1 := by
    by_contra! hn
    exact sep x (lt_of_le_of_ne x.property.1 hn.1.symm) (lt_of_le_of_ne x.property.2 hn.2) eq
  rcases s with a|a <;> rcases t with b|b <;> change a.val=b.val at h <;> obtain rfl := Subtype.ext h
  · rfl
  · exact ends _ (join _ hy)
  · exact (ends _ (join _ hy.symm)).symm
  · rfl

def normalForm (u : D) : Point3 := pullPoint (pos u) (profile u) 0

theorem simple_projection (K : AnalyticKnot)
    (faithful : ∀ s t, side (K.curve s)=side (K.curve t) → K.curve s=K.curve t) :
    AmbientRelated (K.curve ∘ param) normalForm := by
  let sideCL : Point3 →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).smulRight (1:ℂ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).smulRight Complex.I
  have sc (p : Point3) : sideCL p = side p := by
    apply Complex.ext <;> simp [sideCL,side,Complex.real_smul,Complex.mul_re,Complex.mul_im]
  have an (t : ℝ) : AnalyticAt ℝ K.curve t := analyticAt_pi_iff.mpr (fun i => K.analytic i t)
  let f (s : ℝ) := side (K.curve (leftTime s))-side (K.curve (rightTime s))
  have A : AnalyticOnNhd ℝ f univ := by
    intro s _
    have l : AnalyticAt ℝ leftTime s := (analyticAt_id.add analyticAt_const).div analyticAt_const (by norm_num : (4:ℝ)≠0)
    have r : AnalyticAt ℝ rightTime s := analyticAt_const.sub l
    have eg : f = (sideCL ∘ K.curve ∘ leftTime) - (sideCL ∘ K.curve ∘ rightTime) := by
      funext z
      change _ = sideCL (K.curve (leftTime z)) - sideCL (K.curve (rightTime z))
      rw [sc,sc]
    rw [eg]
    exact ((sideCL.analyticAt _).comp ((an _).comp l)).sub ((sideCL.analyticAt _).comp ((an _).comp r))
  have apart (s : ℝ) (hs : s∈Ioo (-1:ℝ) 1) : f s≠0 := by
    intro zero
    have eq := faithful _ _ (sub_eq_zero.mp zero)
    have lo : 0<leftTime s := by dsimp [leftTime];linarith [hs.1]
    have hi : leftTime s<1/2 := by dsimp [leftTime];linarith [hs.2]
    have e := K.embedded (show leftTime s∈Ico (0:ℝ) 1 from ⟨lo.le,by linarith⟩)
      (show rightTime s∈Ico (0:ℝ) 1 from ⟨by dsimp [rightTime];linarith,by dsimp [rightTime];linarith⟩) eq
    dsimp [rightTime] at e;linarith
  obtain ⟨m,nz,sep⟩ := separating_multiplier A apart
  let S := K.curve ∘ param
  have cS : Continuous S := (continuous_iff_continuousAt.mpr (fun x => (an x).continuousAt)).comp continuous_param
  let c (i : Fin 3) : C(D,ℝ) := ⟨fun u => S u i,(continuous_apply i).comp cS⟩
  let x : C(D,ℝ) := ⟨pos,continuous_pos⟩
  have first := moveX (c 0) (c 1) (c 2) x (by
    intro s t hb hc
    have eq := faithful (param s) (param t) (Complex.ext hb hc)
    have ex := fold_equal K (par_bounds s) (par_bounds t) eq
    rw [fold_time,fold_time] at ex
    exact congrArg₂ (· - ·) ex (congrFun eq 0))
  have start : S = (fun u => pullPoint (c 0 u) (c 1 u) (c 2 u)) := by
    funext u i; fin_cases i <;> rfl
  rw [←start] at first
  let z : C(D,ℂ) := ⟨fun u => m (pos u)*side (S u),(m.continuous.comp continuous_pos).mul (side_cont.comp cS)⟩
  let re : C(D,ℝ) := ⟨fun u => (z u).re,Complex.continuous_re.comp z.continuous⟩
  let im : C(D,ℝ) := ⟨fun u => (z u).im,Complex.continuous_im.comp z.continuous⟩
  have rotated : AmbientRelated (fun u => pullPoint (x u) (c 1 u) (c 2 u)) (fun u => pullPoint (x u) (re u) (im u)) :=
    frame_motion m nz _
  have ze : compatible z := by
    intro s ends
    have E : S (.inl s)=S (.inr s) := by
      change K.curve ((s.val+1)/4)=K.curve (1-(s.val+1)/4)
      rcases ends with l|r
      · rw [l];norm_num;simpa using (K.periodic 0).symm
      · rw [r];norm_num
    exact congrArg (fun a => m s.val*side a) E
  have yr : separates re := by
    intro s hl hr eq
    apply sep s ⟨hl,hr⟩
    change (m s.val * (side (S (.inl s))-side (S (.inr s)))).re=0
    rw [mul_sub,Complex.sub_re]; exact sub_eq_zero.mpr eq
  have er : compatible re := fun s h => congrArg Complex.re (ze s h)
  have ei : compatible im := fun s h => congrArg Complex.im (ze s h)
  have a := moveZ x re im profile (fun s t hx hy => congrArg₂ (·-·)
    (fibers yr profile_compat s t hx hy) (fibers yr ei s t hx hy))
  have b := moveY x re profile profile (fun s t hy hx => congrArg₂ (·-·) hy (fibers profile_sep er s t hx hy))
  have c' := moveZ x profile profile (0 : C(D,ℝ)) (fun _ _ _ hy => by simpa using congrArg Neg.neg hy)
  exact ambientRelated_trans first (ambientRelated_trans rotated (ambientRelated_trans a (ambientRelated_trans b c')))

end
end KnotRemanence.Oriented.Flat

namespace KnotRemanence.Oriented.Flat
open Set Topology
noncomputable section

theorem planar_normal (K : AnalyticKnot) (flat : Coplanar ℝ (range K.curve)) :
    AmbientRelated (K.curve ∘ param) normalForm := by
  obtain ⟨a,b,hn⟩ := transverse_axis K.curve flat
  let f (t : ℝ) := pullPoint (K.curve t 0) (K.curve t 1-a*K.curve t 0) (K.curve t 2-b*K.curve t 0)
  have same {s t : ℝ} (hy : f s 1=f t 1) (hz : f s 2=f t 2) : K.curve s=K.curve t :=
    projection_faithful K.curve hn s t hy hz
  let J : AnalyticKnot := {
    curve := f
    periodic := fun t => by simp [f,K.periodic t]
    embedded := fun _ hs _ ht eq => K.embedded hs ht (same (congrFun eq 1) (congrFun eq 2))
    analytic := by
      intro i t; fin_cases i
      · exact K.analytic 0 t
      · exact (K.analytic 1 t).sub (analyticAt_const.mul (K.analytic 0 t))
      · exact (K.analytic 2 t).sub (analyticAt_const.mul (K.analytic 0 t)) }
  have simple := simple_projection J (by
    intro s t eq
    have h := same (congrArg Complex.re eq) (congrArg Complex.im eq)
    change f s = f t; simp [f,h])
  let H := (coordinateShearIsotopy 1 0 (by decide) (-a)).trans
    (coordinateShearIsotopy 2 0 (by decide) (-b))
  have tilt : AmbientRelated (K.curve ∘ param) (J.curve ∘ param) := by
    refine ⟨H,fun u => ?_⟩
    change coordinateShear 2 0 (1*(-b)) (coordinateShear 1 0 (1*(-a)) (K.curve (param u))) = f (param u)
    funext i; fin_cases i <;> simp [coordinateShear,f,pullPoint] <;> ring
  exact ambientRelated_trans tilt simple

theorem round_normal : AmbientRelated (round ∘ param) normalForm := by
  let J : AnalyticKnot := {
    curve := round
    periodic := round_periodic
    embedded := round_inj
    analytic := by
      intro i t; fin_cases i
      · exact Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)
      · exact Real.analyticAt_sin.comp (analyticAt_const.mul analyticAt_id)
      · exact analyticAt_const }
  apply planar_normal J
  by_contra h
  obtain ⟨a,ha⟩ := (hasSpatialWitness_iff_not_coplanar J.curve).mpr h
  apply ha
  simp [J,round,configurationVolume,scalarTriple,pullPoint]

/-- The ambient motion respects every parameter, even before quotienting by positive reparametrization. -/
theorem planar_unknot : PlanarUnknot := by
  intro γ per inj ha _ flat
  let K : AnalyticKnot := ⟨γ,per,inj,ha⟩
  obtain ⟨H,hH⟩ := ambientRelated_trans (planar_normal K flat) (ambientRelated_symm round_normal)
  apply same_of_ambient
  refine ⟨H,fun x => ?_⟩
  let t := (AddCircle.equivIco (1:ℝ) 0 x).val
  have ht : t ∈ Ico 0 1 := by simpa [t] using (AddCircle.equivIco (1:ℝ) 0 x).property
  obtain ⟨u,hu⟩ := cover_time (Ico_subset_Icc_self ht)
  have eq := hH u
  change H.homeomorph 1 (γ (param u)) = round (param u) at eq
  rw [hu] at eq
  exact eq

end
end KnotRemanence.Oriented.Flat


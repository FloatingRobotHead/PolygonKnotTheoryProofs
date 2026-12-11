import TrexagonCompat
import Trefoil

namespace Trefoil.OneHole
open Set Filter Diagram Real
open scoped Topology

structure Event (K : AnalyticKnot) where
  a : ℝ
  L : ℝ
  R : ℝ
  b : ℝ
  p : ℝ
  q : ℝ
  D : ResolvedSweep K a L R
  anchor : a∈Ico 0 1
  times : a<L ∧ L<p ∧ p<b ∧ b<q ∧ q<R ∧ R<a+1
  event : b∈D.events
  isolated : ∀ s∈Ioo p q, s∈D.events ↔ s=b
  before : ∀ s∈Ioo p b, IsUnknot (D.family s)
  after : ∀ s∈Ioo b q, ¬IsUnknot (D.family s)
  crossing : ∃ X, D.segments ∩ edge (K.curve a) (K.curve b) '' Icc 0 1 = {X} ∧
    ∀ W : Set Space, IsOpen W → X∈W → ∀ᶠ s in 𝓝 b,
      Slide.SourceFan.RelativeMotion (D.segments \ W) (D.withSegments (D.segments \ W) b)
        (D.withSegments (D.segments \ W) s)

theorem ordinary_event (K : AnalyticKnot) (h : ¬IsUnknot (range K.curve)) : Nonempty (Event K) := by
  obtain ⟨a,L,R,D,b,p,q,ha,e₁,e₂,e₃,e₄,e₅,e₆,ev,iso,y,n,x⟩ := knotted_has_ordinary_transition K h
  exact ⟨⟨a,L,R,b,p,q,D,ha,⟨e₁,e₂,e₃,e₄,e₅,e₆⟩,ev,iso,y,n,x⟩⟩

noncomputable def ControlledSmoothing {K : AnalyticKnot} (E : Event K) (i v w : ℝ) (bad : Finset ℝ) : Prop :=
  i∈E.D.sites ∧ v∈Ioo (0:ℝ) 1 ∧ w∈Ioo (0:ℝ) 1 ∧
  let P := K.curve (E.D.cut i).1
  let Q := K.curve (E.D.cut i).2
  let X := edge P Q v
  let pair := fun h => (Tangle.cornerArc X (K.curve E.a) P h '' Icc (-1:ℝ) 1) ∪
    (Tangle.cornerArc X (K.curve E.b) Q h '' Icc (-1:ℝ) 1)
  X=edge (K.curve E.a) (K.curve E.b) w ∧
  ∀ l u : ℝ, 0<l → l≤u → Disjoint (Icc l u) (bad:Set ℝ) →
    AmbientIsotopicFixing (K.curve '' Icc 0 1) (pair u) (pair l)

theorem before_hole {K : AnalyticKnot} (h : ¬IsUnknot (range K.curve)) :
    ∃ (E : Event K) (i v w : ℝ) (bad : Finset ℝ), ControlledSmoothing E i v w bad := by
  obtain ⟨E⟩ := ordinary_event K h
  obtain ⟨i,hi,v,hv,w,hw,bad,eq,motion⟩ :=
    Tangle.event_pair_off_finite_contacts (nonplanar_of_knotted K h) E.D E.event
  exact ⟨E,i,v,w,bad,hi,hv,hw,eq,motion⟩

noncomputable def closedArc (K : AnalyticKnot) (s t : ℝ) := shortcut K s t

noncomputable def simpleClosure (K : AnalyticKnot) (s t : ℝ) : Prop :=
  Disjoint (edge (K.curve t) (K.curve s) '' Ioo 0 1) (K.curve '' Icc s t)

noncomputable def NonsplitQuad (K : AnalyticKnot) (a l r b : ℝ) : Prop :=
  a<l ∧ l<r ∧ r<b ∧ b<a+1 ∧
  (∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
    edge (K.curve l) (K.curve r) v = edge (K.curve a) (K.curve b) w) ∧
  (∃ t∈({a,l,r,b} : Set ℝ), LinearIndependent ℝ
    ![deriv K.curve t,K.curve r-K.curve l,K.curve b-K.curve a]) ∧
  simpleClosure K a l ∧ simpleClosure K r b ∧
  Disjoint (closedArc K a l) (closedArc K r b) ∧
  ¬SphereSeparated (closedArc K a l) (closedArc K r b)

noncomputable def OriginalPair {K : AnalyticKnot} (E : Event K) : Prop :=
  ∃ i∈E.D.sites, E.b ∈ secantEvents K E.a (E.D.cut i).1 (E.D.cut i).2 E.L E.R ∧
    ∀ ε>0, ∃ a l r b : ℝ,
      |a-E.a|<ε ∧ |l-(E.D.cut i).1|<ε ∧ |r-(E.D.cut i).2|<ε ∧ |b-E.b|<ε ∧
      NonsplitQuad K a l r b

noncomputable def SmoothingTransfer : Prop :=
  ∀ (K : AnalyticKnot), ¬IsUnknot (range K.curve) → ∀ E : Event K,
    OriginalPair E ∨ HasTrefoilHexagon K

noncomputable def OpenRayHit (K : AnalyticKnot) (a l r b : ℝ) : Prop :=
  ∃ s∈Ioo a l, ∃ t∈Ioo (0:ℝ) 1, edge (K.curve a) (K.curve s) t ∈ closedArc K r b

private theorem compact_arc (K : AnalyticKnot) (s t : ℝ) : IsCompact (closedArc K s t) :=
  (isCompact_Icc.image (K.analytic.contDiff (n:=1)).continuous).union
    (isCompact_Icc.image (show Continuous (edge (K.curve t) (K.curve s)) by unfold edge; fun_prop))

theorem open_ray_hit_of_pair {K : AnalyticKnot} {a l r b : ℝ}
    (pair : NonsplitQuad K a l r b) : OpenRayHit K a l r b := by
  obtain ⟨al,_,_,_,_,_,_,_,apart,ns⟩ := pair
  let A := K.curve a
  let L := K.curve l
  let S := closedArc K a l
  let T := closedArc K r b
  let H := Homeomorph.subRight A
  have ha : A∈S := Or.inl ⟨a,⟨le_rfl,al.le⟩,rfl⟩
  have notsep : ¬SphereSeparated (H '' S) (H '' T) := by
    rintro ⟨G,d,dp,hs,ht⟩
    exact ns ⟨H.trans G,d,dp,fun x hx => hs (mem_image_of_mem _ hx),fun x hx => ht (mem_image_of_mem _ hx)⟩
  have clash := radial_hit_of_nonsplit ((compact_arc K a l).image H.continuous)
    ((compact_arc K r b).image H.continuous).isClosed ((Set.nonempty_of_mem ha).image H)
    ((disjoint_image_iff H.injective).mpr apart) notsep
  rw [Set.disjoint_left] at clash
  push_neg at clash
  obtain ⟨_,⟨⟨t,x⟩,⟨ht,y,hy,rfl⟩,rfl⟩,z,hz,eq⟩ := clash
  change z-A=t • (y-A) at eq
  have hit : edge A y t ∈ T := by
    have ez : edge A y t=z := by
      calc
        edge A y t = A + t • (y-A) := by unfold edge; module
        _ = z := by rw [←eq]; abel
    exact ez.symm ▸ hz
  have out : edge A y t ∉ S := fun e => Set.disjoint_left.mp apart e hit
  have interior : t∈Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
    · rintro rfl; exact out (by simpa [edge] using! ha)
    · rintro rfl; exact out (by simpa [edge] using! hy)
  have side (c : ℝ) (hc : c∈Icc (0:ℝ) 1) : edge A (edge L A c) t ∈ S := by
    apply Or.inr
    refine ⟨1-t*(1-c),⟨?_,?_⟩,?_⟩
    · nlinarith [mul_nonneg ht.1 hc.1, ht.2]
    · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hc.2)]
    · unfold edge; module
  rcases hy with ⟨s,hs,rfl⟩|⟨c,hc,rfl⟩
  · refine ⟨s,⟨lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_⟩,t,interior,hit⟩
    · rintro rfl
      exact out (by convert! ha using 1; unfold edge A; module)
    · rintro rfl
      exact out (by simpa [edge] using! side 0 (by simp))
  · exact (out (side c hc)).elim

noncomputable def PairWithHit {K : AnalyticKnot} (E : Event K) : Prop :=
  ∃ i∈E.D.sites, E.b∈secantEvents K E.a (E.D.cut i).1 (E.D.cut i).2 E.L E.R ∧
    ∀ ε>0, ∃ a l r b : ℝ,
      |a-E.a|<ε ∧ |l-(E.D.cut i).1|<ε ∧ |r-(E.D.cut i).2|<ε ∧ |b-E.b|<ε ∧
      NonsplitQuad K a l r b ∧ OpenRayHit K a l r b

theorem hits_after_transfer {K : AnalyticKnot} {E : Event K} (pair : OriginalPair E) :
    PairWithHit E := by
  obtain ⟨i,hi,ev,all⟩ := pair
  refine ⟨i,hi,ev,fun ε hp => ?_⟩
  obtain ⟨a,l,r,b,ha,hl,hr,hb,hp⟩ := all ε hp
  exact ⟨a,l,r,b,ha,hl,hr,hb,hp,open_ray_hit_of_pair hp⟩

private noncomputable def refPoint (m : Bool) (t : ℝ) : Space :=
  liftPoint (torusScreen t) (if m then -torusHeight t else torusHeight t)

private theorem ref_range (m : Bool) : range (refPoint m) = torusTrefoil m := rfl

private theorem ref_period (m : Bool) : Function.Periodic (refPoint m) (2*π) := by
  intro t
  have s (n : ℕ) : sin ((n:ℝ)*(t+2*π)) = sin ((n:ℝ)*t) := by
    rw [mul_add, sin_add_nat_mul_two_pi]
  have c (n : ℕ) : cos ((n:ℝ)*(t+2*π)) = cos ((n:ℝ)*t) := by
    rw [mul_add, cos_add_nat_mul_two_pi]
  have c2 := c 2; have c3 := c 3; have s2 := s 2; have s3 := s 3
  norm_num at c2 c3 s2 s3
  simp only [refPoint,torusScreen,radius,torusHeight,c2,c3,s2,s3]

private instance compactRef (m : Bool) : CompactSpace (torusTrefoil m) := by
  apply isCompact_iff_compactSpace.mp
  rw [←ref_range,←(ref_period m).image_Icc (by positivity) 0]
  apply isCompact_Icc.image
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi; intro i
  cases m <;> fin_cases i <;> simp [refPoint,liftPoint,torusScreen,radius,torusHeight,Function.comp_def] <;> fun_prop

private theorem ref_param {m : Bool} (x : torusTrefoil m) :
    ∃ t∈Ico 0 (2*π), refPoint m t=x.val := by
  obtain ⟨s,hs⟩ := x.property
  obtain ⟨t,ht,eq⟩ := (ref_period m).exists_mem_Ico (by positivity) s 0
  exact ⟨t,by simpa using! ht,eq.symm.trans hs⟩

private noncomputable def doubleSites (m : Bool) : Set Plane :=
  {p | ∃ x y : torusTrefoil m, planar x.val=p ∧ planar y.val=p ∧ x≠y}

private theorem sites_finite (m : Bool) : (doubleSites m).Finite := by
  classical
  apply (toFinite ({torusScreen (π/6),torusScreen (π/2),torusScreen (5*π/6)} : Set Plane)).subset
  rintro p ⟨x,y,hx,hy,ne⟩
  obtain ⟨s,hs,es⟩ := ref_param x
  obtain ⟨t,ht,et⟩ := ref_param y
  have a : torusScreen s=p := (congrArg planar es).trans hx
  have b : torusScreen t=p := (congrArg planar et).trans hy
  have test {u v : ℝ} (hu : 0≤u) (hv : v<2*π) (ord : u<v)
      (e : torusScreen u=torusScreen v) (hp : torusScreen u=p) :
      p ∈ ({torusScreen (π/6),torusScreen (π/2),torusScreen (5*π/6)}:Set Plane) := by
    rcases ((torus_double_points hu hv ord).mp e).2 with rfl|rfl|rfl <;> simp [←hp]
  rcases lt_trichotomy s t with h|rfl|h
  · exact test hs.1 ht.2 h (a.trans b.symm) a
  · exact (ne (Subtype.ext (es.symm.trans et))).elim
  · exact test ht.1 hs.2 h (b.trans a.symm) b

private theorem radius_at_double {m : Bool} {p : Plane} (hp : p∈doubleSites m) :
    p.1^2+p.2^2=4 := by
  obtain ⟨x,y,hx,hy,ne⟩ := hp
  obtain ⟨s,hs,es⟩ := ref_param x
  obtain ⟨t,ht,et⟩ := ref_param y
  have a : torusScreen s=p := (congrArg planar es).trans hx
  have b : torusScreen t=p := (congrArg planar et).trans hy
  have f (u : ℝ) : (torusScreen u).1^2+(torusScreen u).2^2=(radius u)^2 := by
    simp [torusScreen,mul_pow,←mul_add,cos_sq_add_sin_sq]
  have test {u v : ℝ} (hu : 0≤u) (hv : v<2*π) (ord : u<v)
      (e : torusScreen u=torusScreen v) (h : torusScreen u=p) : p.1^2+p.2^2=4 := by
    rw [←h,f]
    rcases ((torus_double_points hu hv ord).mp e).2 with rfl|rfl|rfl <;>
      norm_num [radius,show 3*(π/6)=π/2 by ring,show 3*(π/2)=π/2+π by ring,
        show 3*(5*π/6)=π/2+2*π by ring,cos_add_pi,cos_add_two_pi]
  rcases lt_trichotomy s t with h|rfl|h
  · exact test hs.1 ht.2 h (a.trans b.symm) a
  · exact (ne (Subtype.ext (es.symm.trans et))).elim
  · exact test ht.1 hs.2 h (b.trans a.symm) b

private theorem double_height {m : Bool} {p : Plane} (hp : p∈doubleSites m)
    (x : torusTrefoil m) (hx : planar x.val=p) : x.val 2 = -1 ∨ x.val 2 = 1 := by
  obtain ⟨t,ht,eq⟩ := ref_param x
  have e : torusScreen t=p := (congrArg planar eq).trans hx
  have r := radius_at_double hp
  rw [←e] at r
  have tr : (radius t)^2=4 := by
    simpa [torusScreen,mul_pow,←mul_add,cos_sq_add_sin_sq] using! r
  have pos : 0<radius t := by dsimp [radius]; linarith [neg_one_le_cos (3*t)]
  have zero : cos (3*t)=0 := by dsimp [radius] at tr pos; nlinarith
  have sq := sin_sq_add_cos_sq (3*t)
  rw [zero] at sq
  have z : sin (3*t) = -1 ∨ sin (3*t)=1 := by
    apply or_iff_not_imp_left.mpr; intro n; rcases lt_or_gt_of_ne n with h|h <;> nlinarith [sq]
  rw [←eq]
  cases m <;> rcases z with h|h <;> simp [refPoint,liftPoint,torusHeight,h]

private theorem xyz {x y : Space} (p : planar x=planar y) (h : x 2=y 2) : x=y := by
  ext i; fin_cases i
  · exact congrArg Prod.fst p
  · exact congrArg Prod.snd p
  · exact h

abbrev EdgeParameter := Fin 6 × Ico (0:ℝ) 1

noncomputable def view (c d : ℝ) (x : Space) := Cap.skew 1 2 d (Cap.skew 0 2 c x)

structure DiagramData (K : AnalyticKnot) where
  times : Fin 6 ↪o Ico (0:ℝ) 1
  mirror : Bool
  c : ℝ
  d : ℝ
  index : EdgeParameter ≃ torusTrefoil mirror
  height : C(torusTrefoil mirror,ℝ)
  planeMotion : Time → Plane ≃ₜ Plane
  forward : Continuous (fun z : Time × Plane => planeMotion z.1 z.2)
  inverse : Continuous (fun z : Time × Plane => (planeMotion z.1).symm z.2)
  start : ∀ x, planeMotion 0 x=x
  screen_eq : ∀ s : EdgeParameter,
    planeMotion 1 (planar (view c d (polygonMap (fun i => K.curve (times i)) s))) =
      planar (index s).val
  height_eq : ∀ s : EdgeParameter,
    (view c d (polygonMap (fun i => K.curve (times i)) s)) 2 = height (index s)
  overUnder : ∀ x y : torusTrefoil mirror, planar x.val=planar y.val →
    x.val 2 < y.val 2 → height x < height y

noncomputable def DiagramRealization : Prop :=
  ∀ (K : AnalyticKnot), ¬IsUnknot (range K.curve) →
    ∀ (E : Event K) (i v w : ℝ) (bad : Finset ℝ),
      ControlledSmoothing E i v w bad → Nonempty (DiagramData K)

theorem hexagon_of_diagram {K : AnalyticKnot} (D : DiagramData K) : HasTrefoilHexagon K := by
  classical
  let poly := polygonMap (fun i => K.curve (D.times i))
  let X := torusTrefoil D.mirror
  let p : C(X,Plane) := ⟨fun x => planar x.val,by exact ((show Continuous planar by unfold planar; fun_prop).comp continuous_subtype_val)⟩
  let z : C(X,ℝ) := ⟨fun x => x.val 2, (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).continuous.comp continuous_subtype_val⟩
  have sep {x y : X} (pp : p x=p y) (hh : D.height x = D.height y) : x=y := by
    apply Subtype.ext
    apply xyz pp
    rcases lt_trichotomy (x.val 2) (y.val 2) with h|h|h
    · exact ((D.overUnder x y pp h).ne hh).elim
    · exact h
    · exact ((D.overUnder y x pp.symm h).ne hh.symm).elim
  have emb : Function.Injective poly := by
    intro s t eq
    apply D.index.injective
    apply sep
    · exact (D.screen_eq s).symm.trans ((congrArg (fun x => D.planeMotion 1 (planar (view D.c D.d x))) eq).trans (D.screen_eq t))
    · exact (D.height_eq s).symm.trans ((congrArg (fun x => (view D.c D.d x) 2) eq).trans (D.height_eq t))
  let sites := (sites_finite D.mirror).toFinset
  have unique (x y : X) (eq : p x=p y) (off : p x∉sites) : x=y := by
    by_contra ne
    exact off ((sites_finite D.mirror).mem_toFinset.mpr ⟨x,y,rfl,eq.symm,ne⟩)
  have cross (b : (sites:Set Plane)) : ∃ i j, D.height i < D.height j ∧ z i<z j ∧ ∀ u, p u=b.val → u=i ∨ u=j := by
    have bad := (sites_finite D.mirror).mem_toFinset.mp b.property
    obtain ⟨x,y,hx,hy,ne⟩ := bad
    have different : x.val 2 ≠ y.val 2 := fun e => ne (Subtype.ext (xyz (hx.trans hy.symm) e))
    have build (i j : X) (hi : p i=b.val) (hj : p j=b.val) (less : i.val 2<j.val 2) :
        ∃ i j, D.height i < D.height j ∧ z i<z j ∧ ∀ u, p u=b.val → u=i ∨ u=j := by
      have hb := (sites_finite D.mirror).mem_toFinset.mp b.property
      have zi := double_height hb i hi
      have zj := double_height hb j hj
      have low : i.val 2 = -1 := by rcases zi with e|e <;> rcases zj with g|g <;> linarith
      have high : j.val 2 = 1 := by rcases zi with e|e <;> rcases zj with g|g <;> linarith
      refine ⟨i,j,D.overUnder i j (hi.trans hj.symm) less,less,?_⟩
      intro u hu
      rcases double_height hb u hu with e|e
      · exact Or.inl (Subtype.ext (xyz (hu.trans hi.symm) (e.trans low.symm)))
      · exact Or.inr (Subtype.ext (xyz (hu.trans hj.symm) (e.trans high.symm)))
    rcases lt_or_gt_of_ne different with h|h
    · exact build x y hx hy h
    · exact build y x hy hx h
  let move (x : Space) := liftPoint (D.planeMotion 1 (planar (view D.c D.d x))) ((view D.c D.d x) 2)
  have iso := (Cap.skew_motion 0 2 (by decide) D.c (range poly)).trans
    ((Cap.skew_motion 1 2 (by decide) D.d _).trans
      (lift_plane_motion D.planeMotion D.forward D.inverse D.start _))
  have moveIso : AmbientIsotopic (range poly) (range (move ∘ poly)) := by
    simpa only [←image_comp,←range_comp] using! iso
  have out : range (move ∘ poly) = range (fun x : X => liftPoint (p x) (D.height x)) := by
    have e (s) : move (poly s) = liftPoint (p (D.index s)) (D.height (D.index s)) := by
      unfold move; rw [show poly s = polygonMap (fun i => K.curve (D.times i)) s from rfl,D.screen_eq,D.height_eq]; rfl
    ext y; constructor
    · rintro ⟨s,rfl⟩; exact ⟨D.index s,(e s).symm⟩
    · rintro ⟨x,rfl⟩; exact ⟨D.index.symm x,by simpa using! e (D.index.symm x)⟩
  have ref : range (fun x : X => liftPoint (p x) (z x)) = torusTrefoil D.mirror := by
    have e (x : X) : liftPoint (p x) (z x)=x.val := by ext i; fin_cases i <;> rfl
    ext y; constructor
    · rintro ⟨x,rfl⟩
      change liftPoint (p x) (z x) ∈ torusTrefoil D.mirror
      rw [e x]
      exact x.property
    · intro hy; exact ⟨⟨y,hy⟩,e _⟩
  rw [out] at moveIso
  have fin := lift_same_diagram p D.height z sites unique cross
  rw [ref] at fin
  exact ⟨fun i => (D.times i).val,fun _ _ h => D.times.strictMono h,fun i => (D.times i).property,
    emb,D.mirror,moveIso.trans fin⟩

noncomputable def ExtractFromOriginalPair : Prop :=
  ∀ (K : AnalyticKnot), ¬IsUnknot (range K.curve) → ∀ E : Event K,
    PairWithHit E → Nonempty (DiagramData K)

theorem main_from_transfer_and_extraction
    (transfer : SmoothingTransfer) (extract : ExtractFromOriginalPair) : MainClaim := by
  intro K hK
  obtain ⟨E⟩ := ordinary_event K hK
  rcases transfer K hK E with pair | witness
  · obtain ⟨diagram⟩ := extract K hK E (hits_after_transfer pair)
    exact hexagon_of_diagram diagram
  · exact witness

theorem main_from_diagram_realization (hole : DiagramRealization) : MainClaim := by
  intro K nontrivial
  obtain ⟨E,i,v,w,bad,controlled⟩ := before_hole nontrivial
  obtain ⟨diagram⟩ := hole K nontrivial E i v w bad controlled
  exact hexagon_of_diagram diagram

end Trefoil.OneHole

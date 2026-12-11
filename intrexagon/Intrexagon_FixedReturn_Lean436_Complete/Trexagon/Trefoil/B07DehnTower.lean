import TrexagonCompat
import Trefoil.B07CollaredFilling
import Mathlib.Topology.Homotopy.Lifting

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil
noncomputable section
open private descend from Trefoil.B07CapPasting

noncomputable def diskCoincidences {X : Type*} (f : RoundDisk → X) : Set (RoundDisk × RoundDisk) :=
  {q | f q.1=f q.2}

noncomputable def CoincidenceCover {X : Type*} (f : RoundDisk → X) (n : ℕ) : Prop :=
  ∃ A : Fin n → Set (RoundDisk × RoundDisk), (∀ i, IsPreconnected (A i)) ∧
    (∀ i, A i ⊆ diskCoincidences f) ∧ ∀ q ∈ diskCoincidences f, ∃ i, q∈A i

private noncomputable def diskCenterPoint : RoundDisk := ⟨0,mem_closedBall_zero_iff.mpr (by norm_num)⟩

private noncomputable def contractDisk (a : RoundDisk) (p : Time × RoundDisk) : RoundDisk :=
  ⟨(1-p.1.val) • a.val+p.1.val • p.2.val,(convex_closedBall (0:ℂ) 1)
    a.property p.2.property (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _)⟩

theorem lift_disk_from_one_point {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (f : RoundDisk → X) (cf : Continuous f) (p : E → X) (cov : IsCoveringMap p)
    (a : RoundDisk) (e : E) («over» : f a=p e) :
    ∃ g : RoundDisk → E, Continuous g ∧ ∀ z, p (g z)=f z := by
  let H : C(Time × RoundDisk, X) :=
    ⟨f ∘ contractDisk a,cf.comp (by unfold contractDisk; fun_prop)⟩
  let start : C(RoundDisk,E) := ContinuousMap.const _ e
  have init (z : RoundDisk) : H (0,z)=p (start z) := by
    have zero : contractDisk a (0,z)=a := by apply Subtype.ext; simp [contractDisk]
    exact (congrArg f zero).trans «over»
  let lift := cov.liftHomotopy H start init
  refine ⟨fun z => lift (1,z),lift.continuous.comp (continuous_const.prodMk continuous_id),fun z => ?_⟩
  have act := congrFun (cov.liftHomotopy_lifts H start init) (1,z)
  exact act.trans (congrArg f (show contractDisk a (1,z)=z by apply Subtype.ext; simp [contractDisk]))

theorem lift_disk_to_image_cover {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (f : RoundDisk → X) (cf : Continuous f) (p : E → range f) (cov : IsCoveringMap p) (e : E) :
    ∃ g : RoundDisk → E, Continuous g ∧ ∀ z, (p (g z)).val=f z := by
  obtain ⟨a,«over»⟩ := (p e).property
  obtain ⟨g,cg,lift⟩ := lift_disk_from_one_point (rangeFactorization f) (cf.subtype_mk _)
    p cov a e (Subtype.ext «over»)
  exact ⟨g,cg,fun z => congrArg Subtype.val (lift z)⟩

private theorem section_forces_injectivity {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [PreconnectedSpace E] {p : E → X} (cov : IsCoveringMap p) (s : X → E) (cs : Continuous s)
    (right : ∀ x, p (s x)=x) (x : X) : Function.Injective p := by
  have inv : s ∘ p=id := cov.eq_of_comp_eq (cs.comp cov.continuous) continuous_id
    (funext (fun a => right (p a))) (s x) (congrArg s (right x))
  exact fun a b hab => (congrFun inv a).symm.trans ((congrArg s hab).trans (congrFun inv b))

private theorem descend_disk {X E : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace E]
    (f : RoundDisk → X) (cf : Continuous f) (g : RoundDisk → E) (cg : Continuous g)
    (same : ∀ u v, f u=f v → g u=g v) : ∃ s : range f → E, Continuous s ∧
      ∀ z, s (rangeFactorization f z)=g z :=
  descend (rangeFactorization f) (cf.subtype_mk _) (fun ⟨_,z,hz⟩ => ⟨z,Subtype.ext hz⟩)
    g cg (fun u v h => same u v (congrArg Subtype.val h))

theorem cover_separates_disk_pair {X E : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace E] [PreconnectedSpace E] (f : RoundDisk → X) (cf : Continuous f)
    (p : E → range f) (cov : IsCoveringMap p) (nontrivial : ¬Function.Injective p)
    (g : RoundDisk → E) (cg : Continuous g) (lift : ∀ z, (p (g z)).val=f z) :
    ∃ u v : RoundDisk, f u=f v ∧ g u≠g v := by
  by_contra! same
  obtain ⟨s,cs,acts⟩ := descend_disk f cf g cg same
  apply nontrivial (section_forces_injectivity cov s cs _ (rangeFactorization f diskCenterPoint))
  rintro ⟨_,z,rfl⟩
  exact (congrArg p (acts z)).trans (Subtype.ext (lift z))

theorem neighborhood_cover_separates_disk_pair {V E : Type*} [TopologicalSpace V] [T2Space V]
    [TopologicalSpace E] [PreconnectedSpace E] (f : RoundDisk → V) (cf : Continuous f)
    (r : C(V,range f)) (H : C(Time × V,V)) (start : ∀ x, H (0,x)=(r x).val)
    (finish : ∀ x, H (1,x)=x) (p : E → V) (cov : IsCoveringMap p)
    (nontrivial : ¬Function.Injective p) (g : RoundDisk → E) (cg : Continuous g)
    (lift : ∀ z, p (g z)=f z) :
    ∃ u v : RoundDisk, f u=f v ∧ g u≠g v := by
  by_contra! same
  obtain ⟨s,cs,acts⟩ := descend_disk f cf g cg same
  have right (x : range f) : p (s x)=x.val := by
    obtain ⟨_,z,rfl⟩ := x
    exact (congrArg p (acts z)).trans (lift z)
  let seed : C(V,E) := ⟨s ∘ r,cs.comp r.continuous⟩
  have init (x : V) : H (0,x)=p (seed x) := (start x).trans (right (r x)).symm
  let hom := cov.liftHomotopy H seed init
  let S (x : V) := hom (1,x)
  have cS : Continuous S := hom.continuous.comp (continuous_const.prodMk continuous_id)
  have act (x : V) : p (S x)=x := (congrFun (cov.liftHomotopy_lifts H seed init) (1,x)).trans (finish x)
  exact nontrivial (section_forces_injectivity cov S cS act (f diskCenterPoint))

private theorem count_separated_pieces {X V E : Type*} [TopologicalSpace V] [TopologicalSpace E]
    (f : RoundDisk → X) (p : E → V) (cov : IsCoveringMap p)
    (g : RoundDisk → E) (cg : Continuous g) (lift : ∀ u v, p (g u)=p (g v) ↔ f u=f v)
    (separated : ∃ u v, f u=f v ∧ g u≠g v) {n : ℕ} (h : CoincidenceCover f n) : ∃ m<n, CoincidenceCover g m := by
  classical
  obtain ⟨A,connected,within,all⟩ := h
  let live := Finset.univ.filter (fun i : Fin n => (A i ∩ diskCoincidences g).Nonempty)
  have lives (i : Fin n) : i∈live ↔ (A i ∩ diskCoincidences g).Nonempty := by simp [live]
  have whole {i} (hi : i∈live) : A i ⊆ diskCoincidences g := by
    obtain ⟨v,vA,vg⟩ := (lives i).mp hi
    exact cov.eqOn_of_comp_eqOn (connected i) (cg.comp continuous_fst).continuousOn
      (cg.comp continuous_snd).continuousOn (fun q hq => (lift q.1 q.2).mpr (within i hq)) vA vg
  obtain ⟨u,v,uv,sep⟩ := separated
  obtain ⟨i,inA⟩ := all (u,v) uv
  have lost : i∉live := fun hi => sep (whole hi inA)
  have proper : live ⊂ Finset.univ := Finset.ssubset_iff_of_subset (Finset.subset_univ _)
    |>.mpr ⟨i,Finset.mem_univ i,lost⟩
  let e := Fintype.equivFin ↥live
  refine ⟨Fintype.card ↥live,by simpa using! Finset.card_lt_card proper,
    fun j => A (e.symm j).val,fun j => connected _,fun j => whole (e.symm j).property,?_⟩
  intro q hq
  have base : f q.1=f q.2 := (lift q.1 q.2).mp (congrArg p hq)
  obtain ⟨k,hk⟩ := all q base
  let a : ↥live := ⟨k,(lives k).mpr ⟨q,hk,hq⟩⟩
  refine ⟨e a,?_⟩
  change q∈A (e.symm (e a)).val
  rw [e.symm_apply_apply]; exact hk

theorem coincidence_cover_drops {X E : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace E] [PreconnectedSpace E] (f : RoundDisk → X) (cf : Continuous f)
    (p : E → range f) (cov : IsCoveringMap p) (nontrivial : ¬Function.Injective p)
    (g : RoundDisk → E) (cg : Continuous g) (lift : ∀ z, (p (g z)).val=f z)
    {n : ℕ} (h : CoincidenceCover f n) : ∃ m<n, CoincidenceCover g m :=
  count_separated_pieces f p cov g cg (fun u v => by
    rw [Subtype.ext_iff, lift, lift]) (cover_separates_disk_pair f cf p cov nontrivial g cg lift) h

theorem neighborhood_cover_drops {V E : Type*} [TopologicalSpace V] [T2Space V]
    [TopologicalSpace E] [PreconnectedSpace E] (f : RoundDisk → V) (cf : Continuous f)
    (r : C(V,range f)) (H : C(Time × V,V)) (start : ∀ x, H (0,x)=(r x).val)
    (finish : ∀ x, H (1,x)=x) (p : E → V) (cov : IsCoveringMap p)
    (nontrivial : ¬Function.Injective p) (g : RoundDisk → E) (cg : Continuous g)
    (lift : ∀ z, p (g z)=f z) {n : ℕ} (h : CoincidenceCover f n) :
    ∃ m<n, CoincidenceCover g m :=
  count_separated_pieces f p cov g cg (fun u v => by rw [lift,lift])
    (neighborhood_cover_separates_disk_pair f cf r H start finish p cov nontrivial g cg lift) h

theorem coincidence_cover_of_affine_pieces {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {n : ℕ} (f : RoundDisk → Y)
    (T : Fin n → Set Plane) (conv : ∀ i, Convex ℝ (T i))
    (u : Fin n → Plane → RoundDisk) (cu : ∀ i, ContinuousOn (u i) (T i))
    (onto : ∀ z, ∃ i x, x∈T i ∧ u i x=z)
    (a : Fin n → Plane →ᵃ[ℝ] Y) (linearOn : ∀ i x, x∈T i → f (u i x)=a i x) :
    CoincidenceCover f (n*n) := by
  let R (i j : Fin n) := {q : Plane × Plane | q∈T i ×ˢ T j ∧ a i q.1=a j q.2}
  let A (i j : Fin n) := Prod.map (u i) (u j) '' R i j
  have cv (i j) : Convex ℝ (R i j) := by
    intro x hx y hy s t hs ht sum
    refine ⟨((conv i).prod (conv j)) hx.1 hy.1 hs ht sum,?_⟩
    change a i (s • x.1+t • y.1)=a j (s • x.2+t • y.2)
    rw [Convex.combo_affine_apply sum,Convex.combo_affine_apply sum,hx.2,hy.2]
  have pc (i j) : IsPreconnected (A i j) := (cv i j).isPreconnected.image _
    (((cu i).prodMap (cu j)).mono (fun q hq => hq.1))
  have sub (i j) : A i j⊆diskCoincidences f := by
    rintro _ ⟨q,hq,rfl⟩
    exact (linearOn i q.1 hq.1.1).trans (hq.2.trans (linearOn j q.2 hq.1.2).symm)
  let e : Fin n × Fin n ≃ Fin (n*n) := finProdFinEquiv
  refine ⟨fun k => A (e.symm k).1 (e.symm k).2,fun k => pc _ _,fun k => sub _ _,?_⟩
  intro q hq
  obtain ⟨i,x,hx,eqx⟩ := onto q.1
  obtain ⟨j,y,hy,eqy⟩ := onto q.2
  refine ⟨e (i,j),?_⟩
  change q∈A (e.symm (e (i,j))).1 (e.symm (e (i,j))).2
  rw [e.symm_apply_apply]
  refine ⟨(x,y),⟨⟨hx,hy⟩,?_⟩,Prod.ext eqx eqy⟩
  exact (linearOn i x hx).symm.trans ((congrArg f eqx).trans (hq.trans
    ((congrArg f eqy).symm.trans (linearOn j y hy))))

theorem CollaredExteriorFilling.lift_separates_interior {P : TubeChart} (f : CollaredExteriorFilling P)
    (ep : IsOpenEmbedding P) {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    (p : E → range f.map) (cov : IsCoveringMap p) (nontrivial : ¬Function.Injective p) :
    ∃ g : RoundDisk → E, Continuous g ∧ (∀ z, (p (g z)).val=f.map z) ∧
      (∀ (r : Time) (w : Angle), 1/2<r.val → ∀ z, g z=g (diskRay (r,w)) → z=diskRay (r,w)) ∧
      ∃ u v, ‖u.val‖≤1/2 ∧ ‖v.val‖≤1/2 ∧ f.map u=f.map v ∧ g u≠g v := by
  have inhabited : Nonempty E := by
    cases isEmpty_or_nonempty E with
    | inl h => exact (nontrivial (fun a _ _ => h.false a |>.elim)).elim
    | inr h => exact h
  obtain ⟨e⟩ := inhabited
  obtain ⟨g,cg,lift⟩ := lift_disk_to_image_cover f.map f.cont p cov e
  have projects {u v : RoundDisk} (eq : g u=g v) : f.map u=f.map v :=
    (lift u).symm.trans ((congrArg (fun x => (p x).val) eq).trans (lift v))
  obtain ⟨u,v,hit,sep⟩ := cover_separates_disk_pair f.map f.cont p cov nontrivial g cg lift
  have inside {a b : RoundDisk} (same : f.map a=f.map b) (neq : g a≠g b) : ‖b.val‖≤1/2 := by
    by_contra! large
    obtain ⟨⟨r,w⟩,rfl⟩ := diskRay_onto b
    rw [diskRay_norm] at large
    exact neq (congrArg g (f.unique_on_collar ep r w large a same))
  exact ⟨g,cg,lift,fun r w hr z eq => f.unique_on_collar ep r w hr z (projects eq),
    u,v,inside hit.symm (Ne.symm sep),inside hit sep,hit,sep⟩

structure DiskNeighborhoodLift {V E : Type*} [TopologicalSpace V] [TopologicalSpace E]
    (f : RoundDisk → V) (g : RoundDisk → E) where
  region : Set V
  contains : ∀ z, f z∈region
  returnToImage : C(region, range (fun z => (⟨f z,contains z⟩ : region)))
  deformation : C(Time × region, region)
  start : ∀ x, deformation (0,x)=(returnToImage x).val
  finish : ∀ x, deformation (1,x)=x
  project : E → region
  cover : IsCoveringMap project
  nontrivial : ¬Function.Injective project
  lift : ∀ z, (project (g z)).val=f z

theorem DiskNeighborhoodLift.drops {V E : Type*} [TopologicalSpace V] [T2Space V]
    [TopologicalSpace E] [PreconnectedSpace E] {f : RoundDisk → V} {g : RoundDisk → E}
    (stage : DiskNeighborhoodLift f g) (cf : Continuous f) (cg : Continuous g)
    {n : ℕ} (h : CoincidenceCover f n) : ∃ m<n, CoincidenceCover g m := by
  let F (z : RoundDisk) : stage.region := ⟨f z,stage.contains z⟩
  have eq : diskCoincidences f=diskCoincidences F := by
    ext q
    change f q.1=f q.2 ↔ F q.1=F q.2
    exact ⟨fun h => Subtype.ext h,fun h => congrArg (fun x : stage.region => x.val) h⟩
  have lifted : CoincidenceCover F n := by
    unfold CoincidenceCover at h ⊢
    rwa [←eq]
  exact neighborhood_cover_drops F (cf.subtype_mk _) stage.returnToImage stage.deformation
    stage.start stage.finish stage.project stage.cover stage.nontrivial g cg
    (fun z => Subtype.ext (stage.lift z)) lifted

private theorem tower_count_bound {X : ℕ → Type*} (f : ∀ i, RoundDisk → X i) (k : ℕ)
    (drop : ∀ i<k, ∀ m, CoincidenceCover (f i) m → ∃ r<m, CoincidenceCover (f (i+1)) r)
    {n : ℕ} (initial : CoincidenceCover (f 0) n) : k<n := by
  have bound (i : ℕ) (hi : i≤k) : ∃ m, CoincidenceCover (f i) m ∧ m+i≤n := by
    induction i with
    | zero => exact ⟨n,initial,by omega⟩
    | succ i ih =>
      obtain ⟨m,h,hm⟩ := ih (by omega)
      obtain ⟨r,lt,hr⟩ := drop i (by omega) m h
      exact ⟨r,hr,by omega⟩
  obtain ⟨m,⟨_,_,_,all⟩,hm⟩ := bound k le_rfl
  obtain ⟨i,_⟩ := all (diskCenterPoint,diskCenterPoint) rfl
  have pos := i.isLt
  omega

theorem dehn_tower_length_bound {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, PreconnectedSpace (X (i+1))] (f : ∀ i, RoundDisk → X i) (cf : ∀ i, Continuous (f i))
    (k : ℕ) (step : ∀ i<k, ∃ p : X (i+1) → range (f i), IsCoveringMap p ∧
      ¬Function.Injective p ∧ ∀ z, (p (f (i+1) z)).val=f i z)
    {n : ℕ} (initial : CoincidenceCover (f 0) n) : k<n := by
  apply tower_count_bound f k _ initial
  intro i hi m h
  obtain ⟨p,cov,nontrivial,lift⟩ := step i hi
  exact coincidence_cover_drops (f i) (cf i) p cov nontrivial (f (i+1)) (cf (i+1)) lift h

theorem neighborhood_tower_length_bound {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, PreconnectedSpace (X (i+1))]
    (f : ∀ i, RoundDisk → X i) (cf : ∀ i, Continuous (f i)) (k : ℕ)
    (step : ∀ i<k, Nonempty (DiskNeighborhoodLift (f i) (f (i+1))))
    {n : ℕ} (initial : CoincidenceCover (f 0) n) : k<n := by
  apply tower_count_bound f k _ initial
  intro i hi m h
  obtain ⟨stage⟩ := step i hi
  exact stage.drops (cf i) (cf (i+1)) h

theorem affine_disk_tower_bound {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, PreconnectedSpace (X (i+1))]
    [AddCommGroup (X 0)] [Module ℝ (X 0)]
    (f : ∀ i, RoundDisk → X i) (cf : ∀ i, Continuous (f i)) (k : ℕ)
    (step : ∀ i<k, Nonempty (DiskNeighborhoodLift (f i) (f (i+1))))
    {n : ℕ} (T : Fin n → Set Plane) (conv : ∀ i, Convex ℝ (T i))
    (u : Fin n → Plane → RoundDisk) (cu : ∀ i, ContinuousOn (u i) (T i))
    (onto : ∀ z, ∃ i x, x∈T i ∧ u i x=z)
    (a : Fin n → Plane →ᵃ[ℝ] X 0) (linearOn : ∀ i x, x∈T i → f 0 (u i x)=a i x) :
    k<n*n := neighborhood_tower_length_bound f cf k step
      (coincidence_cover_of_affine_pieces (f 0) T conv u cu onto a linearOn)

universe u

structure TowerDisk where
  target : Type u
  [topology : TopologicalSpace target]
  [hausdorff : T2Space target]
  map : C(RoundDisk,target)

attribute [instance] TowerDisk.topology TowerDisk.hausdorff

noncomputable def TowerDisk.next (s t : TowerDisk.{u}) : Prop :=
  PreconnectedSpace t.target ∧ Nonempty (DiskNeighborhoodLift s.map t.map)

theorem terminal_for_chosen_steps (allowed : TowerDisk.{u} → TowerDisk.{u} → Prop)
    (valid : ∀ v w, allowed v w → TowerDisk.next v w)
    (s : TowerDisk.{u}) {n : ℕ} (h : CoincidenceCover s.map n) :
    ∃ t, Relation.ReflTransGen allowed s t ∧ ∀ w, ¬allowed t w := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases more : ∃ w, allowed s w
    · obtain ⟨w,step⟩ := more
      obtain ⟨cw,⟨move⟩⟩ := valid s w step
      letI := cw
      obtain ⟨m,lt,hm⟩ := move.drops s.map.continuous w.map.continuous h
      obtain ⟨t,path,stop⟩ := ih m lt w hm
      exact ⟨t,path.head step,stop⟩
    · exact ⟨s,.refl,fun w next => more ⟨w,next⟩⟩

theorem finite_tower_reaches_terminal (s : TowerDisk.{u}) {n : ℕ} (init : CoincidenceCover s.map n) :
    ∃ t : TowerDisk.{u}, Relation.ReflTransGen TowerDisk.next s t ∧
      ∀ (U : Set t.target) (inc : ∀ z, t.map z∈U)
        (R : C(U,range (fun z => (⟨t.map z,inc z⟩ : U)))) (H : C(Time × U,U)),
        (∀ x, H (0,x)=(R x).val) → (∀ x, H (1,x)=x) →
        ∀ (E : Type u) [TopologicalSpace E] [T2Space E] [PreconnectedSpace E] (p : E → U),
          IsCoveringMap p → Function.Surjective p → Function.Injective p := by
  obtain ⟨t,path,stop⟩ := terminal_for_chosen_steps TowerDisk.next (fun _ _ step => step) s init
  refine ⟨t,path,?_⟩
  intro U inc R H first last E tE hE cE p cov surj
  by_contra nontrivial
  let f (z : RoundDisk) : U := ⟨t.map z,inc z⟩
  obtain ⟨e,«over»⟩ := surj (f diskCenterPoint)
  obtain ⟨g,cg,lift⟩ := lift_disk_from_one_point f (t.map.continuous.subtype_mk _) p cov
    diskCenterPoint e «over».symm
  let w : TowerDisk.{u} := ⟨E,⟨g,cg⟩⟩
  exact stop w ⟨cE,⟨⟨U,inc,R,H,first,last,p,cov,nontrivial,
    fun z => congrArg (fun x : U => x.val) (lift z)⟩⟩⟩

noncomputable def TwoSheeted {E V : Type*} (p : E → V) : Prop :=
  ∀ y, ∃ a b, a≠b ∧ ∀ x, p x=y ↔ x=a ∨ x=b

noncomputable def TowerDisk.doubleStep (allow : ∀ v : TowerDisk.{u}, Set v.target → Prop)
    (v w : TowerDisk.{u}) : Prop :=
  PreconnectedSpace w.target ∧ ∃ lift : DiskNeighborhoodLift v.map w.map,
    allow v lift.region ∧ TwoSheeted lift.project

theorem finite_double_tower_terminal (allow : ∀ v : TowerDisk.{u}, Set v.target → Prop)
    (s : TowerDisk.{u}) {n : ℕ} (init : CoincidenceCover s.map n) :
    ∃ t, Relation.ReflTransGen (TowerDisk.doubleStep allow) s t ∧
      ∀ (U : Set t.target), allow t U → ∀ (inc : ∀ z, t.map z∈U)
        (R : C(U,range (fun z => (⟨t.map z,inc z⟩ : U)))) (H : C(Time × U,U)),
        (∀ x, H (0,x)=(R x).val) → (∀ x, H (1,x)=x) →
        ∀ (E : Type u) [TopologicalSpace E] [T2Space E] [PreconnectedSpace E] (p : E → U),
          IsCoveringMap p → ¬TwoSheeted p := by
  have valid (v w) (h : TowerDisk.doubleStep allow v w) : TowerDisk.next v w := by
    obtain ⟨cw,lift,_⟩ := h
    exact ⟨cw,⟨lift⟩⟩
  obtain ⟨t,path,stop⟩ := terminal_for_chosen_steps _ valid s init
  refine ⟨t,path,?_⟩
  intro U good inc R H first last E tE hE cE p cov two
  let f (z : RoundDisk) : U := ⟨t.map z,inc z⟩
  obtain ⟨a,b,apart,pair⟩ := two (f diskCenterPoint)
  have pa := (pair a).mpr (.inl rfl)
  have pb := (pair b).mpr (.inr rfl)
  obtain ⟨g,cg,lift⟩ := lift_disk_from_one_point f (t.map.continuous.subtype_mk _) p cov
    diskCenterPoint a pa.symm
  let w : TowerDisk.{u} := ⟨E,⟨g,cg⟩⟩
  let step : DiskNeighborhoodLift t.map w.map := ⟨U,inc,R,H,first,last,p,cov,
    fun inj => apart (inj (pa.trans pb.symm)),fun z => congrArg (fun x : U => x.val) (lift z)⟩
  exact stop w ⟨cE,step,good,two⟩

end
end TrexagonTransfer.BandAnnulus

import TrexagonCompat
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Trefoil.TransverseLevel
import Trefoil.TransverseRailCrossing

namespace Trefoil.Tangle
open Set Filter Metric SplitBand
open scoped Topology NNReal
noncomputable section
open private fullStrand from Trefoil.FullBandSpanningArc
open private shrink_crossing_disks from Trefoil.LocalProductCrossing
open private strand_in_disk nonvanishing_strand from CrossingBands

private theorem sphere_width_mask (D : (ℝ × ℂ) ≃ₜ Space) {k c r : ℝ}
    (hc : c∈Ioo (0:ℝ) 1)
    (ends : ∀ z : Time, z=0 ∨ z=1 → ∀ u : Time, ‖D (chordBand k (z,u))‖≠r) :
    ∃ v : C(ℝ,ℝ), (∀ s, v s∈Icc (0:ℝ) 1) ∧ (∀ s, s≤0 ∨ 1≤s → v s=1) ∧
      (∀ᶠ s in 𝓝 c, v s=0) ∧ ∀ z u : Time, ‖D (chordBand k (z,u))‖=r → v z.val=0 := by
  let bad := {p : Time × Time | ‖D (chordBand k p)‖=r}
  have cc : Continuous (chordBand k) := by change Continuous (fun p : Time × Time => (p.1.val,(p.2.val:ℂ)*crossingStrand k p.1)); fun_prop
  have closed : IsClosed bad := isClosed_eq (D.continuous.comp cc).norm continuous_const
  let A := (fun p : Time × Time => p.1.val) '' bad
  have comp : IsCompact A := closed.isCompact.image (continuous_subtype_val.comp continuous_fst)
  let middle := Icc (c/2) ((c+1)/2)
  have low : 0<c/2 := half_pos hc.1
  have high : (c+1)/2<1 := by linarith [hc.2]
  have within : A ∪ middle ⊆ Ioo (0:ℝ) 1 := by
    rintro s (⟨⟨z,u⟩,hit,rfl⟩|h)
    · exact ⟨lt_of_le_of_ne z.property.1 (fun zero => ends z (.inl (Subtype.ext zero.symm)) u hit),
        lt_of_le_of_ne z.property.2 (fun one => ends z (.inr (Subtype.ext one)) u hit)⟩
    · exact ⟨low.trans_le h.1,h.2.trans_lt high⟩
  obtain ⟨v,v0,v1,rangeV⟩ := exists_continuous_zero_one_of_isClosed (comp.isClosed.union isClosed_Icc)
    isOpen_Ioo.isClosed_compl (Set.disjoint_left.mpr (fun _ hx hy => hy (within hx)))
  have vz : ∀ᶠ s in 𝓝 c, v s=0 := by
    filter_upwards [Ioo_mem_nhds (half_lt_self hc.1) (show c<(c+1)/2 by linarith [hc.2])] with s hs
    exact v0 (.inr (Ioo_subset_Icc_self hs))
  refine ⟨v,rangeV,fun s outside => v1 (by simpa only [mem_compl_iff,mem_Ioo,not_and_or,not_lt] using! outside),vz,fun z u hit => v0 (.inl ⟨(z,u),hit,rfl⟩)⟩

private theorem tapered_width (D : (ℝ × ℂ) ≃ₜ Space) {k c r : ℝ}
    (hc : c∈Ioo (0:ℝ) 1)
    (axis : ∀ t : Time, ‖D (t.val,0)‖=r ↔ t.val=c)
    (ends : ∀ z : Time, z=0 ∨ z=1 → ∀ u : Time, ‖D (chordBand k (z,u))‖≠r) :
    ∃ v : C(ℝ,ℝ), (∀ s, v s∈Icc (0:ℝ) 1) ∧ (∀ s, s≤0 ∨ 1≤s → v s=1) ∧
      (∀ᶠ s in 𝓝 c, v s=0) ∧ ∀ u t : Time,
        ‖D (t.val,(v t.val:ℂ)*(u.val:ℂ)*crossingStrand k t)‖=r ↔ t.val=c := by
  obtain ⟨v,rangeV,v1,vz,v0⟩ := sphere_width_mask D hc ends
  refine ⟨v,rangeV,v1,vz,?_⟩
  intro u t
  constructor
  · intro hit
    let z : Time := ⟨v t.val*u.val,mul_nonneg (rangeV _).1 u.property.1,
      mul_le_one₀ (rangeV _).2 u.property.1 u.property.2⟩
    have clear := v0 t z (by simpa [z,chordBand,mul_assoc] using! hit)
    rw [clear] at hit
    exact (axis t).mp (by simpa using! hit)
  · intro eq
    rw [show v t.val=0 from eq ▸ vz.self_of_nhds]; simpa using! (axis t).mpr eq

private theorem crossing_slope (k l h : ℝ) :
    ∃ B : ℝ, 0<B ∧ ∀ e : Bool, ∀ s t : Time,
      let R (z : Time) := (if e then Complex.exp ((turnAngle l h z.val:ℂ)*Complex.I) else 1)*crossingStrand k z
      ‖R t-R s‖≤B*|t.val-s.val| := by
  let normal (p : ℝ × ℝ) : ℂ := Complex.equivRealProdCLM.symm
    ((1-2*p.1)/2,k*(1-(1-2*p.1)^2))
  let f (p : ℝ × ℝ) := Complex.exp (((2*Real.pi*p.2 : ℝ):ℂ)*Complex.I)*normal p
  have smooth : ContDiff ℝ 1 f := by
    dsimp [f,normal]; apply ContDiff.mul
    · apply Complex.contDiff_exp.comp
      apply ContDiff.mul _ contDiff_const
      exact Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 1 (fun x : ℝ × ℝ => 2*Real.pi*x.2))
    · apply Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff.comp; simp only [div_eq_mul_inv]; fun_prop
  let I := Icc (0:ℝ) 1
  obtain ⟨M,bound⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (I ×ˢ I)).exists_bound_of_continuousOn
    (smooth.continuous_fderiv (by norm_num)).continuousOn
  let C : ℝ≥0 := ⟨max M 0,le_max_right ..⟩
  have lip : LipschitzOnWith C f (I ×ˢ I) := ((convex_Icc (0:ℝ) 1).prod (convex_Icc (0:ℝ) 1)).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => smooth.differentiable (by norm_num) x) (fun x hx => (bound x hx).trans (le_max_left ..))
  let scale : ℝ →L[ℝ] ℝ := (h-l)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let q (x : ℝ) := max 0 (min 1 ((x-l)/(h-l)))
  have Lq : LipschitzWith (‖scale‖₊*(1+0)) q := by
    simpa only [q,scale,div_eq_inv_mul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,Function.comp_def] using!
      ((scale.lipschitz.comp (LipschitzWith.id.sub (LipschitzWith.const l))).const_min 1).const_max 0
  let B := (C:ℝ)*max 1 (‖scale‖)+1
  have coef : 0≤max 1 (‖scale‖) := zero_le_one.trans (le_max_left ..)
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro e s t
  let u (x : Time) := if e then q x.val else 0
  have unit (x : Time) : u x∈I := by cases e <;> simp [u,q,I,max_le_iff]
  have form (x : Time) : f (x.val,u x)=(if e then Complex.exp ((turnAngle l h x.val:ℂ)*Complex.I) else 1)*crossingStrand k x := by
    cases e <;> simp [f,u,normal,crossingStrand,turnAngle,q] <;> rfl
  dsimp only
  rw [←form t,←form s]
  have size := lip.dist_le_mul (x:= (t.val,u t)) ⟨t.property,unit t⟩ (y:= (s.val,u s)) ⟨s.property,unit s⟩
  have delta : dist (u t) (u s)≤‖scale‖*|t.val-s.val| := by
    cases e
    · simp [u]; positivity
    · simpa [u,Real.dist_eq] using! Lq.dist_le_mul t.val s.val
  rw [dist_eq_norm,Prod.dist_eq,Real.dist_eq] at size
  have dm : max |t.val-s.val| (dist (u t) (u s))≤max 1 (‖scale‖)*|t.val-s.val| := max_le
    (by simpa only [one_mul] using! mul_le_mul_of_nonneg_right (le_max_left 1 (‖scale‖)) (abs_nonneg (t.val-s.val)))
    (delta.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _)))
  exact size.trans ((mul_le_mul_of_nonneg_left dm C.property).trans (by dsimp [B]; nlinarith [abs_nonneg (t.val-s.val)]))

private theorem move_rail_closure (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ)) (k : ℝ)
    (A : Time → (ℝ × ℂ) ≃ₜ (ℝ × ℂ))
    (ca : Continuous (fun p : Time × (ℝ × ℂ) => A p.1 p.2))
    (ia : Continuous (fun p : Time × (ℝ × ℂ) => (A p.1).symm p.2))
    (az : ∀ x, A 0 x=x) (outside : ∀ p∈O, A 1 p=p)
    (n f : C(Time,Space)) (fixed : ∀ z, D (A 1 (boundaryRail k false z))=n z)
    (moved : ∀ z, D (A 1 (boundaryRail k true z))=f z) :
    AmbientIsotopic (railClosure D O k) (D '' O ∪ range n ∪ range f) := by
  let H (t : Time) := (D.symm.trans (A t)).trans D
  refine ⟨H,D.continuous.comp (ca.comp (continuous_fst.prodMk (D.symm.continuous.comp continuous_snd))),
    D.continuous.comp (ia.comp (continuous_fst.prodMk (D.symm.continuous.comp continuous_snd))),?_,?_⟩
  · intro x; change D (A 0 (D.symm x))=x; rw [az,D.apply_symm_apply]
  · have act (x) : H 1 (D x)=D (A 1 x) := by simp [H]
    have rest : H 1 '' (D '' O)=D '' O := by
      apply (image_congr (g:=id) ?_).trans (image_id _)
      rintro _ ⟨p,hp,rfl⟩; rw [act,outside _ hp]; rfl
    have rail (e : Bool) (V : C(Time,Space)) (moves : ∀ z, D (A 1 (boundaryRail k e z))=V z) :
        H 1 '' range (fun z => D (boundaryRail k e z))=range V := by
      rw [←range_comp]; exact congrArg range (funext (fun z => (act _).trans (moves z)))
    change H 1 '' (D '' O ∪ _) = _
    have two (S : Bool → Set Space) : (⋃ e, S e)=S true ∪ S false := iSup_bool_eq
    rw [image_union,rest,image_iUnion,two,rail true f moved,rail false n fixed]
    ac_rfl

theorem isotopic_crossing_of_transverse_rail (D : (ℝ × ℂ) ≃ₜ Space)
    (O : Set (ℝ × ℂ)) (compact : IsCompact O) {k j r c : ℝ}
    (nk : k≠0) (sk : |k|<1/4) (sj : |j|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand j) 0 (halfTurn true) {0,1})
    (rp : 0<r) (hc : c∈Ioo (0:ℝ) 1)
    (axis : ∀ t : Time, ‖D (t.val,0)‖=r ↔ t.val=c)
    (ends : ∀ z : Time, z=0 ∨ z=1 → ∀ u : Time, ‖D (chordBand k (z,u))‖≠r)
    (outside : ∀ p∈O, (p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) ∧ ‖D p‖≠r)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt (fun p => ‖D p‖) L (c,0))
    (trans : L (1,0)≠0) :
    AmbientIsotopic (railClosure D O k) (railClosure D O j) := by
  classical
  obtain ⟨mask,bounded,endsOne,near,only⟩ := tapered_width D hc axis ends
  let v := crossingStrand k
  let base : C(Time × Time,ℂ) := ⟨fun p => (mask p.2.val:ℂ)*(p.1.val:ℂ)*v p.2,by fun_prop⟩
  have zero : ∀ᶠ s : ℝ in 𝓝 c, ∀ hs : s∈Icc (0:ℝ) 1, ∀ u : Time, base (u,⟨s,hs⟩)=0 := by
    filter_upwards [near] with s z; intro hs u; simp [base,z]
  obtain ⟨l,h,δ,η,m,lp,lc,ch,h1,dp,ep,mp,vanish,roots⟩ :=
    shell_for_small_rail_perturbations (fun p => ‖D p‖) D.continuous.norm base hc zero only der trans
  have zeroMask {s : ℝ} (hs : s∈Icc l h) : mask s=0 := by
    let t : Time := ⟨s,lp.le.trans hs.1,hs.2.trans h1.le⟩
    have eq := vanish s hs t.property 1
    change (mask s:ℂ)*(1:ℂ)*v t=0 at eq
    rw [mul_one] at eq
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (nonvanishing_strand nk _))
  let levels := (fun p => ‖D p‖) '' O
  have off : r∈levelsᶜ := by rintro ⟨p,mem,eq⟩; exact (outside p mem).2 eq
  obtain ⟨τ,tp,space⟩ := Metric.mem_nhds_iff.mp ((compact.image D.continuous.norm).isClosed.isOpen_compl.mem_nhds off)
  let gap := min r (min δ τ)/2
  have gp : 0<gap := half_pos (lt_min rp (lt_min dp tp))
  have gr : gap<r := by dsimp [gap]; linarith [min_le_left r (min δ τ)]
  have gd : gap<δ := by dsimp [gap]; linarith [min_le_right r (min δ τ),min_le_left δ τ]
  have gt : gap<τ := by dsimp [gap]; linarith [min_le_right r (min δ τ),min_le_right δ τ]
  let a := r-gap
  let b := r+gap
  have ap : 0<a := sub_pos.mpr gr
  have ab : a<b := by dsimp [a,b]; linarith
  have eqc := (axis ⟨c,hc.1.le,hc.2.le⟩).mpr rfl
  have inner : ‖D (c,0)‖∈Ioo a b := eqc.symm ▸ ⟨sub_lt_self _ gp,lt_add_of_pos_right _ gp⟩
  obtain ⟨μ,μp,zone⟩ := Metric.mem_nhds_iff.mp (D.continuous.norm.continuousAt.eventually (isOpen_Ioo.mem_nhds inner))
  let w := min (min (c-l) (h-c)) μ/2
  have wp : 0<w := half_pos (lt_min (lt_min (sub_pos.mpr lc) (sub_pos.mpr ch)) μp)
  let s₀ := c-w
  let s₁ := c+w
  have l₀ : l<s₀ := by dsimp [s₀,w]; linarith [min_le_left (min (c-l) (h-c)) μ,min_le_left (c-l) (h-c)]
  have h₁ : s₁<h := by dsimp [s₁,w]; linarith [min_le_left (min (c-l) (h-c)) μ,min_le_right (c-l) (h-c)]
  have sl : s₀<s₁ := by dsimp [s₀,s₁]; linarith
  have distwin {s : ℝ} (hs : s∈Icc s₀ s₁) : dist s c<μ := by
    have wm : w<μ := by dsimp [w]; linarith [min_le_right (min (c-l) (h-c)) μ]
    change c-w≤s ∧ s≤c+w at hs
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hs.1,hs.2]
  let angle (z : Time) := Complex.exp ((turnAngle s₀ s₁ z.val:ℂ)*Complex.I)
  have angleC : Continuous angle := by dsimp [angle,turnAngle]; fun_prop
  have unit (z : Time) : ‖angle z‖=1 := Complex.norm_exp_ofReal_mul_I _
  obtain ⟨B,Bp,uniformB⟩ := crossing_slope k s₀ s₁
  let d := min (min 1 (m/B)) (min η μ)/2
  have dp' : 0<d := half_pos (lt_min (lt_min one_pos (div_pos mp Bp)) (lt_min ep μp))
  have d1 : d≤1 := by dsimp [d]; linarith [min_le_left (min 1 (m/B)) (min η μ),min_le_left 1 (m/B)]
  have dm : d*B≤m := (le_div_iff₀ Bp).mp (by dsimp [d]; linarith [min_le_left (min 1 (m/B)) (min η μ),min_le_right 1 (m/B),div_pos mp Bp])
  have de : d<η := by dsimp [d]; linarith [min_le_right (min 1 (m/B)) (min η μ),min_le_left η μ]
  have dμ : d<μ := by dsimp [d]; linarith [min_le_right (min 1 (m/B)) (min η μ),min_le_right η μ]
  let width : C(ℝ,ℝ) := ⟨fun s => mask s+(1-mask s)*d,by fun_prop⟩
  have bounds (s) : width s∈Ioc (0:ℝ) 1 := by
    have ⟨low,up⟩ := bounded s
    change 0<mask s+(1-mask s)*d ∧ mask s+(1-mask s)*d≤1
    constructor
    · nlinarith [mul_nonneg low (sub_nonneg.mpr d1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr d1)]
  have we {t : Time} (hs : t.val∈Icc l h) : width t.val=d := by simp [width,zeroMask hs]
  let raw (e : Bool) (t : Time) := (if e then angle t else 1)*v t
  let strand (e : Bool) : C(Time,ℂ) := ⟨fun t => (width t.val:ℂ)*raw e t,by cases e <;> dsimp [raw] <;> fun_prop⟩
  have mag (e : Bool) (t : Time) : ‖raw e t‖=‖v t‖ := by cases e <;> simp [raw,norm_mul,unit]
  have sameOutside (t : Time) (hs : t.val∉Icc s₀ s₁) : angle t=1 := by
    rcases le_total t.val s₀ with low|high
    · simp [angle,turnAngle_before sl low]
    · simp [angle,turnAngle_after sl (le_of_not_ge (fun hh => hs ⟨high,hh⟩)),Complex.exp_two_pi_mul_I]
  have perturb (e : Bool) (t : Time) : ‖strand e t-base (1,t)‖<η := by
    have still : (mask t.val:ℂ)*raw e t=(mask t.val:ℂ)*v t := by
      by_cases turn : t.val∈Icc s₀ s₁
      · rw [zeroMask ⟨l₀.le.trans turn.1,turn.2.trans h₁.le⟩]; simp
      · cases e <;> simp [raw,sameOutside t turn]
    have diff : strand e t-base (1,t)=(((1-mask t.val)*d:ℝ):ℂ)*raw e t := by
      change ((mask t.val+(1-mask t.val)*d:ℝ):ℂ)*raw e t-(mask t.val:ℂ)*(1:ℂ)*v t=_
      rw [mul_one,←still,Complex.ofReal_add,add_mul]; ring
    rw [diff,norm_mul,mag,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (bounded _).2) dp'.le)]
    exact (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr (bounded _).2) dp'.le)
      (strand_in_disk sk t).le).trans_lt ((mul_le_of_le_one_left dp'.le (by linarith [(bounded t.val).1])).trans_lt de)
  have slope (e : Bool) (t j : Time) (ht : t.val∈Icc l h) (hj : j.val∈Icc l h) :
      ‖strand e t-strand e j‖≤m*|t.val-j.val| := by
    change ‖(width t.val:ℂ)*raw e t-(width j.val:ℂ)*raw e j‖≤_
    rw [we ht,we hj,←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg dp'.le]
    calc
      _ ≤ d*(B*|t.val-j.val|) := mul_le_mul_of_nonneg_left (uniformB e j t) dp'.le
      _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right dm (abs_nonneg _)
  let n : C(Time,Space) := ⟨fun t => D (t.val,0),by fun_prop⟩
  let world (e : Bool) : C(Time,Space) := ⟨fun t => D (t.val,strand e t),by fun_prop⟩
  have inRange (ρ : Icc a b) : ρ.val∈Icc (r-δ) (r+δ) :=
    ⟨(by dsimp [a]; linarith : r-δ≤a).trans ρ.property.1,ρ.property.2.trans (by dsimp [b]; linarith)⟩
  have nr (ρ : Icc a b) : ∃! t : Time, ‖n t‖=ρ.val := by
    exact roots 0 0 (fun t => by simpa [base] using! ep)
      (fun t j _ _ => by simpa using! mul_nonneg mp.le (abs_nonneg (t.val-j.val))) _ (inRange ρ)
  have wr (e : Bool) (ρ : Icc a b) : ∃! t : Time, ‖world e t‖=ρ.val :=
    roots 1 (strand e) (perturb e) (slope e) _ (inRange ρ)
  have dis (e : Bool) : Disjoint (range (world e)) (range n) := by
    apply Set.disjoint_left.mpr; rintro _ ⟨t,rfl⟩ ⟨j,eq⟩
    have nz : raw e t≠0 := norm_ne_zero_iff.mp (by rw [mag]; exact norm_ne_zero_iff.mpr (nonvanishing_strand nk _))
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (bounds t.val).1.ne') nz) (congrArg Prod.snd (D.injective eq.symm))
  have rest (x) (hx : x∈D '' O) : ‖x‖≤a ∨ b≤‖x‖ := by
    obtain ⟨p,hp,rfl⟩ := hx
    by_cases small : ‖D p‖≤a
    · exact .inl small
    · right; apply le_of_not_gt; intro below
      have ds : dist ‖D p‖ r<τ := by rw [Real.dist_eq,abs_lt]; dsimp [a,b] at small below; constructor <;> linarith
      exact space ds ⟨p,hp,rfl⟩
  have agree (t : Time) : world false t=world true t ∨
      (‖world false t‖∈Ioo a b ∧ ‖world true t‖∈Ioo a b) := by
    by_cases hit : t.val∈Icc s₀ s₁
    · right
      have near (e : Bool) : ‖world e t‖∈Ioo a b := by
        apply zone
        change max (dist t.val c) (dist (strand e t) 0) < μ
        apply max_lt (distwin hit)
        rw [dist_zero_right]; change ‖(width t.val:ℂ)*raw e t‖<μ
        rw [we ⟨l₀.le.trans hit.1,hit.2.trans h₁.le⟩,norm_mul,mag,Complex.norm_real,Real.norm_of_nonneg dp'.le]
        exact (mul_le_of_le_one_right dp'.le (strand_in_disk sk _).le).trans_lt dμ
      exact ⟨near false,near true⟩
    · left; simp [world,strand,raw,sameOutside t hit]
  have shell := isotopic_of_unique_rail_intersections ap ab n (world false) (world true) (D '' O)
    (fun V mem => by rcases mem with eq|eq|eq <;> subst V; exacts [nr,wr false,wr true]) (dis false) (dis true) rest agree
  obtain ⟨A,ca,ia,az,af,scale⟩ := shrink_crossing_disks nk sk width bounds (fun s out => by simp [width,endsOne s out])
  obtain ⟨J,cj,ij,jz,jf,rot,_⟩ := localize_actual_band_twist sk sj lo hi (lp.trans l₀) sl (h₁.trans h1)
  have knotL := move_rail_closure D O k A ca ia az (fun p hp => af 1 _ _ (outside p hp).1) n (world false)
    (fun z => by simpa [boundaryRail,chordBand,n] using! congrArg D (scale z 0 (by simp)))
    (fun z => by simpa [boundaryRail,chordBand,world,strand,raw,v] using! congrArg D (scale z (v z) le_rfl))
  let P (t : Time) := (J t).trans (A t)
  have knotR := move_rail_closure D O j P (ca.comp (continuous_fst.prodMk cj)) (ij.comp (continuous_fst.prodMk ia))
    (fun x => by change A 0 (J 0 x)=x; rw [jz,az])
    (fun p hp => by change A 1 (J 1 p)=p; rw [jf 1 _ _ (outside p hp).1,af 1 _ _ (outside p hp).1]) n (world true)
    (fun z => by
      change D (A 1 (J 1 (chordBand j (z,0))))=_
      rw [rot]; change D (A 1 (z.val,angle z*((0:ℂ)*v z)))=n z
      simp [scale z 0 (by simp),n])
    (fun z => by
      change D (A 1 (J 1 (chordBand j (z,1))))=_
      rw [rot]; change D (A 1 (z.val,angle z*((1:ℂ)*v z)))=_
      rw [one_mul,scale _ _ (by rw [norm_mul,unit,one_mul])]
      simp [world,strand,raw])
  exact knotL.trans (shell.trans knotR.symm)

end
end Trefoil.Tangle

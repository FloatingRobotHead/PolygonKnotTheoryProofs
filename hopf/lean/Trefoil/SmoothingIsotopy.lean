import TrexagonCompat
import Trefoil.SmoothingContacts
import Trefoil.Tube

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology NNReal ENNReal

noncomputable def movingStrip (X A B : Space) (l u : ℝ) :=
  (fun q : ℝ × ℝ => cornerArc X A B q.1 q.2) ''
    {q ∈ Icc l u ×ˢ Icc (-1:ℝ) 1 | |q.2| ≤ q.1}

private theorem strip_compact (X A B : Space) (l u : ℝ) : IsCompact (movingStrip X A B l u) := by
  apply IsCompact.image
  · exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le (continuous_abs.comp continuous_snd) continuous_fst)
  · unfold cornerArc; fun_prop

theorem corner_profile_isotopy (X A B : Space) (p : Space →L[ℝ] ℝ)
    (pa : p (A-X) = -1) (pb : p (B-X)=1)
    {l u : ℝ} (order : l≤u) (height : ℝ → ℝ) (cont : Continuous height)
    (bounds : ∀ x, height x ∈ Icc l u) {R : Set Space} (closed : IsClosed R)
    (clear : Disjoint (movingStrip X A B l u) R) :
    AmbientIsotopicFixing R (cornerArc X A B u '' Icc (-1:ℝ) 1)
      ((fun x => cornerArc X A B (height x) x) '' Icc (-1:ℝ) 1) := by
  classical
  let S := movingStrip X A B l u
  obtain ⟨d,dp,gap⟩ := Metric.exists_pos_forall_lt_edist (strip_compact X A B l u) closed clear
  let δ : ℝ := d
  have pos : 0<δ := dp
  let w (x : Space) := if R.Nonempty then min δ (infDist x R) else δ
  have lip : LipschitzWith 1 w := by
    by_cases h : R.Nonempty
    · simpa [w,h,min_comm] using! (lipschitz_infDist_pt R).min_const δ
    · simpa [w,h] using! (LipschitzWith.const' (K:=1) δ : LipschitzWith 1 (fun _ : Space => δ))
  have wr (x) (hx : x∈R) : w x=0 := by simp [w,show R.Nonempty from ⟨x,hx⟩,infDist_zero_of_mem hx,pos.le]
  have ws (x) (hx : x∈S) : w x=δ := by
    by_cases h : R.Nonempty
    · apply (if_pos h).trans
      apply min_eq_left
      apply (le_infDist h).mpr
      intro y hy
      have e := gap x hx y hy
      rw [edist_nndist,ENNReal.coe_lt_coe] at e
      exact (show (d:ℝ)<dist x y from e).le
    · simp [w,h]
  let V := ((1/2:ℝ) • ((A-X)+(B-X)))
  have pv : p V=0 := by simp [V,pa,pb]
  have proj (h x : ℝ) : p (cornerArc X A B h x) - p X=x := by simp [cornerArc,pa,pb]; ring
  let arc (h : ℝ) := (fun x => cornerArc X A B (max (height x) h) x) '' Icc (-1:ℝ) 1
  have advance {g h : ℝ} (hg : l ≤ g) (gh : g≤h) (hu : h≤u)
      (step : (h-g)*‖V‖≤δ/2) : AmbientIsotopicFixing R (arc h) (arc g) := by
    let f (k s : ℝ) := max (max |s-p X| (height (s-p X))) k
    let D : C(ℝ,Space) := ⟨fun s => ((f g s-f h s)/δ) • V,by dsimp [f]; fun_prop⟩
    have zero s : p (D s)=0 := by simp [D,pv]
    have small s : ‖D s‖≤1/2 := by
      change ‖((f g s-f h s)/δ) • V‖ ≤ 1/2
      rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos pos,div_mul_eq_mul_div,(div_le_iff₀ pos)]
      have b : |f g s-f h s| ≤ h-g := by
        simpa [f,max_comm,abs_of_nonpos (sub_nonpos.mpr gh),neg_sub] using! abs_max_sub_max_le_abs g h (max |s-p X| (height (s-p X)))
      linarith [mul_le_mul_of_nonneg_right b (norm_nonneg V)]
    let M (y : Space) := y+w y • D (p y)
    have point (x) (hx : x∈Icc (-1:ℝ) 1) :
        M (cornerArc X A B (max (height x) h) x) = cornerArc X A B (max (height x) g) x := by
      change cornerArc X A B (max (height x) h) x + w _ •
        (((f g (p _) - f h (p _))/δ) • V) = _
      simp only [f,proj]
      by_cases m : max |x| (height x) ≤ h
      · have hit : cornerArc X A B (max (height x) h) x ∈ S := by
          rw [max_eq_right ((le_max_right ..).trans m)]
          exact ⟨(h,x),⟨⟨⟨hg.trans gh,hu⟩,hx⟩,(le_max_left ..).trans m⟩,rfl⟩
        rw [ws _ hit,smul_smul]
        have cancel (z : ℝ) : δ*(z/δ)=z := by field_simp
        rw [cancel]
        dsimp [cornerArc,V]
        simp only [← max_assoc]
        module
      · have le := le_of_not_ge m
        simp only [cornerArc,← max_assoc,max_eq_left (gh.trans le),max_eq_left le,
          sub_self,zero_div,zero_smul,smul_zero,add_zero]
    obtain ⟨H,c,i,start,fixed,im⟩ := Cap.fiber_shift_fixing p D zero small w lip (arc h)
    refine ⟨H,c,i,start,fun t x hx => fixed t x (wr x hx),?_⟩
    rw [im]
    change M '' ((fun x => cornerArc X A B (max (height x) h) x) '' _) = _
    rw [←image_comp]
    exact image_congr point
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(u-l)*‖V‖/δ+1)
  have hn : 0<(N:ℝ) := by linarith [div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (sub_nonneg.mpr order)) (norm_nonneg V)) pos.le]
  let step := (u-l)/(N:ℝ)
  have spos : 0≤step := div_nonneg (sub_nonneg.mpr order) hn.le
  have bound : step*‖V‖≤δ/2 := by
    have q : 2*(u-l)*‖V‖/δ < N := by linarith
    have v := (div_lt_iff₀ pos).mp q
    dsimp [step]
    rw [div_mul_eq_mul_div,div_le_iff₀ hn]
    linarith
  let time (n : ℕ) := u-n*step
  have last : time N=l := by dsimp [time,step]; field_simp <;> ring
  have chain (n : ℕ) (leN : n≤N) : AmbientIsotopicFixing R (arc u) (arc (time n)) := by
    induction n with
    | zero => simpa [time] using! AmbientIsotopicFixing.refl R (arc u)
    | succ n ih =>
      apply (ih (Nat.le_of_succ_le leN)).trans
      apply advance
      · rw [←last]
        dsimp [time]
        have e : ((n+1:ℕ):ℝ)≤N := by exact_mod_cast leN
        linarith [mul_le_mul_of_nonneg_right e spos]
      · dsimp [time]; push_cast; linarith
      · dsimp [time]; linarith [mul_nonneg (show (0:ℝ)≤n by positivity) spos]
      · simpa [time,Nat.cast_succ,add_mul] using! bound
  simpa only [last,arc,max_eq_right (bounds _).2,max_eq_left (bounds _).1] using! chain N le_rfl

theorem corner_interval_isotopy (X A B : Space) (p : Space →L[ℝ] ℝ)
    (pa : p (A-X) = -1) (pb : p (B-X)=1)
    {l u : ℝ} (order : l≤u) {R : Set Space} (closed : IsClosed R)
    (clear : Disjoint (movingStrip X A B l u) R) :
    AmbientIsotopicFixing R (cornerArc X A B u '' Icc (-1:ℝ) 1)
      (cornerArc X A B l '' Icc (-1:ℝ) 1) := by
  exact corner_profile_isotopy X A B p pa pb order (fun _ => l) continuous_const
    (fun _ => ⟨le_rfl,order⟩) closed clear

private theorem corner_projection (X A B velocity : Space)
    (ind : LinearIndependent ℝ ![velocity,A-X,B-X]) :
    ∃ p : Space →L[ℝ] ℝ, p (A-X) = -1 ∧ p (B-X)=1 := by
  let v : Fin 3 → Space := ![velocity,A-X,B-X]
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  have bv : (basis : Fin 3 → Space) = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let N (j : Fin 3) : Space →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (basis.coord j)
  have coord (i j : Fin 3) : N j (v i) = if i=j then 1 else 0 := by
    rw [←bv]
    simp [N,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  let p := N 2 - N 1
  have pa : p (A-X) = -1 := by
    change N 2 (v 1) - N 1 (v 1) = -1
    rw [coord,coord]; norm_num [show (1:Fin 3)≠2 by decide]
  have pb : p (B-X) = 1 := by
    change N 2 (v 2) - N 1 (v 2) = 1
    rw [coord,coord]; norm_num [show (2:Fin 3)≠1 by decide]
  exact ⟨p,pa,pb⟩

theorem source_isotopy_off_contacts (K : AnalyticKnot) (np : ¬LiesInPlane K)
    (X A B velocity : Space) (lo hi : ℝ)
    (ind : LinearIndependent ℝ ![velocity,A-X,B-X]) :
    ∃ bad : Finset ℝ, ∀ l u : ℝ, l≤u → Disjoint (Icc l u) (bad : Set ℝ) →
      AmbientIsotopicFixing (K.curve '' Icc lo hi) (cornerArc X A B u '' Icc (-1:ℝ) 1)
        (cornerArc X A B l '' Icc (-1:ℝ) 1) := by
  classical
  obtain ⟨p,pa,pb⟩ := corner_projection X A B velocity ind
  let f := finite_movingContacts K np X A B velocity lo hi ind
  refine ⟨f.toFinset,?_⟩
  intro l u order miss
  apply corner_interval_isotopy X A B p pa pb order
    (isCompact_Icc.image ((K.analytic.contDiff (n:=1)).continuous)).isClosed
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨h,x⟩,⟨⟨hh,_⟩,hx⟩,rfl⟩ ⟨t,ht,eq⟩
  exact Set.disjoint_left.mp miss hh (f.mem_toFinset.mpr ⟨t,ht,x,hx,eq⟩)

private theorem keep_other {R T U V : Set Space}
    (iso : AmbientIsotopicFixing (R∪T) U V) :
    AmbientIsotopicFixing R (U∪T) (V∪T) := by
  obtain ⟨H,c,i,z,f,e⟩ := iso
  refine ⟨H,c,i,z,fun t x hx => f t x (Or.inl hx),?_⟩
  rw [image_union,e]
  have eq : H 1 '' T = T := by
    simpa using! (image_congr (g:=id) (fun x hx => f 1 x (Or.inr hx)) : H 1 '' T = id '' T)
  rw [eq]

theorem labelled_smoothing_on_clear_interval (A B P Q X velocity : Space) {w v : ℝ}
    (hw : w∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (atR : X=edge A B w) (atC : X=edge P Q v)
    (ind : LinearIndependent ℝ ![velocity,Q-P,B-A])
    {l u : ℝ} (pos : 0<l) (order : l≤u) {R : Set Space} (closed : IsClosed R)
    (clear : Disjoint (movingStrip X A P l u ∪ movingStrip X B Q l u) R) :
    let L := fun h => cornerArc X A P h '' Icc (-1:ℝ) 1
    let H := fun h => cornerArc X B Q h '' Icc (-1:ℝ) 1
    AmbientIsotopicFixing (R ∪ H u) (L u) (L l) ∧ AmbientIsotopicFixing (R ∪ L l) (H u) (H l) := by
  dsimp only
  obtain ⟨di,dj⟩ := corner_directions_independent A B P Q X velocity hw hv atR atC ind
  obtain ⟨p,pa,pb⟩ := corner_projection _ _ _ _ di
  obtain ⟨q,qa,qb⟩ := corner_projection _ _ _ _ dj
  have cl (F G : Space) (h : ℝ) : IsClosed (cornerArc X F G h '' Icc (-1:ℝ) 1) := by
    apply IsCompact.isClosed
    apply isCompact_Icc.image
    unfold cornerArc; fun_prop
  have apart h (hp : 0<h) k (kp : 0<k) :=
    (oriented_connectors_at_heights A B P Q X velocity hv hw atC atR ind h hp k kp).2.2
  have dl : Disjoint (movingStrip X A P l u) (cornerArc X B Q u '' Icc (-1:ℝ) 1) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨h,x⟩,⟨⟨hh,_⟩,_⟩,rfl⟩ ⟨y,_,eq⟩
    exact Set.disjoint_left.mp (apart h (pos.trans_le hh.1) u (pos.trans_le order)) ⟨x,rfl⟩ ⟨y,eq⟩
  have dh : Disjoint (movingStrip X B Q l u) (cornerArc X A P l '' Icc (-1:ℝ) 1) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨h,x⟩,⟨⟨hh,_⟩,_⟩,rfl⟩ ⟨y,_,eq⟩
    exact Set.disjoint_left.mp (apart l pos h (pos.trans_le hh.1)) ⟨y,eq⟩ ⟨x,rfl⟩
  exact ⟨corner_interval_isotopy X A P p pa pb order (closed.union (cl B Q u))
    (disjoint_union_right.mpr ⟨clear.mono_left subset_union_left,dl⟩),
    corner_interval_isotopy X B Q q qa qb order (closed.union (cl A P l))
    (disjoint_union_right.mpr ⟨clear.mono_left subset_union_right,dh⟩)⟩

theorem smoothing_pair_on_clear_interval (A B P Q X velocity : Space) {w v : ℝ}
    (hw : w∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (atR : X=edge A B w) (atC : X=edge P Q v)
    (ind : LinearIndependent ℝ ![velocity,Q-P,B-A])
    {l u : ℝ} (pos : 0<l) (order : l≤u) {R : Set Space} (closed : IsClosed R)
    (clear : Disjoint (movingStrip X A P l u ∪ movingStrip X B Q l u) R) :
    let L := fun h => cornerArc X A P h '' Icc (-1:ℝ) 1
    let H := fun h => cornerArc X B Q h '' Icc (-1:ℝ) 1
    AmbientIsotopicFixing R (L u ∪ H u) (L l ∪ H l) := by
  obtain ⟨left,right⟩ := labelled_smoothing_on_clear_interval A B P Q X velocity hw hv atR atC ind pos order closed clear
  apply (keep_other left).trans
  simpa only [union_comm] using! keep_other right

private theorem clear_strip_of_no_contacts {K : AnalyticKnot} {X A B : Space}
    {a b l u : ℝ} (miss : Disjoint (Icc l u) (movingContacts K X A B a b)) :
    Disjoint (movingStrip X A B l u) (K.curve '' Icc a b) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨h,x⟩,⟨⟨hh,_⟩,hx⟩,rfl⟩ ⟨t,ht,eq⟩
  exact Set.disjoint_left.mp miss hh ⟨t,ht,x,hx,eq⟩

theorem event_pair_off_finite_contacts {K : AnalyticKnot} (np : ¬LiesInPlane K)
    {a L R b : ℝ} (D : ResolvedSweep K a L R) (ev : b∈D.events) :
    ∃ i ∈ D.sites, ∃ v ∈ Ioo (0:ℝ) 1, ∃ w ∈ Ioo (0:ℝ) 1, ∃ bad : Finset ℝ,
      let P := K.curve (D.cut i).1
      let Q := K.curve (D.cut i).2
      let X := edge P Q v
      let pair := fun h => (cornerArc X (K.curve a) P h '' Icc (-1:ℝ) 1) ∪
        (cornerArc X (K.curve b) Q h '' Icc (-1:ℝ) 1)
      X=edge (K.curve a) (K.curve b) w ∧
      ∀ l u : ℝ, 0<l → l≤u → Disjoint (Icc l u) (bad:Set ℝ) →
        AmbientIsotopicFixing (K.curve '' Icc 0 1) (pair u) (pair l) := by
  classical
  obtain ⟨i,hi,hb,v,hv,w,hw,hit⟩ := mem_iUnion₂.mp ev
  let P := K.curve (D.cut i).1
  let Q := K.curve (D.cut i).2
  let A := K.curve a
  let B := K.curve b
  let X := edge P Q v
  have atR : X=edge A B w := hit
  have ind := D.transverse i hi b ⟨hb,v,hv,w,hw,hit⟩
  obtain ⟨di,dj⟩ := corner_directions_independent A B P Q X _ hw hv atR rfl ind
  let f := (finite_movingContacts K np X A P _ 0 1 di).union (finite_movingContacts K np X B Q _ 0 1 dj)
  refine ⟨i,hi,v,hv,w,hw,f.toFinset,atR,?_⟩
  intro l u pos order miss
  rw [f.coe_toFinset] at miss
  apply smoothing_pair_on_clear_interval A B P Q X _ hw hv atR rfl ind pos order
    (isCompact_Icc.image ((K.analytic.contDiff (n:=1)).continuous)).isClosed
  exact disjoint_union_left.mpr ⟨clear_strip_of_no_contacts (miss.mono_right subset_union_left),
    clear_strip_of_no_contacts (miss.mono_right subset_union_right)⟩

end Trefoil.Tangle

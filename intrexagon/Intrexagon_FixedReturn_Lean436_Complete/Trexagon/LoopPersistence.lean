import TrexagonCompat
import EndpointBall
import TrimmedMotion

namespace Trefoil.OneHole.Extraction
open Set Metric Filter EndpointBall
open scoped Topology
noncomputable section

private theorem flip_edge (X Y : Space) (k : ℝ) : edge Y X (1-k)=edge X Y k := by unfold edge; module

private theorem compact_closed_arc (K : AnalyticKnot) (a b : ℝ) : IsCompact (closedArc K a b) :=
  (isCompact_Icc.image (K.analytic.contDiff (n:=1)).continuous).union
    (isCompact_Icc.image (by unfold edge; fun_prop))

private theorem trim_displacement (J : Space ≃ₜ Space) {A B u v : Space} {r : ℝ}
    (pos : 0<r) (apart : Disjoint (ball A r) (ball B r))
    (fixed : ∀ x∉ball A r ∪ ball B r,J x=x)
    (au : u∈ball A r) (bv : v∈ball B r) (fu : J u=u) (fv : J v=v) (x : Space) :
    dist (J x) x ≤ 2*r := by
  have part {A B u : Space} (dis : Disjoint (ball A r) (ball B r)) (hu : u∈ball A r)
      (eq : J u=u) (off : ∀ z∉ball A r ∪ ball B r,J z=z) : MapsTo J (ball A r) (ball A r) := by
    have cover : J '' ball A r ⊆ ball A r ∪ ball B r := by
      rintro _ ⟨y,hy,rfl⟩
      by_contra out
      have e := J.injective (off (J y) out)
      exact out (e.symm ▸ Or.inl hy)
    have conn := (convex_ball A r).isPreconnected.image J J.continuous.continuousOn
    rcases conn.subset_or_subset isOpen_ball isOpen_ball dis cover with yes|no
    · exact fun y hy => yes (mem_image_of_mem J hy)
    · exact (disjoint_left.mp dis hu (eq ▸ no (mem_image_of_mem J hu))).elim
  by_cases here : x∈ball A r ∪ ball B r
  · rcases here with h|h
    · have k := part apart au fu fixed h
      exact (dist_triangle (J x) A x).trans (by linarith [mem_ball.mp k,mem_ball.mp h,dist_comm A x])
    · have k := part apart.symm bv fv (by rwa [union_comm]) h
      exact (dist_triangle (J x) B x).trans (by linarith [mem_ball.mp k,mem_ball.mp h,dist_comm B x])
  · simp [fixed x here,pos.le]

theorem closed_arc_persistence_with_tolerance (K : AnalyticKnot) (np : ¬LiesInPlane K) {a b : ℝ}
    {tol : ℝ} (tp : 0<tol) (ab : a<b) (span : b<a+1) (simple : simpleClosure K a b) {T : Set Space}
    (closedT : IsClosed T) (apart : Disjoint (edge (K.curve a) (K.curve b) '' Icc 0 1) T) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), simpleClosure K p.1 p.2 →
      ∃ H : Space ≃ₜ Space, (∀ x, dist (H x) x < tol) ∧ (∀ x∈T,H x=x) ∧ H '' closedArc K a b=closedArc K p.1 p.2 ∧
        ∀ u ∈ Icc (0:ℝ) 1, H (edge (K.curve a) (K.curve b) u)=edge (K.curve p.1) (K.curve p.2) u := by
  let A := K.curve a
  let B := K.curve b
  have cf := (K.analytic.contDiff (n:=1)).continuous
  have ne : A≠B := (curve_distinct_short K ab span).symm
  have da : A∉T := Set.disjoint_left.mp apart ⟨0,by simp,by simp [A,edge]⟩
  have db : B∉T := Set.disjoint_left.mp apart ⟨1,by simp,by simp [B,edge]⟩
  obtain ⟨δa,ap,awayA⟩ := Metric.mem_nhds_iff.mp (closedT.isOpen_compl.mem_nhds da)
  obtain ⟨δb,bp,awayB⟩ := Metric.mem_nhds_iff.mp (closedT.isOpen_compl.mem_nhds db)
  let η := min (min δa δb) (min (dist A B/3) (tol/8))
  have ep : 0<η := lt_min (lt_min ap bp) (lt_min (div_pos (dist_pos.mpr ne) (by norm_num)) (by positivity))
  have dis : Disjoint (ball A η) (ball B η) := ball_disjoint_ball (by
    have h : η≤dist A B/3 := (min_le_right ..).trans (min_le_left ..); linarith only [h,ep])
  have aoff {x} (hx : x∈T) : η≤dist x A := le_of_not_gt (fun h =>
    awayA (show x∈ball A δa from h.trans_le ((min_le_left ..).trans (min_le_left ..))) hx)
  have boff {x} (hx : x∈T) : η≤dist x B := le_of_not_gt (fun h =>
    awayB (show x∈ball B δb from h.trans_le ((min_le_left ..).trans (min_le_right ..))) hx)
  have outside {x} (hx : x∈T) : x∉ball A η ∪ ball B η := fun h =>
    h.elim (not_lt_of_ge (aoff hx)) (not_lt_of_ge (boff hx))
  obtain ⟨s,f,as',sf,fb,basis,sball,fball,uniform⟩ := uniform_two_end_trim_fixing_chord K np ab span ep dis
  have orig := uniform.self_of_nhds
  obtain ⟨_,_,radiusA,radiusB,trim⟩ := orig
  obtain ⟨H₀,h₀,baseimg,baseChord⟩ := trim simple
  let core := K.curve '' Icc s f
  let Q := core ∪ T
  have qclosed : IsClosed Q := (isCompact_Icc.image cf).isClosed.union closedT
  have hasQ : Q.Nonempty := ⟨_,Or.inl ⟨s,left_mem_Icc.mpr sf.le,rfl⟩⟩
  have clear : Disjoint (edge A B '' Icc 0 1) Q := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ (⟨t,ht,eq⟩|inT)
    · have h₁ := as'.trans_le ht.1
      have h₂ := ht.2.trans_lt fb
      rcases hu.1.eq_or_lt with z|lo
      · exact curve_distinct_short K h₁ (h₂.trans span) (by simpa [←z,edge,A] using! eq)
      rcases hu.2.eq_or_lt with z|hi
      · exact (curve_distinct_short K h₂ (by linarith)).symm (by simpa [z,edge,B] using! eq)
      apply Set.disjoint_left.mp simple _ (mem_image_of_mem K.curve (show t∈Icc a b from ⟨h₁.le,h₂.le⟩))
      exact ⟨1-u,⟨by linarith,by linarith⟩,(flip_edge A B u).trans eq.symm⟩
    · exact Set.disjoint_left.mp apart ⟨u,hu,rfl⟩ inT
  have radA : ∀ x∈Q, dist (K.curve s) A≤dist x A := by
    rintro _ (⟨t,ht,rfl⟩|hx)
    · exact radiusA t ht
    · exact (show dist _ A<η from sball).le.trans (aoff hx)
  have radB : ∀ x∈Q, dist (K.curve f) B≤dist x B := by
    rintro _ (⟨t,ht,rfl⟩|hx)
    · exact radiusB t ht
    · exact (show dist _ B<η from fball).le.trans (boff hx)
  have move := TrimmedMotion.move_both_trimmed_ends_bounded A (K.curve s) B (K.curve f) Q qclosed hasQ basis
    (curve_distinct_short K as' (by linarith)) (curve_distinct_short K fb (by linarith)).symm radA radB clear
  have cp : Continuous (fun p : ℝ × ℝ => (K.curve p.1,K.curve p.2)) := (cf.comp continuous_fst).prodMk (cf.comp continuous_snd)
  have near : ∀ᶠ p : Space×Space in 𝓝 (A,B), dist p.1 A<η ∧ dist p.2 B<η :=
    (show ∀ᶠ z : Space×Space in 𝓝 (A,B), z.1∈ball A η from
      (continuous_fst.tendsto (A,B)).eventually (ball_mem_nhds A ep)).and
      (show ∀ᶠ z : Space×Space in 𝓝 (A,B), z.2∈ball B η from
        (continuous_snd.tendsto (A,B)).eventually (ball_mem_nhds B ep))
  filter_upwards [uniform,(cp.continuousAt (x:=(a,b))) (move.and near)] with p clipped result
  obtain ⟨moved,inA,inB⟩ := result
  intro simple'
  obtain ⟨_,_,_,_,clip⟩ := clipped
  obtain ⟨J,jfix,jimg,newChord⟩ := clip simple'
  obtain ⟨L,lbound,lfix,linear⟩ := moved
  have segment (X Y X' Y' : Space) (hh : ∀ t∈Icc (0:ℝ) 1,L (edge X Y t)=edge X' Y' t) :
      L '' (edge X Y '' Icc (0:ℝ) 1)=edge X' Y' '' Icc 0 1 := by
    rw [image_image]; exact Set.image_congr hh
  have reverse (X Y X' Y' : Space) (hh : ∀ t∈Icc (0:ℝ) 1,L (edge X Y t)=edge X' Y' t) :
      ∀ t∈Icc (0:ℝ) 1,L (edge Y X t)=edge Y' X' t := by
    intro t ht
    have h := hh (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    rwa [flip_edge Y X t,flip_edge Y' X' t] at h
  have lm : L '' core=core := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩; rwa [lfix _ (Or.inl hy)]
    · intro hx; exact ⟨x,hx,lfix _ (Or.inl hx)⟩
  have lifted : L '' trimmedLoop K a s f b=trimmedLoop K p.1 s f p.2 := by
    change L '' ((edge A (K.curve s) '' Icc 0 1 ∪ core ∪ edge (K.curve f) B '' Icc 0 1) ∪
      edge B A '' Icc 0 1)=_
    simp only [image_union,lm]
    rw [segment A (K.curve s) (K.curve p.1) (K.curve s) (fun t ht => (linear t ht).1),
      segment (K.curve f) B (K.curve f) (K.curve p.2) (reverse _ _ _ _ (fun t ht => (linear t ht).2.2)),
      segment B A (K.curve p.2) (K.curve p.1) (reverse _ _ _ _ (fun t ht => (linear t ht).2.1))]
    rfl
  have endpoints (U V : Space) (M : Space ≃ₜ Space)
      (h : ∀ k∈Icc (0:ℝ) 1,M (edge V U k)=edge V U k) : M U=U ∧ M V=V :=
    ⟨by simpa [edge] using! h 1 (right_mem_Icc.mpr zero_le_one),
     by simpa [edge] using! h 0 (left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨fixA,fixB⟩ := endpoints A B H₀ baseChord
  obtain ⟨fixC,fixD⟩ := endpoints _ _ J newChord
  refine ⟨(H₀.trans L).trans J.symm,?_,?_,?_,?_⟩
  · intro x
    let y := J.symm (L (H₀ x))
    have dy := trim_displacement J ep dis jfix inA inB fixC fixD y
    have eq : J y=L (H₀ x) := J.apply_symm_apply _
    rw [eq,dist_comm] at dy
    have dx := trim_displacement H₀ ep dis h₀ (mem_ball_self ep) (mem_ball_self ep) fixA fixB x
    have hη : η≤tol/8 := (min_le_right ..).trans (min_le_right ..)
    change dist y x<tol
    exact (dist_triangle y (L (H₀ x)) x).trans_lt (by
      have h := lbound (H₀ x)
      change dist _ _≤dist (K.curve p.1) A+dist (K.curve p.2) B at h
      change dist (K.curve p.1) A<η at inA
      change dist (K.curve p.2) B<η at inB
      linarith only [dy,h,dx,inA,inB,hη,tp,dist_triangle (L (H₀ x)) (H₀ x) x])
  · intro x hx
    change J.symm (L (H₀ x))=x
    rw [h₀ _ (outside hx),lfix _ (Or.inr hx)]
    exact J.symm_apply_eq.mpr (jfix _ (outside hx)).symm
  · change (fun x => J.symm (L (H₀ x))) '' _=_
    rw [←image_image (g:=J.symm) (f:=fun x => L (H₀ x)),←image_image (g:=L) (f:=H₀),baseimg,lifted,←jimg]
    rw [image_image]; simp

  · intro u hu
    have h := baseChord (1-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩
    have j := newChord (1-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩
    rw [flip_edge] at h j
    change J.symm (L (H₀ _))=_
    rw [h,(linear u hu).2.1]
    exact J.symm_apply_eq.mpr j.symm

theorem closed_arc_persistence_protecting_marks (K : AnalyticKnot) (np : ¬LiesInPlane K) {a b : ℝ}
    (ab : a<b) (span : b<a+1) (simple : simpleClosure K a b) {T : Set Space}
    (closedT : IsClosed T) (apart : Disjoint (edge (K.curve a) (K.curve b) '' Icc 0 1) T) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), simpleClosure K p.1 p.2 →
      ∃ H : Space ≃ₜ Space, (∀ x∈T,H x=x) ∧ H '' closedArc K a b=closedArc K p.1 p.2 ∧
        ∀ u ∈ Icc (0:ℝ) 1, H (edge (K.curve a) (K.curve b) u)=edge (K.curve p.1) (K.curve p.2) u := by
  filter_upwards [closed_arc_persistence_with_tolerance K np zero_lt_one ab span simple closedT apart]
    with p moved
  intro sc
  obtain ⟨J,_,fix,im,marks⟩ := moved sc
  exact ⟨J,fix,im,marks⟩

theorem closed_arc_relative_persistence_marked (K : AnalyticKnot) (np : ¬LiesInPlane K) {a b : ℝ}
    (ab : a<b) (span : b<a+1) (simple : simpleClosure K a b) {T : Set Space}
    (closedT : IsClosed T) (apart : Disjoint (closedArc K a b) T) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), simpleClosure K p.1 p.2 →
      ∃ H : Space ≃ₜ Space, (∀ x∈T,H x=x) ∧ H '' closedArc K a b=closedArc K p.1 p.2 ∧
        ∀ u ∈ Icc (0:ℝ) 1, H (edge (K.curve a) (K.curve b) u)=edge (K.curve p.1) (K.curve p.2) u := by
  apply closed_arc_persistence_protecting_marks K np ab span simple closedT
  exact apart.mono_left (fun _ ⟨u,hu,eq⟩ => Or.inr ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,
    (flip_edge _ _ _).trans eq⟩)

theorem closed_arc_relative_persistence (K : AnalyticKnot) (np : ¬LiesInPlane K) {a b : ℝ}
    (ab : a<b) (span : b<a+1) (simple : simpleClosure K a b) {T : Set Space}
    (closedT : IsClosed T) (apart : Disjoint (closedArc K a b) T) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), simpleClosure K p.1 p.2 →
      ∃ H : Space ≃ₜ Space, (∀ x∈T,H x=x) ∧ H '' closedArc K a b=closedArc K p.1 p.2 := by
  filter_upwards [closed_arc_relative_persistence_marked K np ab span simple closedT apart] with p near
  intro sc
  obtain ⟨H,fixed,im,_⟩ := near sc
  exact ⟨H,fixed,im⟩

theorem nearby_simple_pairs_nonsplit {K : AnalyticKnot} (np : ¬LiesInPlane K)
    {a l r b : ℝ} (quad : NonsplitQuad K a l r b) :
    ∀ᶠ p : Marks in 𝓝 ((a,l),(r,b)), simpleClosure K p.1.1 p.1.2 →
      simpleClosure K p.2.1 p.2.2 →
      ¬SphereSeparated (closedArc K p.1.1 p.1.2) (closedArc K p.2.1 p.2.2) := by
  obtain ⟨al,lr,rb,short,_,_,s₁,s₂,apart,ns⟩ := quad
  obtain ⟨U,V,ou,ov,intoU,intoV,uv⟩ := normal_separation
    (compact_closed_arc K a l).isClosed (compact_closed_arc K r b).isClosed apart
  have first := closed_arc_relative_persistence K np al (by linarith) s₁ ou.isClosed_compl
    (Set.disjoint_left.mpr (fun _ hx hn => hn (intoU hx)))
  have second := closed_arc_relative_persistence K np rb (by linarith) s₂ ov.isClosed_compl
    (Set.disjoint_left.mpr (fun _ hx hn => hn (intoV hx)))
  filter_upwards [(continuous_fst.continuousAt (x:=((a,l),(r,b)))) first,
    (continuous_snd.continuousAt (x:=((a,l),(r,b)))) second] with p left right
  intro ls rs sep
  obtain ⟨H,hU,hfirst⟩ := left ls
  obtain ⟨G,gV,gsecond⟩ := right rs
  obtain ⟨D,rad,rp,d₁,d₂⟩ := sep
  apply ns
  refine ⟨(H.trans G).trans D,rad,rp,?_,?_⟩
  · intro x hx
    have inside : H x∈U := by
      by_contra out
      have undo : H x=x := H.injective (hU _ out)
      exact out (undo.symm ▸ intoU hx)
    change D (G (H x))∈_
    rw [gV _ (Set.disjoint_left.mp uv inside)]
    exact d₁ (hfirst ▸ mem_image_of_mem _ hx)
  · intro x hx
    change D (G (H x))∈_
    rw [hU _ (Set.disjoint_left.mp uv.symm (intoV hx))]
    exact d₂ (gsecond ▸ mem_image_of_mem _ hx)

theorem nearby_good_hits_are_nonsplit {K : AnalyticKnot} (np : ¬LiesInPlane K)
    {a l r b : ℝ} (quad : NonsplitQuad K a l r b) :
    ∀ᶠ p : Marks in 𝓝 ((a,l),(r,b)), ∀ G : GoodCut K,
      G.normal (K.curve p.1.1)=G.level → G.normal (K.curve p.1.2)=G.level →
      G.normal (K.curve p.2.1)=G.level → G.normal (K.curve p.2.2)=G.level →
      NonsplitQuad K p.1.1 p.1.2 p.2.1 p.2.2 := by
  have q := nonsplitQuad_of_nearby_good_hits quad
  have ns := nearby_simple_pairs_nonsplit np quad
  obtain ⟨al,lr,rb,short,_⟩ := quad
  let o := ((a,l),(r,b))
  have c₁ : ∀ᶠ p : Marks in 𝓝 o, p.1.1<p.1.2 := (isOpen_lt continuous_fst.fst continuous_fst.snd).mem_nhds al
  have c₂ : ∀ᶠ p : Marks in 𝓝 o, p.2.1<p.2.2 := (isOpen_lt continuous_snd.fst continuous_snd.snd).mem_nhds rb
  have s₁ : ∀ᶠ p : Marks in 𝓝 o, p.1.2<p.1.1+1 :=
    (isOpen_lt continuous_fst.snd (continuous_fst.fst.add continuous_const)).mem_nhds (show l<a+1 by linarith)
  have s₂ : ∀ᶠ p : Marks in 𝓝 o, p.2.2<p.2.1+1 :=
    (isOpen_lt continuous_snd.snd (continuous_snd.fst.add continuous_const)).mem_nhds (show b<r+1 by linarith)
  filter_upwards [q,ns,c₁,c₂,s₁,s₂] with p q ns c₁ c₂ s₁ s₂
  intro G ha hl hr hb
  exact q G ha hl hr hb (ns (simple_of_good_hits G c₁ s₁ ha hl) (simple_of_good_hits G c₂ s₂ hr hb))

end
end Trefoil.OneHole.Extraction

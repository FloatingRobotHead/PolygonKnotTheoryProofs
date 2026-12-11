import TrexagonCompat
import Trefoil.BufferedEndpointTrims
import LoopPersistence

namespace Trefoil.OneHole.Extraction
open Set Filter Metric EndpointBall
open scoped Topology
open private trim_displacement flip_edge from LoopPersistence
noncomputable section

theorem closure_motion_with_buffer (K : AnalyticKnot) (np : ¬LiesInPlane K)
    {a b tol : ℝ} (tp : 0<tol) (ab : a<b) (span : b<a+1)
    {V T : Set Space} (ov : IsOpen V)
    (interior : Disjoint (edge (K.curve b) (K.curve a) '' Ioo 0 1) ((K.curve '' Icc a b) \ V))
    (closedT : IsClosed T) (hasT : T.Nonempty)
    (apart : Disjoint (edge (K.curve a) (K.curve b) '' Icc 0 1) T) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), simpleClosure K p.1 p.2 →
      ∃ H : Space ≃ₜ Space, (∀ x, dist (H x) x<tol) ∧ (∀ x∈T,H x=x) ∧
        MapsTo H (closedArc K a b) (closedArc K p.1 p.2 ∪ cthickening tol V) := by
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
  obtain ⟨s,f,as',sf,fb,basis,sball,fball,uniform⟩ := two_end_trim_at_base_or_simple K np ab span ep dis
  have orig := uniform.self_of_nhds
  obtain ⟨_,_,radiusA,radiusB,trim⟩ := orig
  obtain ⟨H₀,h₀,baseimg,baseChord⟩ := trim (Or.inl rfl)
  let core := K.curve '' Icc s f
  let Q := (core \ V) ∪ T
  have qclosed : IsClosed Q := ((isCompact_Icc.image cf).isClosed.inter ov.isClosed_compl).union closedT
  have hasQ : Q.Nonempty := hasT.mono subset_union_right
  have clear : Disjoint (edge A B '' Icc 0 1) Q := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ (⟨⟨t,ht,eq⟩,outsideV⟩|inT)
    · have h₁ := as'.trans_le ht.1
      have h₂ := ht.2.trans_lt fb
      rcases hu.1.eq_or_lt with z|lo
      · exact curve_distinct_short K h₁ (h₂.trans span) (by simpa [←z,edge,A] using! eq)
      rcases hu.2.eq_or_lt with z|hi
      · exact (curve_distinct_short K h₂ (by linarith)).symm (by simpa [z,edge,B] using! eq)
      apply Set.disjoint_left.mp interior _ ⟨mem_image_of_mem K.curve (show t∈Icc a b from ⟨h₁.le,h₂.le⟩),eq ▸ outsideV⟩
      exact ⟨1-u,⟨by linarith,by linarith⟩,(flip_edge A B u).trans eq.symm⟩
    · exact Set.disjoint_left.mp apart ⟨u,hu,rfl⟩ inT
  have radA : ∀ x∈Q, dist (K.curve s) A≤dist x A := by
    rintro _ (⟨⟨t,ht,rfl⟩,_⟩|hx)
    · exact radiusA t ht
    · exact (show dist _ A<η from sball).le.trans (aoff hx)
  have radB : ∀ x∈Q, dist (K.curve f) B≤dist x B := by
    rintro _ (⟨⟨t,ht,rfl⟩,_⟩|hx)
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
  obtain ⟨J,jfix,jimg,newChord⟩ := clip (Or.inr simple')
  obtain ⟨L,lbound,lfix,linear⟩ := moved
  have segment (X Y X' Y' : Space) (hh : ∀ t∈Icc (0:ℝ) 1,L (edge X Y t)=edge X' Y' t) :
      L '' (edge X Y '' Icc (0:ℝ) 1)=edge X' Y' '' Icc 0 1 := by
    rw [image_image]; exact Set.image_congr hh
  have reverse (X Y X' Y' : Space) (hh : ∀ t∈Icc (0:ℝ) 1,L (edge X Y t)=edge X' Y' t) :
      ∀ t∈Icc (0:ℝ) 1,L (edge Y X t)=edge Y' X' t := by
    intro t ht
    have h := hh (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    rwa [flip_edge Y X t,flip_edge Y' X' t] at h
  have maskedCore : L '' core ⊆ core ∪ L '' V := by
    rintro _ ⟨y,hy,rfl⟩
    by_cases inside : y∈V
    · exact Or.inr (mem_image_of_mem L inside)
    · exact Or.inl ((lfix y (Or.inl ⟨hy,inside⟩)).symm ▸ hy)
  have lifted : L '' trimmedLoop K a s f b ⊆ trimmedLoop K p.1 s f p.2 ∪ L '' V := by
    unfold trimmedLoop
    simp only [image_union]
    rw [segment A (K.curve s) (K.curve p.1) (K.curve s) (fun t ht => (linear t ht).1),
      segment (K.curve f) B (K.curve f) (K.curve p.2) (reverse _ _ _ _ (fun t ht => (linear t ht).2.2)),
      segment B A (K.curve p.2) (K.curve p.1) (reverse _ _ _ _ (fun t ht => (linear t ht).2.1))]
    intro x hx
    rcases hx with (((h|h)|h)|h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact (maskedCore h).imp_left (fun h => Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
  have endpoints (U V : Space) (M : Space ≃ₜ Space)
      (h : ∀ k∈Icc (0:ℝ) 1,M (edge V U k)=edge V U k) : M U=U ∧ M V=V :=
    ⟨by simpa [edge] using! h 1 (right_mem_Icc.mpr zero_le_one),
     by simpa [edge] using! h 0 (left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨fixA,fixB⟩ := endpoints A B H₀ baseChord
  obtain ⟨fixC,fixD⟩ := endpoints _ _ J newChord
  have afterMove (y : Space) : dist (J.symm (L y)) y<tol := by
    have dy := trim_displacement J ep dis jfix inA inB fixC fixD (J.symm (L y))
    rw [J.apply_symm_apply,dist_comm] at dy
    have h := lbound y
    change dist _ _≤dist (K.curve p.1) A+dist (K.curve p.2) B at h
    have hη : η≤tol/8 := (min_le_right ..).trans (min_le_right ..)
    change dist (K.curve p.1) A<η at inA
    change dist (K.curve p.2) B<η at inB
    linarith only [dist_triangle (J.symm (L y)) (L y) y,dy,h,hη,inA,inB,tp]
  refine ⟨(H₀.trans L).trans J.symm,?_,?_,?_⟩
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
  · intro x hx
    have h := lifted (mem_image_of_mem L (baseimg ▸ mem_image_of_mem H₀ hx))
    change J.symm (L (H₀ x))∈_
    rcases h with inLoop | ⟨y,hy,eq⟩
    · obtain ⟨z,hz,atZ⟩ := jimg.symm ▸ inLoop
      exact Or.inl (by simpa [←atZ] using! hz)
    · rw [←eq]
      exact Or.inr (mem_cthickening_of_dist_le _ y tol V hy (afterMove y).le)

end
end Trefoil.OneHole.Extraction

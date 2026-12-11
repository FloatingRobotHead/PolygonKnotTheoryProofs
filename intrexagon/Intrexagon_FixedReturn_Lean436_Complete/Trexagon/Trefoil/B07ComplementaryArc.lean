import TrexagonCompat
import Trefoil.Statement
import Mathlib.Topology.Instances.AddCircle.Real

namespace TrexagonTransfer
open Set Topology Trefoil
noncomputable section
local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩
private abbrev Circle := AddCircle (3:ℝ)

private theorem punctured_circle_connected (v : Circle) : IsPreconnected ({v}ᶜ : Set Circle) := by
  obtain ⟨a,_,rfl⟩ := AddCircle.eq_coe_Ico v
  let P := AddCircle.openPartialHomeomorphCoe (3:ℝ) a
  have im : P '' P.source=P.target := P.image_source_eq_target
  rw [show ({(a:Circle)}ᶜ : Set Circle)=P '' P.source from im.symm]
  exact isPreconnected_Ioo.image P P.continuousOn

private theorem missed_angle (h : Time → Circle) (emb : IsEmbedding h) : ∃ v, v∉range h := by
  classical
  by_contra! onto
  let H : Time ≃ₜ Circle := (Equiv.ofBijective h ⟨emb.injective,onto⟩).toHomeomorphOfIsInducing emb.isInducing
  let t : Time := ⟨1/2,by norm_num⟩
  let U : Set Circle := {H t}ᶜ
  have first : H 0∈U := fun eq => (show (0:Time)≠t by intro z; have := congrArg Subtype.val z; norm_num [t] at this) (H.injective eq)
  have last : H 1∈U := fun eq => (show (1:Time)≠t by intro z; have := congrArg Subtype.val z; norm_num [t] at this) (H.injective eq)
  have across := (punctured_circle_connected (H t)).intermediate_value first last H.symm.continuous.continuousOn
  obtain ⟨p,off,pt⟩ := across (show t∈Icc (H.symm (H 0)) (H.symm (H 1)) by
    simp only [Homeomorph.symm_apply_apply]; exact ⟨t.property.1,t.property.2⟩)
  exact off ((H.apply_symm_apply p).symm.trans (congrArg H pt))

private theorem same_angle {a x y : ℝ} (hx : x∈Icc a (a+3)) (hy : y∈Icc a (a+3))
    (eq : (x:Circle)=y) : x=y ∨ (x=a ∧ y=a+3) ∨ (x=a+3 ∧ y=a) := by
  have wrap := AddCircle.coe_add_period (3:ℝ) a
  have base : a∈Ico a (a+3) := ⟨le_rfl,by linarith⟩
  rcases hx.2.lt_or_eq with lx|rx <;> rcases hy.2.lt_or_eq with ly|ry
  · exact .inl ((AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨hx.1,lx⟩ ⟨hy.1,ly⟩).mp eq)
  · subst y
    exact .inr (.inl ⟨(AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨hx.1,lx⟩ base).mp (eq.trans wrap),rfl⟩)
  · subst x
    exact .inr (.inr ⟨rfl,(AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨hy.1,ly⟩ base).mp (eq.symm.trans wrap)⟩)
  · exact .inl (rx.trans ry.symm)

private theorem increasing_complement (h : Time → Circle) (x : Time → ℝ) (cx : Continuous x)
    (mono : StrictMono x) (lifts : ∀ t, (x t : Circle)=h t) (width : x 1<x 0+3) :
    ∃ g : Time → Circle, IsEmbedding g ∧ g 0=h 1 ∧ g 1=h 0 ∧
      range g ∪ range h=univ ∧ ∀ s t, g s=h t → (s=0 ∧ t=1) ∨ (s=1 ∧ t=0) := by
  let a := x 0
  let b := x 1
  have ab : a<b := mono (show (0:Time)<1 by change (0:ℝ)<1; norm_num)
  let y (s : Time) := b+(a+3-b)*s.val
  have cy : Continuous y := by fun_prop
  have inc : StrictMono y := by
    intro s t lt
    dsimp [y]
    nlinarith [mul_lt_mul_of_pos_left (show s.val<t.val from lt) (sub_pos.mpr width)]
  have y0 : y 0=b := by simp [y]
  have y1 : y 1=a+3 := by simp [y]
  have xb (t : Time) : x t∈Icc a b := ⟨mono.monotone t.property.1,mono.monotone t.property.2⟩
  have yb (t : Time) : y t∈Icc b (a+3) := ⟨y0 ▸ inc.monotone t.property.1,y1 ▸ inc.monotone t.property.2⟩
  let g (s : Time) : Circle := y s
  have cg : Continuous g := (AddCircle.continuous_mk' (3:ℝ)).comp cy
  have eg : IsEmbedding g := (cg.isClosedEmbedding (by
    intro s t eq
    apply inc.injective
    rcases same_angle (Icc_subset_Icc ab.le le_rfl (yb s)) (Icc_subset_Icc ab.le le_rfl (yb t)) eq with hit|hit|hit
    · exact hit
    · linarith [(yb s).1,hit.1]
    · linarith [(yb t).1,hit.2])).isEmbedding
  refine ⟨g,eg,?_,?_,?_,?_⟩
  · exact (congrArg (fun q : ℝ => (q:Circle)) y0).trans (lifts 1)
  · exact (congrArg (fun q : ℝ => (q:Circle)) y1).trans ((AddCircle.coe_add_period (3:ℝ) a).trans (lifts 0))
  · apply eq_univ_of_forall
    intro q
    let z := AddCircle.equivIco (3:ℝ) a q
    have rep : (z.val:Circle)=q := (AddCircle.equivIco (3:ℝ) a).symm_apply_apply q
    rcases le_total b z.val with hz|hz
    · obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (0:Time)) (mem_univ (1:Time)) cy.continuousOn
        (show z.val∈Icc (y 0) (y 1) by rw [y0,y1]; exact ⟨hz,z.property.2.le⟩)
      exact .inl ⟨t,(congrArg (fun v : ℝ => (v:Circle)) ht).trans rep⟩
    · obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (0:Time)) (mem_univ (1:Time)) cx.continuousOn ⟨z.property.1,hz⟩
      exact .inr ⟨t,(lifts _).symm.trans ((congrArg (fun v : ℝ => (v:Circle)) ht).trans rep)⟩
  · intro s t eq
    rcases same_angle (Icc_subset_Icc ab.le le_rfl (yb s)) (Icc_subset_Icc le_rfl width.le (xb t)) (eq.trans (lifts t).symm) with hit|hit|hit
    · have ymid : y s=b := le_antisymm (hit ▸ (xb t).2) (yb s).1
      exact .inl ⟨inc.injective (ymid.trans y0.symm),mono.injective (hit.symm.trans ymid)⟩
    · linarith [(yb s).1,hit.1]
    · exact .inr ⟨inc.injective (hit.1.trans y1.symm),mono.injective hit.2⟩

theorem complementary_circle_arc (h : Time → AddCircle (3:ℝ)) (emb : IsEmbedding h) :
    ∃ g : Time → AddCircle (3:ℝ), IsEmbedding g ∧ g 0=h 1 ∧ g 1=h 0 ∧
      range g ∪ range h=univ ∧ ∀ s t, g s=h t → (s=0 ∧ t=1) ∨ (s=1 ∧ t=0) := by
  obtain ⟨v,miss⟩ := missed_angle h emb
  obtain ⟨a,_,rfl⟩ := AddCircle.eq_coe_Ico v
  let x (t : Time) := (AddCircle.equivIco (3:ℝ) a (h t)).val
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => continuousAt_subtype_val.comp
    ((AddCircle.continuousAt_equivIco (3:ℝ) a (fun eq => miss ⟨t,eq⟩)).comp emb.continuous.continuousAt)
  have lifts (t) : (x t:Circle)=h t := (AddCircle.equivIco (3:ℝ) a).symm_apply_apply _
  have inject : Function.Injective x := fun s t eq => emb.injective ((lifts s).symm.trans ((congrArg (fun q : ℝ => (q:Circle)) eq).trans (lifts t)))
  have width (s t : Time) : x s<x t+3 := by
    have hs := (AddCircle.equivIco (3:ℝ) a (h s)).property.2
    have ht := (AddCircle.equivIco (3:ℝ) a (h t)).property.1
    dsimp only [x]; linarith
  let f (r : ℝ) := x (projIcc 0 1 zero_le_one r)
  have val (t : Time) : f t.val=x t := by simp [f,projIcc_of_mem]
  have injOn : InjOn f (Icc (0:ℝ) 1) := by
    intro r hr s hs eq
    exact congrArg Subtype.val (inject ((val ⟨r,hr⟩).symm.trans (eq.trans (val ⟨s,hs⟩))))
  have linear := ((cx.comp continuous_projIcc).continuousOn).strictMonoOn_of_injOn_Icc' zero_le_one injOn
  have choice : StrictMono x ∨ StrictAnti x := linear.imp
    (fun h s t lt => (val s) ▸ (val t) ▸ h s.property t.property lt)
    (fun h s t lt => (val s) ▸ (val t) ▸ h s.property t.property lt)
  rcases choice with inc|dec
  · exact increasing_complement h x cx inc lifts (width 1 0)
  · let rev := unitInterval.symmHomeomorph
    have anti : StrictAnti rev := fun s t ht => by change 1-t.val<1-s.val; linarith [show s.val<t.val from ht]
    obtain ⟨g,eg,first,last,cover,apart⟩ := increasing_complement (h ∘ rev) (x ∘ rev)
      (cx.comp rev.continuous) (dec.comp anti) (fun t => lifts (rev t)) (width _ _)
    refine ⟨g ∘ rev,eg.comp rev.isEmbedding,?_,?_,?_,?_⟩
    · simpa [Function.comp_def,rev] using! last
    · simpa [Function.comp_def,rev] using! first
    · simpa only [range_comp,rev.surjective.range_eq,image_univ] using! cover
    · intro s t eq
      have hit : g (rev s)=(h ∘ rev) (rev t) := by simpa [Function.comp_def,rev] using! eq
      rcases apart _ _ hit with ⟨hs,ht⟩|⟨hs,ht⟩
      · exact .inr ⟨rev.injective (hs.trans (show (0:Time)=rev 1 by simp [rev])),rev.injective (ht.trans (show (1:Time)=rev 0 by simp [rev]))⟩
      · exact .inl ⟨rev.injective (hs.trans (show (1:Time)=rev 0 by simp [rev])),rev.injective (ht.trans (show (0:Time)=rev 1 by simp [rev]))⟩

end
end TrexagonTransfer

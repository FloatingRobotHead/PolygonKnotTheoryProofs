import TrexagonCompat
import Trefoil.TerminalCornerMotion
import Mathlib.LinearAlgebra.Dimension.RankNullity

namespace Trefoil.Tangle
open Set

noncomputable def triangleTrack (X A B : Space) :=
  (fun q : ℝ × ℝ => cornerArc X A B q.1 q.2) '' {q | |q.2|<1 ∧ |q.2|≤q.1 ∧ q.1≤1}

noncomputable def threeEdges (A U V B : Space) :=
  (edge A U '' Icc 0 1 ∪ edge V U '' Icc 0 1) ∪ edge V B '' Icc 0 1

private theorem bend_side {X A B : Space} (ind : LinearIndependent ℝ ![A-X,B-X])
    {R : Set Space} (closed : IsClosed R) (clear : Disjoint (triangleTrack X A B) R) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t x, x∈R → H t x=x) ∧ ∀ u ∈ Icc (0:ℝ) 1,
        H 1 (edge A B (u/2))=edge A X u ∧ H 1 (edge A B ((1+u)/2))=edge X B u := by
  obtain ⟨v,basis⟩ := exists_linearIndependent_cons_of_lt_finrank ind
    (by simp [finrank_euclideanSpace_fin] : 2 < Module.finrank ℝ Space)
  obtain ⟨H,cf,ci,z,fix,action⟩ := terminal_corner_motion X A B v basis (fun _ => 0) continuous_const
    (fun _ => zero_le_one) closed (fun x hx k hk => Set.disjoint_left.mp clear
      ⟨(k,x),⟨hx,(le_max_left ..).trans hk.1,hk.2⟩,rfl⟩)
  refine ⟨H,cf,ci,z,fix,?_⟩
  intro u hu
  have left := action (u-1)
  have right := action u
  rw [corner_straight X A B ⟨by linarith [hu.1],by linarith [hu.2]⟩,show 1+(u-1)=u by ring] at left
  rw [corner_straight X A B ⟨by linarith [hu.1],hu.2⟩] at right
  constructor
  · apply left.trans
    simp only [cornerArc,max_eq_left (abs_nonneg (u-1)),abs_of_nonpos (sub_nonpos.mpr hu.2),max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr hu.2)),edge]; module
  · apply right.trans
    simp only [cornerArc,max_eq_left (abs_nonneg u),abs_of_nonneg hu.1,max_eq_left hu.1,edge]; module

theorem three_edge_marked_motion {A U V B : Space} {R : Set Space} (closed : IsClosed R)
    (first : LinearIndependent ℝ ![A-V,B-V]) (second : LinearIndependent ℝ ![A-U,V-U])
    (clear₁ : Disjoint (triangleTrack V A B) R)
    (clear₂ : Disjoint (triangleTrack U A V) (R ∪ edge V B '' Icc 0 1)) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t x, x∈R → H t x=x) ∧
      H 1 '' (edge A B '' Icc (0:ℝ) 1)=threeEdges A U V B ∧
      ∀ u : Time, H 1 (edge A B (u.val/4))=edge A U u.val ∧
        H 1 (edge A B ((2-u.val)/4))=edge V U u.val ∧ H 1 (edge A B ((1+u.val)/2))=edge V B u.val := by
  have closedVB : IsClosed (edge V B '' Icc (0:ℝ) 1) := (isCompact_Icc.image (by unfold edge; fun_prop)).isClosed
  obtain ⟨F,cf,fi,fz,fixF,f⟩ := bend_side first closed clear₁
  obtain ⟨G,cg,gi,gz,fixG,g⟩ := bend_side second (closed.union closedVB) clear₂
  let H (t : Time) := (F t).trans (G t)
  have limbs (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      H 1 (edge A B (u/4))=edge A U u ∧ H 1 (edge A B ((2-u)/4))=edge V U u ∧
      H 1 (edge A B ((1+u)/2))=edge V B u := by
    have half : u/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have rev : 1-u ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu.2],by linarith [hu.1]⟩
    have q : (1+(1-u))/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu.2],by linarith [hu.1]⟩
    refine ⟨?_,?_,?_⟩
    · change G 1 (F 1 _) = _
      rw [show u/4=u/2/2 by ring,(f _ half).1,(g u hu).1]
    · change G 1 (F 1 _) = _
      rw [show (2-u)/4=(1+(1-u))/2/2 by ring,(f _ q).1,(g _ rev).2]
      unfold edge; module
    · change G 1 (F 1 _)=_
      rw [(f u hu).2,fixG _ _ (Or.inr ⟨u,hu,rfl⟩)]
  refine ⟨H,cg.comp (continuous_fst.prodMk cf),fi.comp (continuous_fst.prodMk gi),
    fun x => (congrArg (G 0) (fz x)).trans (gz x),
    fun t x hx => (congrArg (G t) (fixF t x hx)).trans (fixG t x (Or.inl hx)),?_,
    fun u => limbs _ u.property⟩
  ext x; constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    rcases le_or_gt v (1/4) with h|h
    · have r := (limbs (4*v) ⟨by linarith [hv.1],by linarith⟩).1
      rw [show 4*v/4=v by ring] at r
      exact Or.inl (Or.inl ⟨_,⟨by linarith [hv.1],by linarith⟩,r.symm⟩)
    rcases le_or_gt v (1/2) with h'|h'
    · have r := (limbs (2-4*v) ⟨by linarith,by linarith⟩).2.1
      rw [show (2-(2-4*v))/4=v by ring] at r
      exact Or.inl (Or.inr ⟨_,⟨by linarith,by linarith⟩,r.symm⟩)
    · have r := (limbs (2*v-1) ⟨by linarith,by linarith [hv.2]⟩).2.2
      rw [show (1+(2*v-1))/2=v by ring] at r
      exact Or.inr ⟨_,⟨by linarith,by linarith [hv.2]⟩,r.symm⟩
  · rintro ((⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)|⟨u,hu,rfl⟩)
    · exact ⟨_,⟨u/4,⟨by linarith [hu.1],by linarith [hu.2]⟩,rfl⟩,(limbs u hu).1⟩
    · exact ⟨_,⟨(2-u)/4,⟨by linarith [hu.2],by linarith [hu.1]⟩,rfl⟩,(limbs u hu).2.1⟩
    · exact ⟨_,⟨(1+u)/2,⟨by linarith [hu.1],by linarith [hu.2]⟩,rfl⟩,(limbs u hu).2.2⟩

structure ConnectorPath where
  endPoint : Space
  returnFoot : Space
  cutFoot : Space
  cutPoint : Space

namespace ConnectorPath

noncomputable def straight (P : ConnectorPath) := edge P.endPoint P.cutPoint '' Icc (0:ℝ) 1

noncomputable def trace (P : ConnectorPath) := threeEdges P.endPoint P.returnFoot P.cutFoot P.cutPoint

private theorem segment_closed (A B : Space) : IsClosed (edge A B '' Icc (0:ℝ) 1) :=
  (isCompact_Icc.image (by unfold edge; fun_prop)).isClosed

theorem trace_closed (P : ConnectorPath) : IsClosed P.trace :=
  ((segment_closed ..).union (segment_closed ..)).union (segment_closed ..)

structure Clear (P : ConnectorPath) (R : Set Space) : Prop where
  first : LinearIndependent ℝ ![P.endPoint-P.cutFoot,P.cutPoint-P.cutFoot]
  second : LinearIndependent ℝ ![P.endPoint-P.returnFoot,P.cutFoot-P.returnFoot]
  strip₁ : Disjoint (triangleTrack P.cutFoot P.endPoint P.cutPoint) R
  strip₂ : Disjoint (triangleTrack P.returnFoot P.endPoint P.cutFoot)
    (R ∪ edge P.cutFoot P.cutPoint '' Icc 0 1)

noncomputable def Marks (P : ConnectorPath) (F : Space → Space) : Prop :=
  ∀ u : Time, F (edge P.endPoint P.cutPoint (u.val/4))=edge P.endPoint P.returnFoot u.val ∧
    F (edge P.endPoint P.cutPoint ((2-u.val)/4))=edge P.cutFoot P.returnFoot u.val ∧
    F (edge P.endPoint P.cutPoint ((1+u.val)/2))=edge P.cutFoot P.cutPoint u.val

theorem pair_motion (P : Bool → ConnectorPath) {R : Set Space} (closed : IsClosed R)
    (early : (P false).Clear (R ∪ (P true).straight)) (late : (P true).Clear (R ∪ (P false).trace)) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t x, x∈R → H t x=x) ∧
      ∀ e, H 1 '' (P e).straight=(P e).trace ∧ (P e).Marks (H 1) := by
  obtain ⟨F,cf,fi,fz,ff,imf,mf⟩ := three_edge_marked_motion (closed.union (segment_closed ..))
    early.first early.second early.strip₁ early.strip₂
  obtain ⟨G,cg,gi,gz,gf,img,mg⟩ := three_edge_marked_motion (closed.union (P false).trace_closed)
    late.first late.second late.strip₁ late.strip₂
  let H (t : Time) := (F t).trans (G t)
  have first (x) (hx : x ∈ (P false).straight) : H 1 x=F 1 x :=
    gf 1 _ (.inr (imf.subset (mem_image_of_mem (F 1) hx)))
  have second (x) (hx : x ∈ (P true).straight) : H 1 x=G 1 x := congrArg (G 1) (ff 1 _ (.inr hx))
  have marks (p : ConnectorPath) (A : Space → Space) (M : p.Marks A)
      (eq : ∀ x ∈ p.straight, H 1 x=A x) : p.Marks (H 1) := by
    intro u
    have h (t : ℝ) (ht : t∈Icc (0:ℝ) 1) := eq _ (mem_image_of_mem (edge p.endPoint p.cutPoint) ht)
    exact ⟨(h _ ⟨by linarith [u.property.1],by linarith [u.property.2]⟩).trans (M u).1,
      (h _ ⟨by linarith [u.property.2],by linarith [u.property.1]⟩).trans (M u).2.1,
      (h _ ⟨by linarith [u.property.1],by linarith [u.property.2]⟩).trans (M u).2.2⟩
  refine ⟨H,cg.comp (continuous_fst.prodMk cf),fi.comp (continuous_fst.prodMk gi),
    fun x => (congrArg (G 0) (fz x)).trans (gz x),
    fun t x hx => (congrArg (G t) (ff t x (.inl hx))).trans (gf t x (.inl hx)),?_⟩
  intro e
  cases e
  · exact ⟨(image_congr first).trans imf,marks _ _ mf first⟩
  · exact ⟨(image_congr second).trans img,marks _ _ mg second⟩

end ConnectorPath

end Trefoil.Tangle

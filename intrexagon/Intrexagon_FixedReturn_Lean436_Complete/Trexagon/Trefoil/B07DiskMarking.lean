import TrexagonCompat
import Trefoil.B07DiskCoordinates

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section

noncomputable def End (u : Time) : Prop := u=0 ∨ u=1

theorem face_end (e : Bool) : End (face e) := by cases e <;> simp [End,face]

theorem end_face {u : Time} (h : End u) : ∃ e, face e=u := by
  rcases h with rfl|rfl
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

theorem scalar_end (u : Time) : |coordScalar u|=1 ↔ End u := by
  constructor
  · intro h
    rcases le_total 0 (coordScalar u) with pos|neg
    · rw [abs_of_nonneg pos] at h; exact .inr (Subtype.ext (by unfold coordScalar at h; change u.val=1; linarith))
    · rw [abs_of_nonpos neg] at h; exact .inl (Subtype.ext (by unfold coordScalar at h; change u.val=0; linarith))
  · rintro (rfl|rfl) <;> norm_num [coordScalar]

private theorem rim_iff (p : Square) : ‖(squarePoint p).val‖=1 ↔ End p.1 ∨ End p.2 := by
  change max |coordScalar p.1| |coordScalar p.2|=1 ↔ _
  rw [←scalar_end,←scalar_end]
  constructor
  · intro h; rcases max_cases |coordScalar p.1| |coordScalar p.2| with a|a
    · exact .inl (a.1.symm.trans h)
    · exact .inr (a.1.symm.trans h)
  · rintro (h|h)
    · rw [max_eq_left ((scalar_bound _).trans_eq h.symm),h]
    · rw [max_eq_right ((scalar_bound _).trans_eq h.symm),h]

abbrev Edges := (Bool × Bool) × Time

noncomputable def edgePoint (p : Edges) : Square :=
  if p.1.1 then (face p.1.2,p.2) else (p.2,face p.1.2)

private theorem edgePoint_cont : Continuous edgePoint := by
  apply continuous_prod_of_discrete_left.mpr
  rintro ⟨k,e⟩
  cases k <;> simp only [edgePoint,Bool.false_eq_true,if_false,if_true] <;> fun_prop

noncomputable def edgeRim (p : Edges) : Rim :=
  ⟨(squarePoint (edgePoint p)).val,mem_sphere_zero_iff_norm.mpr ((rim_iff _).mpr (by
    rcases p with ⟨⟨k,e⟩,t⟩
    cases k
    · exact .inr (face_end e)
    · exact .inl (face_end e)))⟩

theorem edgeRim_cont : Continuous edgeRim := (continuous_subtype_val.comp (squarePoint_cont.comp edgePoint_cont)).subtype_mk _

theorem edgeRim_onto : Function.Surjective edgeRim := by
  intro y
  obtain ⟨p,eq⟩ := squarePoint_surj (rimIn y)
  have on := (rim_iff p).mp (show ‖(squarePoint p).val‖=1 from eq ▸ mem_sphere_zero_iff_norm.mp y.property)
  rcases on with h|h
  · obtain ⟨e,he⟩ := end_face h
    refine ⟨((true,e),p.2),Subtype.ext ?_⟩
    exact congrArg (fun d : Disk => d.val) ((congrArg squarePoint (show (face e,p.2)=p from Prod.ext he rfl)).trans eq)
  · obtain ⟨e,he⟩ := end_face h
    refine ⟨((false,e),p.1),Subtype.ext ?_⟩
    exact congrArg (fun d : Disk => d.val) ((congrArg squarePoint (show (p.1,face e)=p from Prod.ext rfl he)).trans eq)

theorem edgeRim_eq (a b : Edges) : edgeRim a=edgeRim b ↔ edgePoint a=edgePoint b :=
  ⟨fun h => squarePoint_inj (Subtype.ext (congrArg (fun z : Rim => z.val) h)),fun h => Subtype.ext (congrArg (fun p => (squarePoint p).val) h)⟩

structure AvoidingDisk (S : Set Space) (B : Square → Space) where
  map : Disk → Space
  emb : IsEmbedding map
  boundary : range (map ∘ rimIn)=S
  contact : ∀ p, B p∈range map ↔ End p.2

noncomputable def exterior (X : Bool → Time → Space) (e : Bool) (u : Time) : Space :=
  X e (unitInterval.symmHomeomorph u)

private theorem end_value {S B A X} (f : Frame S B A X) (e h : Bool) :
    exterior X e (face h)=B (face e,face h) := by
  cases h
  · simpa [exterior,face] using! f.start e
  · simpa [exterior,face] using! f.finish e

private theorem boundary_marking {S B A X} (f : Frame S B A X)
    (dis : Disjoint (range (A false)) (range (A true))) :
    ∃ g : Rim → Space, IsEmbedding g ∧ range g=S ∧
      (∀ e z, g (edgeRim ((false,e),z))=B (z,face e)) ∧
      ∀ e u, g (edgeRim ((true,e),u))=exterior X e u := by
  let mark (p : Edges) := if p.1.1 then exterior X p.1.2 p.2 else B (p.2,face p.1.2)
  have cm : Continuous mark := by
    apply continuous_prod_of_discrete_left.mpr
    rintro ⟨k,e⟩
    cases k
    · change Continuous (fun u : Time => B (u,face e))
      exact f.band_emb.continuous.comp (continuous_id.prodMk continuous_const)
    · exact (f.arc_emb e).continuous.comp unitInterval.symmHomeomorph.continuous
  have cur (e) : Function.Injective (exterior X e) := (f.arc_emb e).injective.comp unitInterval.symmHomeomorph.injective
  have inComp (e u) : exterior X e u∈range (A e) := (f.components e).symm ▸ Or.inl (mem_range_self _)
  have lab {e h : Bool} {u v} (hit : exterior X e u=exterior X h v) : e=h := by
    cases e <;> cases h
    · rfl
    · exact (disjoint_left.mp dis (inComp false u) (hit.symm ▸ inComp true v)).elim
    · exact (disjoint_left.mp dis (inComp false v) (hit ▸ inComp true u)).elim
    · rfl
  have cross (z u : Time) (h e : Bool) :
      B (z,face h)=exterior X e u ↔ (z,face h)=(face e,u) := by
    constructor
    · intro eq
      have zEq := ((f.incidence e (z,face h)).mp ⟨_,eq.symm⟩).1
      change z=face e at zEq
      subst z
      exact Prod.ext rfl (cur e ((end_value f e h).trans eq))
    · intro eq
      exact (congrArg B eq).trans ((congrArg (fun t => B (face e,t)) (congrArg Prod.snd eq).symm).trans
        ((end_value f e h).symm.trans (congrArg (exterior X e) (congrArg Prod.snd eq))))
  have fibers (a b : Edges) : edgeRim a=edgeRim b ↔ mark a=mark b := by
    rw [edgeRim_eq]
    rcases a with ⟨⟨k,e⟩,u⟩; rcases b with ⟨⟨j,h⟩,v⟩
    cases k <;> cases j
    · exact f.band_emb.injective.eq_iff.symm
    · exact (cross u v e h).symm
    · exact eq_comm.trans ((cross v u h e).symm.trans eq_comm)
    · change (face e,u)=(face h,v) ↔ exterior X e u=exterior X h v
      have fi : Function.Injective face := by
        intro x y eq; cases x <;> cases y
        · rfl
        · exact (one_ne_zero (show (1:Time)=0 from eq)).elim
        · exact (zero_ne_one (show (0:Time)=1 from eq)).elim
        · rfl
      constructor
      · intro eq; exact congrArg₂ (exterior X) (fi (congrArg Prod.fst eq)) (congrArg Prod.snd eq)
      · intro eq; have same := lab eq; subst h; exact Prod.ext rfl (cur e eq)
  obtain ⟨g,eg,ag⟩ := paste_embedding edgeRim edgeRim_cont edgeRim_onto mark cm fibers
  refine ⟨g,eg,?_,fun e z => ag ((false,e),z),fun e u => ag ((true,e),u)⟩
  ext y
  constructor
  · rintro ⟨r,rfl⟩
    obtain ⟨⟨⟨k,e⟩,u⟩,rfl⟩ := edgeRim_onto r
    rw [ag]; cases k
    · exact (f.trace (u,face e)).mpr (face_end e)
    · exact f.exterior e (mem_range_self _)
  · intro ys
    by_cases yb : y∈range B
    · obtain ⟨p,rfl⟩ := yb
      obtain ⟨e,eq⟩ := end_face ((f.trace p).mp ys)
      exact ⟨edgeRim ((false,e),p.1),(ag _).trans (congrArg B (Prod.ext rfl eq))⟩
    · obtain ⟨e,t,ht⟩ := f.outside y ys yb
      refine ⟨edgeRim ((true,e),unitInterval.symmHomeomorph.symm t),(ag _).trans ?_⟩
      exact (congrArg (X e) (unitInterval.symmHomeomorph.apply_symm_apply t)).trans ht

theorem mark_disk {S B A X} (frame : Frame S B A X) (dis : Disjoint (range (A false)) (range (A true)))
    (d : AvoidingDisk S B) :
    ∃ f : Square → Space, IsEmbedding f ∧ range f=range d.map ∧
      (∀ e z, f (z,face e)=B (z,face e)) ∧ ∀ e u, f (face e,u)=exterior X e u := by
  obtain ⟨g,eg,gs,horiz,vert⟩ := boundary_marking frame dis
  let bd := d.map ∘ rimIn
  have eb : IsEmbedding bd := d.emb.comp rimIn_embedding
  let h := (eg.toHomeomorph.trans (Homeomorph.setCongr (gs.trans d.boundary.symm))).trans eb.toHomeomorph.symm
  have hb (u : Rim) : d.map (rimIn (h u))=g u := congrArg Subtype.val (eb.toHomeomorph.apply_symm_apply _)
  obtain ⟨H,fix⟩ := extend_rim h
  let f := d.map ∘ H ∘ squarePoint
  have ef := d.emb.comp (H.isEmbedding.comp (squarePoint_cont.isClosedEmbedding squarePoint_inj).isEmbedding)
  have all (p : Edges) : f (edgePoint p)=g (edgeRim p) := by
    change d.map (H (rimIn (edgeRim p)))=_
    rw [fix,hb]
  exact ⟨f,ef,by dsimp only [f]; rw [range_comp,(H.surjective.comp squarePoint_surj).range_eq,image_univ],
    fun e z => (all ((false,e),z)).trans (horiz e z),fun e u => (all ((true,e),u)).trans (vert e u)⟩

end
end TrexagonTransfer.BandAnnulus

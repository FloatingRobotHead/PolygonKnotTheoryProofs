import TrexagonCompat
import MarkedBallArcs
import MarkedMeridianIntersection

namespace TrexagonTransfer.MarkedBandBall
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

noncomputable def railPath (d : ℝ) (u : Bool) (t : Time) : XYZ :=
  ((1+2*d)*t.val-d,level u,0)

theorem straight_filling {d : ℝ} (hd : 0 < d) :
    box d ∩ rails = range (railPath d false) ∪ range (railPath d true) ∧
    ∀ u, IsEmbedding (railPath d u) ∧ railPath d u 0 = port d (true,u) ∧
      railPath d u 1 = port d (false,u) := by
  have pos : 0 < 1+2*d := by linarith
  constructor
  · ext p
    constructor
    · rintro ⟨⟨⟨lo,hi⟩,_,_⟩,hr⟩
      let t : Time := ⟨(p.1+d)/(1+2*d),div_nonneg (by linarith) pos.le,(div_le_one pos).mpr (by linarith)⟩
      have tx : (1+2*d)*t.val-d = p.1 := by dsimp [t]; field_simp <;> ring
      exact hr.elim (fun h => Or.inl ⟨t,Prod.ext tx h.symm⟩) (fun h => Or.inr ⟨t,Prod.ext tx h.symm⟩)
    · have mem (u) (t : Time) : railPath d u t ∈ box d ∩ rails := by
        have bx : (1+2*d)*t.val-d ∈ Icc (-d) (1+d) := ⟨by nlinarith [mul_nonneg pos.le t.property.1],
          by nlinarith [mul_nonneg pos.le (sub_nonneg.mpr t.property.2)]⟩
        have by' : level u ∈ Icc (-d) (1+d) := by cases u <;> constructor <;> dsimp [level] <;> linarith
        exact ⟨⟨bx,by',by change -d ≤ 0; linarith,hd.le⟩,by cases u <;> simp [railPath,level,rails]⟩
      rintro (⟨t,rfl⟩|⟨t,rfl⟩)
      exacts [mem false t,mem true t]
  · intro u
    have cont : Continuous (railPath d u) := by unfold railPath; fun_prop
    refine ⟨(cont.isClosedEmbedding ?_).isEmbedding,?_,?_⟩
    · intro a b eq
      have ex : (1+2*d)*a.val-d = (1+2*d)*b.val-d := congrArg Prod.fst eq
      exact Subtype.ext (mul_left_cancel₀ pos.ne' (by linarith))
    · simp [railPath,port,wallX]
    · simp [railPath,port,wallX]; ring

structure Presentation (J : (ℝ × ℂ) ≃ₜ Space) (K : Set Space) (A : Bool → CircleMap) where
  d : ℝ
  positive : 0 < d
  strand : Bool → Time → Space
  disjoint_strands : Disjoint (range (strand false)) (range (strand true))
  shared_exterior : exterior J d K = range (strand false) ∪ range (strand true)
  unknot_filling : K = (range (strand false) ∪ range (strand true)) ∪ chart J '' (box d ∩ rails)
  split_filling : range (A false) ∪ range (A true) =
    (range (strand false) ∪ range (strand true)) ∪ chart J '' (box d ∩ caps)
  strand_data : ∀ e, IsEmbedding (strand e) ∧ strand e 0 = chart J (port d (e,true)) ∧
      strand e 1 = chart J (port d (e,false)) ∧ range (strand e) ⊆ range (A e) ∧
      range (A e) = range (strand e) ∪ range (chart J ∘ capPath d e) ∧
      ∀ t, strand e t ∈ chart J '' box d ↔ t=0 ∨ t=1
  traces : ∀ p ∈ box d, (chart J p ∈ K ↔ p ∈ rails) ∧
    (chart J p ∈ range (A false) ∪ range (A true) ↔ p ∈ caps)

theorem marked_ball_of_standard_band (J : (ℝ × ℂ) ≃ₜ Space) {K : Set Space}
    {A : Bool → CircleMap} {i : Bool} (std : StandardBandSum K (J ∘ coord) A i)
    (rn : RailNeighborhood K J) : Nonempty (Presentation J K A) := by
  obtain ⟨d,hd,trace,eq,knot,link⟩ := two_fillings J std rn
  obtain ⟨X,disj,ext,arcs⟩ := exterior_strands J std hd (fun p h => (trace p h).2) eq
  exact ⟨⟨d,hd,X,disj,ext,ext ▸ knot,ext ▸ link,arcs,trace⟩⟩

theorem Presentation.physical_cross_disk {J : (ℝ × ℂ) ≃ₜ Space} {K : Set Space}
    {A : Bool → CircleMap} (P : Presentation J K A) :
    ∃ f : ℂ → Space, IsEmbedding f ∧ f '' closedBall 0 1 = chart J '' disk P.d ∧
      f '' sphere 0 1 = chart J '' rim P.d ∧
      Disjoint (f '' closedBall 0 1) (range (A false) ∪ range (A true)) ∧
      ∀ q : Time × Time, J (coord q) ∈ f '' closedBall 0 1 ↔ q.1.val = 1/2 := by
  obtain ⟨g,eg,hb,hs⟩ := disk_chart P.positive
  refine ⟨chart J ∘ g,(chart J).isEmbedding.comp eg,by rw [image_comp,hb],
    by rw [image_comp,hs],?_,?_⟩
  · rw [image_comp,hb]
    apply disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ hm
    exact disjoint_left.mp (disk_clears_caps P.d) hp (((P.traces _ hp.1).2).mp hm)
  · rw [image_comp,hb]
    exact cross_section P.positive J

end
end TrexagonTransfer.MarkedBandBall

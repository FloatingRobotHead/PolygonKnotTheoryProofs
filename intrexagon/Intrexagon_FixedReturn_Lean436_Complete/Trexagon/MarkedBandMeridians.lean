import TrexagonCompat
import MarkedBandBall
import Mathlib.Analysis.Normed.Module.Connected

namespace TrexagonTransfer.MarkedBandBall
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

noncomputable def wallX (d : ℝ) (left : Bool) : ℝ := if left then -d else 1+d
noncomputable def level (upper : Bool) : ℝ := if upper then 1 else 0
noncomputable def port (d : ℝ) (k : Bool × Bool) : XYZ := (wallX d k.1, level k.2, 0)

theorem four_distinct {d : ℝ} (hd : 0 < d) : Function.Injective (port d) := by
  rintro ⟨e,u⟩ ⟨f,v⟩ h
  have a := congrArg Prod.fst h
  have b := congrArg (fun p : XYZ => p.2.1) h
  change wallX d e = wallX d f at a
  change level u = level v at b
  clear h
  cases e <;> cases u <;> cases f <;> cases v <;>
    simp_all [port,wallX,level] <;> linarith

theorem wall_iff (d : ℝ) (p : XYZ) :
    p ∈ frontier (box d) ↔ p ∈ box d ∧ p ∉ inside d := by
  rw [frontier, (box_compact d).isClosed.closure_eq, box_interior]
  rfl

theorem face_line_wall {d : ℝ} (hd : 0 < d) (e : Bool) {y : ℝ} (hy : y ∈ Icc 0 1) :
    (wallX d e, y, (0:ℝ)) ∈ frontier (box d) := by
  rw [wall_iff]
  obtain ⟨hy,hy'⟩ := hy
  have bx : wallX d e ∈ Icc (-d) (1+d) := by
    cases e <;> constructor <;> dsimp [wallX] <;> linarith
  exact ⟨⟨bx,⟨by dsimp; linarith,by dsimp; linarith⟩,by dsimp; linarith,hd.le⟩,
    fun h => by have h' := h.1; cases e <;> simp [wallX] at h'⟩

theorem port_wall {d : ℝ} (hd : 0 < d) (k : Bool × Bool) : port d k ∈ frontier (box d) :=
  face_line_wall hd k.1 (by cases k.2 <;> norm_num [level])

theorem wall_rails {d : ℝ} (hd : 0 < d) : frontier (box d) ∩ rails = range (port d) := by
  ext p
  constructor
  · rintro ⟨hw,hr⟩
    obtain ⟨⟨hx,hy,hz⟩,off⟩ := (wall_iff d p).mp hw
    have lift (u : Bool) (eq : p.2 = (level u,0)) : p ∈ range (port d) := by
      have y : p.2.1 = level u := congrArg Prod.fst eq
      have z : p.2.2 = 0 := congrArg Prod.snd eq
      have uy : (level u) ∈ Ioo (-d) (1+d) := by cases u <;> constructor <;> dsimp [level] <;> linarith
      have xx : p.1 = -d ∨ p.1 = 1+d := by
        by_cases he : p.1 = -d
        · exact Or.inl he
        by_cases hf : p.1 = 1+d
        · exact Or.inr hf
        exfalso
        exact off ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm he),lt_of_le_of_ne hx.2 hf⟩,
          y ▸ uy,z ▸ (show (0:ℝ) ∈ Ioo (-d) d from ⟨by linarith,hd⟩)⟩
      exact xx.elim (fun h => ⟨(true,u),Prod.ext h.symm eq.symm⟩)
        (fun h => ⟨(false,u),Prod.ext h.symm eq.symm⟩)
    exact hr.elim (lift false) (lift true)
  · rintro ⟨k,rfl⟩
    exact ⟨port_wall hd k,by rcases k with ⟨e,u⟩; cases u <;> simp [port,level,rails]⟩

theorem wall_caps {d : ℝ} (hd : 0 < d) : frontier (box d) ∩ caps = range (port d) := by
  rw [← wall_rails hd]
  ext p
  constructor
  · rintro ⟨hw,⟨hr,_⟩ | ⟨hx,hy,hz⟩⟩
    · exact ⟨hw,hr⟩
    · have off := ((wall_iff d p).mp hw).2
      obtain ⟨lo,hi⟩ := hy
      exfalso
      apply off
      change (_ < _ ∧ _ < _) ∧ (_ < _ ∧ _ < _) ∧ _ < _ ∧ _ < _
      rcases hx with hx|hx <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨hw,hr⟩
    obtain ⟨k,h⟩ := (wall_rails hd ▸ (⟨hw,hr⟩ : p ∈ frontier (box d) ∩ rails) : p ∈ range (port d))
    refine ⟨hw,Or.inl ⟨hr,?_⟩⟩
    rw [← h]
    rcases k with ⟨e,u⟩
    intro ⟨a,b⟩
    cases e <;> dsimp [port,wallX] at a b <;> linarith

noncomputable def disk (d : ℝ) : Set XYZ := box d ∩ {p | p.1 = 1/2}
noncomputable def rim (d : ℝ) : Set XYZ := frontier (box d) ∩ {p | p.1 = 1/2}
noncomputable def railDisk (d : ℝ) : Set XYZ := box d ∩ {p | p.2.1 = 1/2}
noncomputable def railRim (d : ℝ) : Set XYZ := frontier (box d) ∩ {p | p.2.1 = 1/2}

theorem cross_section {d : ℝ} (hd : 0 < d) (J : (ℝ × ℂ) ≃ₜ Space) (q : Time × Time) :
    (J (coord q) ∈ chart J '' disk d) ↔ q.1.val = 1/2 := by
  have e : J (coord q) = chart J (core q) := congrArg J (material_core q).symm
  rw [e,(chart J).injective.mem_set_image]
  exact ⟨fun h => h.2,fun h => ⟨interior_subset (box_interior d ▸ core_inside hd q),h⟩⟩

theorem disk_clears_caps (d : ℝ) : Disjoint (disk d) caps := by
  apply disjoint_left.mpr
  rintro p ⟨_,hx⟩ (⟨_,off⟩ | ⟨ends,_,_⟩)
  · exact off (hx ▸ (by norm_num : (1/2:ℝ) ∈ Icc 0 1))
  · change p.1 = 1/2 at hx
    rcases ends with h|h <;> linarith

theorem rail_disk_clears_rails (d : ℝ) : Disjoint (railDisk d) rails := by
  apply disjoint_left.mpr
  rintro p ⟨_,hy⟩ (h|h) <;> have e := congrArg Prod.fst h <;>
    change p.2.1 = 1/2 at hy <;> norm_num at e <;> linarith

private noncomputable def rectangle (d : ℝ) : Set (ℝ × ℝ) := Icc (-d) (1+d) ×ˢ Icc (-d) d

theorem disk_chart {d : ℝ} (hd : 0 < d) :
    ∃ f : ℂ → XYZ, IsEmbedding f ∧ f '' closedBall 0 1 = disk d ∧
      f '' sphere 0 1 = rim d := by
  let G := Complex.equivRealProdCLM.symm
  let R := rectangle d
  let insertX := Prod.mk (1/2:ℝ) (β := ℝ × ℝ)
  have rc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have cv : Convex ℝ R := (convex_Icc _ _).prod (convex_Icc _ _)
  have ri : interior R = Ioo (-d) (1+d) ×ˢ Ioo (-d) d := by
    simp only [R,rectangle,interior_prod_eq,interior_Icc]
  have ri0 : (0,0) ∈ interior R := by rw [ri]; exact ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,by dsimp; linarith,hd⟩
  have interior_eq := (G.toHomeomorph.image_interior R).symm
  have compact := rc.image G.continuous
  obtain ⟨H,_,hb,hw⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := G '' R) (cv.linear_image G.toLinearMap)
    (interior_eq ▸ ⟨_,mem_image_of_mem G ri0⟩) compact.isBounded
  rw [compact.isClosed.closure_eq] at hb
  let W := G.toHomeomorph.trans H
  have whole : W '' R = closedBall 0 1 := by rw [image_image] at hb; exact hb
  have wall : W '' frontier R = sphere 0 1 := by
    change H '' frontier (G.toHomeomorph '' R) = _ at hw
    rw [← G.toHomeomorph.image_frontier] at hw
    rw [image_image] at hw
    exact hw
  have ix : (1/2:ℝ) ∈ Ioo (-d) (1+d) := ⟨by linarith,by linarith⟩
  have bx : (1/2:ℝ) ∈ Icc (-d) (1+d) := ⟨ix.1.le,ix.2.le⟩
  have diskEq : insertX '' R = disk d := by
    ext p
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨bx,hv⟩,rfl⟩
    · rintro ⟨⟨_,hv⟩,hx⟩
      exact ⟨p.2,hv,Prod.ext hx.symm rfl⟩
  have rimEq : insertX '' frontier R = rim d := by
    rw [frontier,rc.isClosed.closure_eq,ri]
    ext p
    constructor
    · rintro ⟨v,⟨hv,off⟩,rfl⟩
      exact ⟨(wall_iff _ _).mpr ⟨⟨bx,hv⟩,fun h => off h.2⟩,rfl⟩
    · rintro ⟨hw,hx⟩
      obtain ⟨hp,off⟩ := (wall_iff _ _).mp hw
      exact ⟨p.2,⟨hp.2,fun h => off ⟨hx ▸ ix,h⟩⟩,Prod.ext hx.symm rfl⟩
  refine ⟨insertX ∘ W.symm,(isEmbedding_prodMkRight _).comp W.symm.isEmbedding,?_,?_⟩
  · rw [← whole,image_comp,W.image_symm,W.preimage_image,diskEq]
  · rw [← wall,image_comp,W.image_symm,W.preimage_image,rimEq]

end
end TrexagonTransfer.MarkedBandBall

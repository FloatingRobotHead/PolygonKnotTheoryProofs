import TrexagonCompat
import MarkedChordEmbeddedMovie

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Topology
open scoped Topology
noncomputable section

variable {K : AnalyticKnot} {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E)

private theorem reversed_chord (A B : Space) (l r : ℝ) :
    edge B A '' Icc (1-r) (1-l)=edge A B '' Icc l r := by
  ext x; constructor <;> rintro ⟨t,ht,rfl⟩ <;>
    exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by unfold edge; module⟩

theorem smoothingCircles_bandSurgery :
    ∀ᶠ s in 𝓝[≠] E.b,
      bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
      range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) := by
  obtain ⟨aL,lp,pb,bq,qr,Ra⟩ := E.times
  have near : ∀ᶠ s in 𝓝 E.b, s∈Ioo E.p E.q := isOpen_Ioo.mem_nhds ⟨pb,bq⟩
  have pos : ∀ᶠ s in 𝓝 E.b, 0<C.scale s := C.scale.continuous.continuousAt.eventually
    (isOpen_Ioi.mem_nhds (show C.scale E.b∈Ioi 0 by rw [C.atEvent.2.2]; norm_num))
  filter_upwards [C.local_tangle,C.cylinder_trace.filter_mono nhdsWithin_le_nhds,
    C.marks.filter_mono nhdsWithin_le_nhds,C.smoothingCircles_trace.filter_mono nhdsWithin_le_nhds,
    pos.filter_mono nhdsWithin_le_nhds,near.filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : {E.b}ᶜ ∈ 𝓝[≠] E.b)] with s model cylinder marks images gp win ne
  have hs : s∈Icc E.L E.R := ⟨(lp.trans win.1).le,(win.2.trans qr).le⟩
  have as := aL.trans (lp.trans win.1)
  obtain ⟨H,_,_,move,fix,_⟩ := model
  have size (z : Time) : ‖halfTurn (decide (E.b<s)) z‖=1/2 := by
    cases decide (E.b<s) <;> simp [halfTurn,norm_mul,Complex.norm_exp]
  have nz (z : Time) : crossingStrand (C.height s) z≠0 := by
    intro eq
    have h := (move z).2
    rw [eq] at h
    have bad := congrArg Prod.snd (h.symm.trans (move z).1)
    have v : halfTurn (decide (E.b<s)) z=0 := bad
    have n := size z; rw [v,norm_zero] at n; norm_num at n
  have inDisk (z : Time) : ‖crossingStrand (C.height s) z‖≤1 := by
    by_contra! big
    have eq := congrArg Prod.snd (((fix (1,z) _ big.le).symm.trans (move z).2))
    change crossingStrand (C.height s) z=halfTurn (decide (E.b<s)) z at eq
    rw [eq,size] at big; norm_num at big
  have hn : C.height s≠0 := by
    intro eq; apply nz ⟨1/2,by constructor <;> norm_num⟩
    rw [eq]; apply Complex.ext <;> norm_num [crossingStrand]
  let B := C.box s ∘ chordBand (C.height s)
  have trace (p : Time × Time) : B p∈E.D.family s ↔ p.2=0 ∨ p.2=1 := by
    rcases p with ⟨z,u⟩
    let d := crossingStrand (C.height s) z
    have bound : ‖(u:ℂ)*d‖≤1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u.property.1]
      exact mul_le_one₀ u.property.2 (norm_nonneg _) (inDisk z)
    change C.box s (z.val,(u:ℂ)*d)∈_ ↔ _
    rw [cylinder z _ bound]
    change (u:ℂ)*d=0 ∨ (u:ℂ)*d=d ↔ u=0 ∨ u=1
    constructor
    · rintro (h|h)
      · exact Or.inl (Subtype.ext (Complex.ofReal_injective ((mul_eq_zero.mp h).resolve_right (nz z))))
      · exact Or.inr (Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ (nz z) (h.trans (one_mul d).symm))))
    · rintro (rfl|rfl) <;> simp
  let M : MarkedBandLoop := {
    a := E.a, s := s, source := E.D.editedSource, returning := edge (K.curve s) (K.curve E.a),
    band := B, f := fun z => C.cutTime (C.fixedMark s z), g := fun z => 1-C.movingMark s z,
    fs := E.D.editedSource_continuous, gs := by unfold edge; fun_prop
    bs := (C.box s).isEmbedding.comp (chordBand_isEmbedding hn)
    fi := E.D.editedSource_injOn E.anchor Ra hs
    gi := (chord_parameter_injective (Cap.distinct_anchor K E.anchor ⟨as,hs.2.trans_lt Ra⟩)).injOn
    fc := by unfold cutTime fixedMark; fun_prop
    gc := by unfold movingMark; fun_prop
    fo := by
      intro z z' zz; apply C.cutTime_strict; apply add_lt_add_right
      apply mul_lt_mul_of_pos_left _ C.positive; linarith only [show (z:ℝ)<z' from zz]
    go := by
      intro z z' zz; apply sub_lt_sub_left
      apply div_lt_div_of_pos_right _ gp; apply add_lt_add_right
      apply mul_lt_mul_of_pos_left _ C.positive; linarith only [show (z:ℝ)<z' from zz]
    fx := fun z => C.cutTime_inside hs.1 (Ioo_subset_Icc_self (marks z).1)
    gx := fun z => ⟨by change 0<1-(C.w+C.radius*(1-2*(z:ℝ)))/C.scale s; linarith [(marks z).2.1.2],
      by change 1-(C.w+C.radius*(1-2*(z:ℝ)))/C.scale s<1; linarith [(marks z).2.1.1]⟩
    meet := fun _ ht _ hu => E.D.edited_return_incidence E.anchor Ra hs as (fun h => ne ((E.isolated s win).1 h)) ht hu
    fRail := fun z => by
      simpa [B,chordBand,fixedMark] using! (marks z).2.2.1.trans (C.cutTime_point (Ioo_subset_Icc_self (marks z).1)).symm
    gRail := fun z => by
      have reflect (u : ℝ) : edge (K.curve E.a) (K.curve s) u=edge (K.curve s) (K.curve E.a) (1-u) := by
        unfold edge; module
      simpa [B,chordBand,movingMark] using! (marks z).2.2.2.trans (reflect _)
    trace := fun p => by
      change B p∈E.D.editedSource '' Icc E.a s ∪ returnEdge K E.a s ↔ _
      rw [←E.D.family_eq_editedSource hs]; exact trace p }
  have knot : M.knot=E.D.family s := (E.D.family_eq_editedSource hs).symm
  rw [←knot,show C.box s ∘ chordBand (C.height s)=M.band from rfl,M.smoothing_eq,
    (images.1 false).2,(images.1 true).2]
  have early : M.early=C.componentTrace s false := by
    have flip := reversed_chord (K.curve E.a) (K.curve s) 0 (C.returnFoot s false)
    simp only [sub_zero] at flip
    change (_ ∪ edge _ _ '' Icc (1-C.returnFoot s false) 1) ∪ _ = (_ ∪ edge _ _ '' Icc 0 (C.returnFoot s false)) ∪ _
    rw [flip]; rfl
  have late : M.late=C.componentTrace s true := by
    have flip := reversed_chord (K.curve E.a) (K.curve s) (C.returnFoot s true) 1
    simp only [sub_self] at flip
    change (_ ∪ edge _ _ '' Icc 0 (1-C.returnFoot s true)) ∪ _ = (_ ∪ edge _ _ '' Icc (C.returnFoot s true) 1) ∪ _
    rw [flip]; rfl
  rw [early,late]

end
end Trefoil.Tangle.MarkedCrossingChart

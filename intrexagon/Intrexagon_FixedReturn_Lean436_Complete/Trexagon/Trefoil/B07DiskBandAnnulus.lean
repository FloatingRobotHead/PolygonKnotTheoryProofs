import TrexagonCompat
import Trefoil.B07DiskMarking

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section

abbrev Angle := sphere (0:ℂ) 1
abbrev Cylinder := Time × Angle

theorem angle_iff (z : ℂ) : z∈sphere (0:ℂ) 1 ↔ z.re^2+z.im^2=1 := by
  rw [mem_sphere_zero_iff_norm,←sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,Complex.normSq_apply]
  simp [pow_two]

noncomputable def halfHeight (u : Time) : ℝ := Real.sqrt (1-(coordScalar u)^2)

private theorem height_sq (u : Time) : (halfHeight u)^2=1-(coordScalar u)^2 := by
  obtain ⟨lo,hi⟩ := abs_le.mp (scalar_bound u)
  exact Real.sq_sqrt (by nlinarith [mul_nonneg (show 0≤1+coordScalar u by linarith) (show 0≤1-coordScalar u by linarith)])

noncomputable def halfAngle (e : Bool) (u : Time) : Angle :=
  ⟨⟨coordScalar u,if e then halfHeight u else -halfHeight u⟩,(angle_iff _).mpr (by
    have sq := height_sq u
    cases e <;> simp only [Bool.false_eq_true,if_false,if_true,neg_sq] <;> linarith only [sq])⟩

theorem halfAngle_cont (e : Bool) : Continuous (halfAngle e) := by
  have cx : Continuous coordScalar := by unfold coordScalar; fun_prop
  have cy : Continuous halfHeight := by unfold halfHeight coordScalar; fun_prop
  cases e
  · exact (Complex.equivRealProdCLM.symm.continuous.comp (cx.prodMk cy.neg)).subtype_mk _
  · exact (Complex.equivRealProdCLM.symm.continuous.comp (cx.prodMk cy)).subtype_mk _

private theorem zero_height (u : Time) : halfHeight u=0 ↔ End u := by
  rw [←scalar_end]
  have h := height_sq u
  constructor
  · intro z; apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [z] at h
    rw [sq_abs]; nlinarith only [h]
  · intro eq; have hsq := congrArg (fun s : ℝ => s^2) eq
    change |coordScalar u|^2=1^2 at hsq; rw [sq_abs] at hsq
    nlinarith

theorem halfAngle_eq (e h : Bool) (u v : Time) :
    halfAngle e u=halfAngle h v ↔ u=v ∧ (e=h ∨ End u) := by
  constructor
  · intro eq
    have uv := scalar_injective (congrArg (fun z : Angle => z.val.re) eq)
    subst v; refine ⟨rfl,?_⟩
    by_cases same : e=h
    · exact .inl same
    · right
      have im := congrArg (fun z : Angle => z.val.im) eq
      apply (zero_height u).mp
      cases e <;> cases h
      · exact (same rfl).elim
      · change -halfHeight u=halfHeight u at im; linarith
      · change halfHeight u= -halfHeight u at im; linarith
      · exact (same rfl).elim
  · rintro ⟨rfl,rfl|boundary⟩
    · rfl
    · apply Subtype.ext; apply Complex.ext
      · rfl
      · cases e <;> cases h <;> simp [halfAngle,(zero_height u).mpr boundary]

theorem halfAngle_onto (z : Angle) : ∃ e u, halfAngle e u=z := by
  have h := (angle_iff z.val).mp z.property
  have lo : -1≤z.val.re := by nlinarith [sq_nonneg z.val.im,sq_nonneg (z.val.re+1)]
  have hi : z.val.re≤1 := by nlinarith [sq_nonneg z.val.im,sq_nonneg (z.val.re-1)]
  let u : Time := ⟨(z.val.re+1)/2,by constructor <;> linarith⟩
  have real : coordScalar u=z.val.re := by dsimp [coordScalar,u]; ring
  have sq : (halfHeight u)^2=z.val.im^2 := by rw [height_sq,real]; linarith
  have nonneg : 0≤halfHeight u := Real.sqrt_nonneg _
  rcases le_total 0 z.val.im with pos|neg
  · exact ⟨true,u,Subtype.ext (Complex.ext real ((sq_eq_sq₀ nonneg pos).mp sq))⟩
  · refine ⟨false,u,Subtype.ext (Complex.ext real ?_)⟩
    have eq : halfHeight u = -z.val.im := (sq_eq_sq₀ nonneg (neg_nonneg.mpr neg)).mp (by rwa [neg_sq])
    change -halfHeight u=z.val.im; rw [eq,neg_neg]

structure MarkedAnnulus (B : Square → Space) (L : Bool → Set Space) where
  map : Cylinder → Space
  emb : IsEmbedding map
  band : ∀ p : Square, map (p.1,halfAngle false p.2)=B p
  rims : ∀ e, range (fun w : Angle => map (face e,w))=L e

theorem annulus_from_frame {S B A X} (frame : Frame S B A X) (dis : Disjoint (range (A false)) (range (A true)))
    (d : AvoidingDisk S B) : ∃ a : MarkedAnnulus B (fun e => range (A e)),
      range a.map=range d.map ∪ range B := by
  obtain ⟨f,ef,rf,rail,outer⟩ := mark_disk frame dis d
  let q (p : Bool × Square) : Cylinder := (p.2.1,halfAngle p.1 p.2.2)
  let g (p : Bool × Square) := if p.1 then f p.2 else B p.2
  have cq : Continuous q := continuous_prod_of_discrete_left.mpr (fun e =>
    continuous_fst.prodMk ((halfAngle_cont e).comp continuous_snd))
  have cg : Continuous g := by
    apply continuous_prod_of_discrete_left.mpr
    intro e; cases e
    · exact frame.band_emb.continuous
    · exact ef.continuous
  have onto : Function.Surjective q := by
    rintro ⟨z,w⟩; obtain ⟨e,u,rfl⟩ := halfAngle_onto w; exact ⟨(e,z,u),rfl⟩
  have onRail {p : Square} (b : End p.2) : f p=B p := by
    obtain ⟨e,eq⟩ := end_face b
    simpa only [eq] using! rail e p.1
  have both (p s : Square) : B p=f s ↔ p=s ∧ End p.2 := by
    constructor
    · intro eq
      have mem : B p∈range d.map := rf ▸ (⟨s,eq.symm⟩ : B p∈range f)
      have foot := (d.contact p).mp mem
      exact ⟨ef.injective ((onRail foot).trans eq),foot⟩
    · rintro ⟨rfl,h⟩; exact (onRail h).symm
  have model (e h : Bool) (p s : Square) :
      q (e,p)=q (h,s) ↔ p=s ∧ (e=h ∨ End p.2) := by
    change (p.1,halfAngle e p.2)=(s.1,halfAngle h s.2) ↔ _
    rw [Prod.mk.injEq,halfAngle_eq]
    exact ⟨fun k => ⟨Prod.ext k.1 k.2.1,k.2.2⟩,fun ⟨eq,k⟩ => ⟨congrArg Prod.fst eq,congrArg Prod.snd eq,k⟩⟩
  have fibers (x y) : q x=q y ↔ g x=g y := by
    rcases x with ⟨e,p⟩; rcases y with ⟨h,s⟩; rw [model]
    cases e <;> cases h
    · simpa [g] using! (show p=s ↔ B p=B s from frame.band_emb.injective.eq_iff.symm)
    · simpa [g] using! (both p s).symm
    · simp only [Bool.true_eq_false,false_or,g,if_true,Bool.false_eq_true,if_false]
      rw [eq_comm (a:=f p),both]
      exact ⟨fun ⟨eq,t⟩ => ⟨eq.symm,eq ▸ t⟩,fun ⟨eq,t⟩ => ⟨eq.symm,eq ▸ t⟩⟩
    · simpa [g] using! (show p=s ↔ f p=f s from ef.injective.eq_iff.symm)
  obtain ⟨a,ea,acts⟩ := paste_embedding q cq onto g cg fibers
  have ab (p : Square) : a (p.1,halfAngle false p.2)=B p := acts (false,p)
  have af (p : Square) : a (p.1,halfAngle true p.2)=f p := acts (true,p)
  refine ⟨⟨a,ea,ab,?_⟩,?_⟩
  · intro e
    rw [frame.components]
    ext x
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨k,u,rfl⟩ := halfAngle_onto w
      cases k
      · exact .inr ⟨u,(ab (face e,u)).symm⟩
      · exact .inl ⟨_,((af (face e,u)).trans (outer e u)).symm⟩
    · rintro (⟨u,rfl⟩|⟨u,rfl⟩)
      · obtain ⟨v,hv⟩ := unitInterval.symmHomeomorph.surjective u
        exact ⟨halfAngle true v,((af (face e,v)).trans (outer e v)).trans (congrArg (X e) hv)⟩
      · exact ⟨halfAngle false u,ab (face e,u)⟩
  · change range a=_
    rw [←rf]; ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨⟨k,p⟩,rfl⟩ := onto y
      cases k
      · exact .inr ⟨p,(ab p).symm⟩
      · exact .inl ⟨p,(af p).symm⟩
    · rintro (⟨p,rfl⟩|⟨p,rfl⟩)
      · exact ⟨_,af p⟩
      · exact ⟨_,ab p⟩

theorem step_three (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap} {i : Bool}
    (std : StandardBandSum S (J ∘ coord) A i) (rails : RailNeighborhood S J)
    (d : AvoidingDisk S (J ∘ coord)) :
    ∃ a : MarkedAnnulus (J ∘ coord) (fun e => range (A e)), range a.map=range d.map∪range (J ∘ coord) := by
  obtain ⟨U,_,sub,near⟩ := rails
  have tr (p : Square) : (J ∘ coord) p∈S ↔ p.2=0 ∨ p.2=1 := by
    change J (coord p)∈S ↔ _
    rw [near _ (sub p)]
    change ((p.2.val:ℂ)=0 ∨ (p.2.val:ℂ)=1) ↔ _
    constructor
    · exact fun h => h.imp (fun eq => Subtype.ext (Complex.ofReal_injective eq)) (fun eq => Subtype.ext (Complex.ofReal_injective eq))
    · rintro (eq|eq) <;> rw [eq] <;> simp
  obtain ⟨X,fr⟩ := frame_from_surgery std.band_embedded std.circles_embedded std.circles_disjoint
    std.forward_surgery (fun e => (std.short_sides e _).mpr rfl) tr
  exact annulus_from_frame fr std.circles_disjoint d

end
end TrexagonTransfer.BandAnnulus

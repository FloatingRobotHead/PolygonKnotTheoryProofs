import TrexagonCompat
import Trefoil.B07ExteriorNeighborhood

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil
noncomputable section
open private retract retract_at retract_far retract_chart expand from Trefoil.B07AnnulusExterior

structure CollaredExteriorFilling (P : TubeChart) where
  map : RoundDisk → Space
  cont : Continuous map
  outer : ∀ (r : Time) (w : Angle), 1/2 ≤ r.val →
    map (diskRay (r,w))=track P (6-4*r.val) w
  inner : ∀ (z : RoundDisk), ‖z.val‖≤1/2 → ∀ q : Plane × Angle,
    map z=P q → 4≤‖q.1‖

private theorem axis_norm {x : ℝ} (hx : 0≤x) : ‖((x,0):Plane)‖=x := by
  change max |x| |(0:ℝ)|=x
  rw [abs_of_nonneg hx,abs_zero,max_eq_left hx]

private noncomputable def doubleTube : (Plane × Angle) ≃ₜ (Plane × Angle) :=
  (Homeomorph.smulOfNeZero (2:ℝ) (by norm_num) : Plane ≃ₜ Plane).prodCongr
    (Homeomorph.refl Angle)

private theorem push_filling_outward {P : TubeChart} (ep : IsOpenEmbedding P)
    (fill : ExteriorFilling P) :
    ∃ g : RoundDisk → Space, Continuous g ∧ (∀ w, g (boundaryPoint w)=track P 4 w) ∧
      ∀ z q, g z=P q → 4≤‖q.1‖ := by
  obtain ⟨f,cf,rim,exterior⟩ := fill
  let Q := P ∘ doubleTube
  have eq : IsOpenEmbedding Q := ep.comp doubleTube.isOpenEmbedding
  have avoid (z : RoundDisk) : f z∉range (track Q 0) := by
    rintro ⟨w,h⟩
    apply exterior z
    rw [←h]
    change P ((2:ℝ) • ((0,0):Plane),w) ∈ tubeInterior P
    apply (interior_iff P ep _).mpr
    change ‖(2:ℝ) • (0:Plane)‖<2
    norm_num
  refine ⟨retract Q ∘ f,continuous_iff_continuousAt.mpr
    (fun z => (retract_at Q eq (avoid z)).comp cf.continuousAt),?_,?_⟩
  · intro w
    have one : track P 2 w=Q (((1,0):Plane),w) := by
      change P ((2,0),w)=P ((2:ℝ) • ((1,0):Plane),w)
      apply congrArg P; exact Prod.ext (by ext <;> norm_num) rfl
    have radial : expand ((1,0):Plane)=((2,0):Plane) := by
      rw [expand,axis_norm (by norm_num : (0:ℝ)≤1)]
      norm_num
    change retract Q (f (boundaryPoint w))=_
    rw [rim,one,retract_chart Q eq,radial]
    change P ((2:ℝ) • ((2,0):Plane),w)=P ((4,0),w)
    apply congrArg P; exact Prod.ext (by ext <;> norm_num) rfl
  · intro z q hit
    let v := (1/2:ℝ) • q.1
    have back : Q (v,q.2)=P q := by
      change P ((2:ℝ) • ((1/2:ℝ) • q.1),q.2)=P q
      rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]
    have far := retract_far Q eq (avoid z)
    change retract Q (f z)=P q at hit
    rw [hit,←back,interior_iff Q eq,not_lt] at far
    change 2≤‖(1/2:ℝ) • q.1‖ at far
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at far
    linarith

private noncomputable def twiceRadius (t : Time) : Time :=
  ⟨min (2*t.val) 1,le_min (by linarith [t.property.1]) zero_le_one,min_le_right _ _⟩

theorem collar_exterior_filling {P : TubeChart} (ep : IsOpenEmbedding P) (fill : ExteriorFilling P) :
    Nonempty (CollaredExteriorFilling P) := by
  obtain ⟨g,cg,rim,far⟩ := push_filling_outward ep fill
  let core (p : Cylinder) := g (diskRay (twiceRadius p.1,p.2))
  let ann (p : Cylinder) := track P (6-4*p.1.val) p.2
  let F (p : Cylinder) := if p.1.val≤1/2 then core p else ann p
  have cc : Continuous core := cg.comp (diskRay_cont.comp
    ((show Continuous (fun p : Cylinder => twiceRadius p.1) by unfold twiceRadius; fun_prop).prodMk
      continuous_snd))
  have ca : Continuous ann := ep.continuous.comp
    (((show Continuous (fun p : Cylinder => 6-4*p.1.val) by fun_prop).prodMk continuous_const).prodMk continuous_snd)
  have seam (p : Cylinder) (hs : p.1.val=1/2) : core p=ann p := by
    have one : twiceRadius p.1=1 := by apply Subtype.ext; change min (2*p.1.val) 1=1; rw [hs]; norm_num
    change g (diskRay (twiceRadius p.1,p.2))=track P (6-4*p.1.val) p.2
    rw [one,diskRay_one,rim,hs]; norm_num
  have cF : Continuous F := cc.if_le ca (continuous_subtype_val.comp continuous_fst) continuous_const seam
  obtain ⟨f,cf,acts⟩ := fill_from_cone F cF (fun w v => by
    have zero : twiceRadius 0=0 := Subtype.ext (by norm_num [twiceRadius])
    change (if (0:ℝ)≤1/2 then g (diskRay (twiceRadius 0,w)) else _) =
      (if (0:ℝ)≤1/2 then g (diskRay (twiceRadius 0,v)) else _)
    rw [if_pos (by norm_num),if_pos (by norm_num),zero]
    exact congrArg g ((diskRay_fiber _ _).mpr ⟨rfl,.inl rfl⟩))
  refine ⟨⟨f,cf,?_,?_⟩⟩
  · intro r w hr
    rw [acts]
    by_cases le : r.val≤1/2
    · exact (if_pos le).trans (seam (r,w) (le_antisymm le hr))
    · exact if_neg le
  · intro z hz q hit
    obtain ⟨p,rfl⟩ := diskRay_onto z
    rw [diskRay_norm] at hz
    rw [acts,show F p=core p from if_pos hz] at hit
    exact far _ q hit

theorem CollaredExteriorFilling.boundary {P : TubeChart} (f : CollaredExteriorFilling P) (w : Angle) :
    f.map (boundaryPoint w)=track P 2 w := by
  rw [←diskRay_one w,f.outer 1 w (by norm_num)]; norm_num

theorem CollaredExteriorFilling.proper {P : TubeChart} (f : CollaredExteriorFilling P)
    (ep : IsOpenEmbedding P) (z : RoundDisk) (hz : ‖z.val‖<1) : f.map z∉tubeClosed P := by
  obtain ⟨⟨r,w⟩,rfl⟩ := diskRay_onto z
  rw [diskRay_norm] at hz
  by_cases small : r.val≤1/2
  · rintro ⟨q,hq,hit⟩
    have far := f.inner _ ((diskRay_norm (r,w)).trans_le small) q hit.symm
    linarith [mem_closedBall_zero_iff.mp hq.1]
  · rw [f.outer r w (le_of_not_ge small)]
    change ¬P ((6-4*r.val,0),w)∈tubeClosed P
    rw [closed_iff P ep,axis_norm (by linarith [r.property.2])]
    linarith

theorem CollaredExteriorFilling.unique_on_collar {P : TubeChart} (f : CollaredExteriorFilling P)
    (ep : IsOpenEmbedding P) (r : Time) (w : Angle) (hr : 1/2<r.val)
    (z : RoundDisk) (hit : f.map z=f.map (diskRay (r,w))) : z=diskRay (r,w) := by
  rw [f.outer r w hr.le] at hit
  by_cases small : ‖z.val‖≤1/2
  · have far := f.inner z small ((6-4*r.val,0),w) hit
    rw [axis_norm (by linarith [r.property.2])] at far
    linarith
  · obtain ⟨⟨s,v⟩,rfl⟩ := diskRay_onto z
    rw [diskRay_norm] at small
    rw [f.outer s v (le_of_not_ge small)] at hit
    have coords := ep.injective hit
    have x : 6-4*s.val=6-4*r.val := congrArg (fun q : Plane × Angle => q.1.1) coords
    have angle : v=w := congrArg Prod.snd coords
    exact congrArg diskRay (Prod.ext (Subtype.ext (by linarith)) angle)

noncomputable def DehnBoundaryCondition (f : RoundDisk → Space) : Prop :=
  ∃ U : Set RoundDisk, IsOpen U ∧ range boundaryPoint ⊆ U ∧
    IsEmbedding (fun z : U => f z.val) ∧ f ⁻¹' (f '' U)=U

theorem CollaredExteriorFilling.dehn_boundary {P : TubeChart} (f : CollaredExteriorFilling P)
    (ep : IsOpenEmbedding P) : DehnBoundaryCondition f.map := by
  let U : Set RoundDisk := {z | 3/4 < ‖z.val‖}
  let K : Set RoundDisk := {z | 2/3 ≤ ‖z.val‖}
  have single (z : RoundDisk) (h : 1/2<‖z.val‖) (v : RoundDisk) (hit : f.map v=f.map z) :
      v=z := by
    obtain ⟨⟨r,w⟩,rfl⟩ := diskRay_onto z
    rw [diskRay_norm] at h
    exact f.unique_on_collar ep r w h v hit
  have closedK : IsClosed K := isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp closedK.isCompact
  have embK : IsEmbedding (fun z : K => f.map z.val) := by
    refine ((f.cont.comp continuous_subtype_val).isClosedEmbedding ?_).isEmbedding
    intro x y eq
    exact Subtype.ext (single y.val (lt_of_lt_of_le (by norm_num) y.property) x.val eq)
  have sub : U⊆K := fun z hz => le_trans (by norm_num : (2:ℝ)/3 ≤ 3/4) (le_of_lt hz)
  have inc : IsEmbedding (Set.inclusion sub) := IsEmbedding.inclusion sub
  refine ⟨U,isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val),?_,embK.comp inc,?_⟩
  · rintro _ ⟨w,rfl⟩
    change 3/4 < ‖w.val‖
    rw [mem_sphere_zero_iff_norm.mp w.property]; norm_num
  · ext z; constructor
    · rintro ⟨v,hv,eq⟩
      have h : z=v := single v (lt_trans (by norm_num : (1:ℝ)/2 < 3/4) hv) z eq.symm
      exact h ▸ hv
    · intro hz; exact ⟨z,hz,rfl⟩

noncomputable def CollaredDehnLemma : Prop := ∀ (P : TubeChart), IsOpenEmbedding P →
  ∀ f : RoundDisk → Space, Continuous f → (∀ w, f (boundaryPoint w)=track P 2 w) →
    (∀ z, ‖z.val‖<1 → f z∉tubeClosed P) → DehnBoundaryCondition f →
      ∃ c : ExteriorDiskProduct P, IsOpenMap c.chart

theorem relative_dehn_of_collared (dehn : CollaredDehnLemma) : RelativeDehnLemma := by
  intro P ep fill
  obtain ⟨f⟩ := collar_exterior_filling ep fill
  exact dehn P ep f.map f.cont f.boundary (f.proper ep) (f.dehn_boundary ep)

theorem collared_dehn_iff_relative : CollaredDehnLemma ↔ RelativeDehnLemma := by
  refine ⟨relative_dehn_of_collared,?_⟩
  intro dehn P ep f cf bd proper _
  refine dehn P ep ⟨f,cf,bd,fun z hit => ?_⟩
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp z.property) with lt|eq
  · exact proper z lt (tubeInterior_sub P hit)
  · let w : Angle := ⟨z.val,mem_sphere_zero_iff_norm.mpr eq⟩
    have rim : z=boundaryPoint w := Subtype.ext rfl
    rw [rim,bd] at hit
    change P ((2,0),w)∈tubeInterior P at hit
    rw [interior_iff P ep,axis_norm (by norm_num : (0:ℝ)≤2)] at hit
    exact lt_irrefl _ hit

theorem b07_of_collared_dehn (disks : TubedSpanningDiskSupply) (dehn : CollaredDehnLemma) :
    B07SpanSupply :=
  b07_of_tubed_spanning_disks disks (tame_longitude_of_relative_dehn (relative_dehn_of_collared dehn))

theorem manuscript_of_collared_dehn (disks : TubedSpanningDiskSupply) (dehn : CollaredDehnLemma) :
    Manuscript.ManuscriptClaim := manuscript_of_B07 (b07_of_collared_dehn disks dehn)

end
end TrexagonTransfer.BandAnnulus

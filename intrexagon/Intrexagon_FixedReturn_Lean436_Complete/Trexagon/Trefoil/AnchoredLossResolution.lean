import TrexagonCompat
import Trefoil.AnchoredSecantSelection
import Trefoil.IsolatedGoodPlane

namespace Trefoil.OneHole.Extraction
open Set Metric Filter Tangle
open scoped Topology
noncomputable section
open private coordinate_pair from RestoreTransverseSite
open private independent_three height_edge from GoodPlaneExtraction
open private install_cuts from Trefoil.SimultaneousCuts

private theorem good_secant_event {K : AnalyticKnot} {a l r L R b : ℝ} (G : GoodCut K)
    (al : a<l) (lr : l<r) (rL : r<L) (short : R<a+1)
    (ga : G.normal (K.curve a)=G.level) (gl : G.normal (K.curve l)=G.level)
    (gr : G.normal (K.curve r)=G.level) (hb : b∈secantEvents K a l r L R) :
    G.normal (K.curve b)=G.level ∧ LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a] := by
  obtain ⟨bound,v,hv,w,hw,cross⟩ := hb
  have h := congrArg G.normal cross
  rw [height_edge,height_edge,ga,gl,gr] at h
  have prod : w*(G.normal (K.curve b)-G.level)=0 := by linear_combination -h
  have gb := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left hw.1.ne')
  have rt := rL.trans_le bound.1
  have ba := curve_distinct_short K (al.trans (lr.trans rt)) (bound.2.trans_lt short)
  have rl := curve_distinct_short K lr (by linarith [bound.1,bound.2])
  have la := curve_distinct_short K al (by linarith [bound.1,bound.2])
  have ra := curve_distinct_short K (al.trans lr) (by linarith [bound.1,bound.2])
  have ind := G.noThree l r a gl gr ga rl la.symm ra.symm
  obtain ⟨_,N,_,_,nr,na⟩ := coordinate_pair ind
  have eq : K.curve a-K.curve l=v • (K.curve r-K.curve l)-w • (K.curve b-K.curve a) := by
    calc _= v • (K.curve r-K.curve l)-w • (K.curve b-K.curve a)
           + (edge (K.curve a) (K.curve b) w-edge (K.curve l) (K.curve r) v) := by unfold edge; module
         _=_ := by rw [cross,sub_self,add_zero]
  have val := congrArg N eq
  rw [map_sub (f:=N) (v • _) _,map_smul,map_smul,nr,na,smul_zero,zero_sub,smul_eq_mul] at val
  have nn : N (K.curve b-K.curve a)≠0 := by intro z; simp [z] at val
  refine ⟨gb,independent_three (G.transverse b gb) (by rw [map_sub,gr,gl,sub_self]) (by rw [map_sub,gb,ga,sub_self]) ?_⟩
  apply linearIndependent_fin2.mpr
  change K.curve b-K.curve a≠0 ∧ ∀ c : ℝ, c • (K.curve b-K.curve a)≠K.curve r-K.curve l
  refine ⟨sub_ne_zero.mpr ba,?_⟩
  intro c eq
  have z := congrArg N eq
  rw [map_smul,nr,smul_eq_mul] at z
  have cc := (mul_eq_zero.mp z).resolve_right nn
  exact (sub_ne_zero.mpr rl) (by simpa [cc] using! eq.symm)

theorem localized_loss_on_good_plane (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve))
    {a t i ε : ℝ} {E : Event K} (loc : LocalizedLoss K a t i ε E)
    (pos : 0<ε) (site : i∈physicalSites K a t) (single : ∀ j∈physicalSites K a t, j=i)
    (good : GoodPlaneAnchor K a) (ruling : ContactRuling K a t) :
    ∃ F : Event K, LocalizedLoss K a t i ε F ∧ F.L=E.L ∧ F.R=E.R ∧
      ∃ G : GoodCut K, G.normal (K.curve F.a)=G.level ∧
        G.normal (K.curve (F.D.cut i).1)=G.level ∧ G.normal (K.curve (F.D.cut i).2)=G.level ∧
        G.normal (K.curve F.b)=G.level := by
  classical
  have anchor : E.a=a := loc.anchor
  have ha : a∈Ico (0:ℝ) 1 := anchor ▸ E.anchor
  have aL : a<E.L := anchor ▸ E.times.1
  have Ra : E.R<a+1 := anchor ▸ E.times.2.2.2.2.2
  have ai := site.1.1
  have iL := (E.D.order i loc.active.1).2.2.1.trans (E.D.order i loc.active.1).2.2.2
  obtain ⟨lo,Lt,tR,hi⟩ := loc.bracket
  have LR := Lt.trans tR
  have lhs := loc.before E.L ⟨le_rfl,Lt⟩
  have rhs := loc.after E.R ⟨tR,le_rfl⟩
  obtain ⟨d,dp,left⟩ := local_cut_protected K ha ai iL (LR.trans Ra) lhs.1 isOpen_ball (mem_ball_self pos)
  obtain ⟨e,ep,right⟩ := local_cut_protected K ha ai (iL.trans LR) Ra rhs.1 isOpen_ball (mem_ball_self pos)
  let δ := min d e
  have dp' : 0<δ := lt_min dp ep
  let forbidden : Set ℝ := {E.L,t,E.R}
  have forbidden_bound (s : ℝ) (hs : s∈forbidden) : s∈Icc E.L E.R := by
    rcases hs with h|h|h
    · rw [show s=E.L from h]; exact ⟨le_rfl,LR.le⟩
    · exact (show s=t from h) ▸ ⟨Lt.le,tR.le⟩
    · rw [show s=E.R from h]; exact ⟨LR.le,le_rfl⟩
  obtain ⟨l,hl,r,hr,G,ga,gl,gr,miss⟩ := good.choose_secant K (nonplanar_of_knotted K knotted)
    (max_lt ai (sub_lt_self _ dp')) (lt_min iL (lt_add_of_pos_right _ dp')) (toFinite forbidden)
    (fun s hs => curve_distinct_short K (aL.trans_le (forbidden_bound s hs).1) ((forbidden_bound s hs).2.trans_lt Ra))
  have al := (le_max_left ..).trans_lt hl.1
  have rL := hr.2.trans_le (min_le_left ..)
  have lRoom : l∈ball i δ := by rw [Real.ball_eq_Ioo]; exact ⟨(le_max_right ..).trans_lt hl.1,hl.2.trans (lt_add_of_pos_right _ dp')⟩
  have rRoom : r∈ball i δ := by rw [Real.ball_eq_Ioo]; exact ⟨(sub_lt_self _ dp').trans hr.1,hr.2.trans_le (min_le_right ..)⟩
  have dl := left l (ball_subset_ball (min_le_left ..) lRoom) r (ball_subset_ball (min_le_left ..) rRoom) (hl.2.trans hr.1)
  have dr := right l (ball_subset_ball (min_le_right ..) lRoom) r (ball_subset_ball (min_le_right ..) rRoom) (hl.2.trans hr.1)
  let sites : Finset ℝ := {i}
  let cut (_ : ℝ) := (l,r)
  let room (j : ℝ) := ball (K.curve j) ε
  have only {j : ℝ} (hj : j∈sites) : j=i := Finset.mem_singleton.mp hj
  have apart : (sites : Set ℝ).PairwiseDisjoint room := by simp [sites]
  have locality : ∀ j∈sites, cutArc K (cut j)⊆room j ∧ cutEdge K (cut j)⊆room j := by
    intro j hj; obtain rfl := only hj; exact ⟨dl.1,dl.2.1⟩
  have data (b : ℝ) (h : b∈secantEvents K a l r E.L E.R) := good_secant_event G al (hl.2.trans hr.1) rL Ra ga gl gr h
  have off {b : ℝ} (h : b∈secantEvents K a l r E.L E.R) : b∉forbidden := fun inB => miss b inB (data b h).1
  have regular {b : ℝ} (h : b∈secantEvents K a l r E.L E.R) : ¬contact K a b := by
    rcases lt_trichotomy b t with lt|eq|gt
    · exact (loc.before b ⟨h.1.1,lt⟩).1
    · exact False.elim (off h (eq ▸ (show t∈forbidden by simp [forbidden])))
    · exact (loc.after b ⟨gt,h.1.2⟩).1
  let D : ResolvedSweep K a E.L E.R := {
    sites := sites, cut := cut, room := room, openRoom := fun _ => isOpen_ball, apart := apart
    order := fun j hj => only hj ▸ ⟨al,hl.2,hr.1,rL⟩
    localArc := fun j hj => (locality j hj).1, localEdge := fun j hj => (locality j hj).2
    clear := fun _ _ => dr.2.2.2.2
    left := install_cuts K sites cut room apart (fun _ _ => ⟨al.le,rL.le⟩) locality (fun j hj => only hj ▸ dl.2.2.1)
    right := install_cuts K sites cut room apart (fun _ _ => ⟨al.le,(rL.trans LR).le⟩) locality (fun j hj => only hj ▸ dr.2.2.1)
    finiteEvents := fun _ _ => (finite_plane_hits K (nonplanar_of_knotted K knotted) G.normal
      (fun z => G.transverse a ga (by rw [z]; rfl)) G.level E.L E.R).subset (fun b h => ⟨h.1,(data b h).1⟩)
    separateTimes := by simp [sites]
    originalRegularAtEvents := fun _ _ _ => regular
    interiorTimes := by
      intro j hj b h
      exact ⟨lt_of_le_of_ne h.1.1 (fun eq => off h (eq ▸ (show E.L∈forbidden by simp [forbidden]))),
        lt_of_le_of_ne h.1.2 (fun eq => off h (eq ▸ (show E.R∈forbidden by simp [forbidden])))⟩
    transverse := fun _ _ b h => (data b h).2
    retained := by
      intro s hs x hx w hw eq
      have hit : contact K a s := ⟨x,hx,w,hw,eq⟩
      rcases lt_trichotomy s t with lt|rfl|gt
      · exact False.elim ((loc.before s ⟨hs.1,lt⟩).1 hit)
      · have xi := single x ⟨hx,w,hw,eq⟩
        exact ⟨i,by simp [sites],by rw [xi]; exact ⟨hl.2,hr.1⟩⟩
      · exact False.elim ((loc.after s ⟨gt,hs.2⟩).1 hit) }
  have fans (b) (hb : b∈Icc E.L E.R) := ruling.fans b ⟨aL.trans_le hb.1,hb.2.trans_lt Ra⟩
  have interior : D.events⊆Ioo E.L E.R := by
    rintro b hb; obtain ⟨j,jm,event⟩ := mem_iUnion₂.mp hb; exact D.interiorTimes j jm event
  obtain ⟨b,ev,P,Q,LP,Pb,bQ,QR,iso,yes,no⟩ := first_ordinary_loss LR D.family D.events_finite interior
    (fun b hb reg => D.regular_motion ha Ra hb (fans b hb).some reg)
    (D.left.symm.trans lhs.2) (fun h => rhs.2 (D.right.trans h))
  let F : Event K := ⟨a,E.L,E.R,b,P,Q,D,ha,⟨aL,LP,Pb,bQ,QR,Ra⟩,ev,iso,yes,no,
    D.punctured_motion ha Ra ev (fans b (Ioo_subset_Icc_self (interior ev))).some⟩
  obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp ev
  have sec : b∈secantEvents K a l r E.L E.R := h
  refine ⟨F,⟨rfl,loc.bracket,⟨fun eq => off sec (by rw [show b=t from eq]; simp [forbidden]),regular sec⟩,
    loc.before,loc.after,fun _ => Subset.rfl,?_,⟨Finset.mem_singleton_self i,sec⟩⟩,rfl,rfl,G,ga,gl,gr,(data b sec).1⟩
  intro k
  change k∈sites ↔ k∈physicalSites K a t
  exact ⟨fun hk => only hk ▸ site,fun hk => single k hk ▸ Finset.mem_singleton_self i⟩

theorem single_site_excludes_loss_at_good_anchor (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve))
    (noHex : ¬HasTrefoilHexagon K) {a t i : ℝ} (span : t<a+1)
    (site : i∈physicalSites K a t) (single : ∀ j∈physicalSites K a t, j=i)
    (exposed : Exposed K a) (ruling : ContactRuling K a t)
    (good : GoodPlaneAnchor K a) (moving : EndpointHeight K a t) : ExcludesLoss K a t i := by
  obtain ⟨ε,pos,no⟩ := isolated_loss_has_no_good_plane K noHex span site single exposed ruling moving
  refine ⟨ε,pos,?_⟩
  intro E loc
  obtain ⟨F,hF,_,_,cut⟩ := localized_loss_on_good_plane K knotted loc pos site single good ruling
  exact no F hF cut

end
end Trefoil.OneHole.Extraction

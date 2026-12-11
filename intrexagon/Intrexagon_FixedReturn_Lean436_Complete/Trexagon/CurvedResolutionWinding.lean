import TrexagonCompat
import LocalMeridianCrossing

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology
noncomputable section

theorem curved_resolution_winding (A E L R B F P n : Space)
    (ind : LinearIndependent ℝ ![n,B-P,R-P]) {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1) (cut : P=edge L R v) (ret : P=edge A B w)
    (G : Space →L[ℝ] ℝ) (gA : G A=G P) (gL : G L=G P) (gB : G B=G P) (gR : G R=G P)
    (ge : G E≠G P) (gf : G F≠G P) (al : A≠L) {h : ℝ} (hh : h∈Ioc (0:ℝ) 1)
    (capClear : Disjoint (seg A E ∪ seg E L ∪ Tangle.cornerArc P A L h '' Icc (-1:ℝ) 1)
      (trimmedDisk P B R h))
    (pierce : SingleDiskPiercing (seg A E ∪ seg E L ∪ Tangle.cornerArc P A L h '' Icc (-1:ℝ) 1)
      (seg B F ∪ seg R F ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1)
      (triangleDisk B R F) A E) :
    UnitMeridianWinding (seg A E ∪ seg E L ∪ Tangle.cornerArc P A L h '' Icc (-1:ℝ) 1)
      (seg B F ∪ seg R F ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1) := by
  let arc := Tangle.cornerArc P A L h '' Icc (-1:ℝ) 1
  let loop := seg A E ∪ seg E L ∪ arc
  let rim := seg B F ∪ seg R F ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1
  let tent := triangleDisk B R F
  let cap := trimmedDisk P B R h
  have bounds : h∈Icc (0:ℝ) 1 := ⟨hh.1.le,hh.2⟩
  obtain ⟨H,_,_,_,disk,border,D,dr,df,hinge⟩ :=
    flatten_boundary_with_formula A L R B F P n ind hv hw cut ret G gB gR gf bounds
  obtain ⟨f,M,height,zero,ray⟩ := square_meridian P B R n ind bounds
  let m := f.comp (⟨H 1,(H 1).continuous⟩ : C(Space,Space))
  have mz : m ⁻¹' {0}=rim := by
    change H 1 ⁻¹' (f ⁻¹' {0})=_
    rw [zero,←border,Set.preimage_image_eq _ (H 1).injective]
  have mr : m ⁻¹' closedRay=tent ∪ cap := by
    change H 1 ⁻¹' (f ⁻¹' closedRay)=_
    rw [ray,←disk,Set.preimage_image_eq _ (H 1).injective]
  obtain ⟨k,hk,single,apart,_⟩ := pierce
  let p : C(ℝ,Space) := ⟨edge A E,by unfold edge; fun_prop⟩
  have ae : p 0=A := by simp [p,edge]
  have ee : p 1=E := by simp [p,edge]
  have inLoop (s) (hs : s∈Icc (0:ℝ) 1) : p s∈loop :=
    Or.inl (Or.inl ⟨⟨s,hs⟩,rfl⟩)
  have both : p k∈loop ∩ tent := by change edge A E k ∈ loop ∩ tent; rw [single]; rfl
  have rayLoop (x) (hx : x∈loop) : m x∈closedRay ↔ x=p k := by
    change x∈m ⁻¹' closedRay ↔ _
    rw [mr]; constructor
    · rintro (t|c)
      · have mem : x∈({edge A E k} : Set Space) := by rw [←single]; exact ⟨hx,t⟩
        exact mem
      · exact False.elim (Set.disjoint_left.mp capClear hx c)
    · rintro rfl; exact Or.inl both.2
  have gp (s) : G (p s)=G P+s*(G E-G P) := by
    change G (edge A E s)=_; simp [edge,gA]; ring
  have inj : Function.Injective p := by
    intro s t eq
    have e := congrArg G eq; rw [gp,gp] at e
    have z : (s-t)*(G E-G P)=0 := by linear_combination e
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ge))
  have gk : G (p k)≠G P := by rw [gp]; intro e; exact (mul_ne_zero hk.1.ne' (sub_ne_zero.mpr ge)) (by linarith)
  let back := (segmentPath E L).trans (cornerPath P A L hh.2).symm
  let q : Path (p 1) (p 0) := back.cast ee ae
  have qr : range q=seg E L ∪ arc := by
    change range back=_
    dsimp only [back]; rw [Path.trans_range,Path.symm_range,cornerPath_range]; rfl
  have miss : p k∉range q := by
    rw [qr]; rintro (⟨s,eq⟩|⟨x,_,eq⟩)
    · change edge E L s=p k at eq
      have e := congrArg G eq; rw [gp,show G (edge E L s)=(1-(s:ℝ))*G E+s*G L by simp [edge],gL] at e
      have z : (1-(s:ℝ)-k)*(G E-G P)=0 := by linear_combination e
      have sk : (s:ℝ)=1-k := by linarith [sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ge))]
      have diff : (1-k) • (L-A)=0 := by
        change edge E L s=edge A E k at eq
        rw [sk] at eq
        calc
          _ = edge E L (1-k)-edge A E k := by dsimp [edge]; module
          _ = 0 := sub_eq_zero.mpr eq
      exact al ((sub_eq_zero.mp ((smul_eq_zero.mp diff).resolve_left (sub_pos.mpr hk.2).ne')).symm)
    · apply gk
      rw [←eq]; simp [Tangle.cornerArc,gA,gL]
  have kp : m (p k)∈closedRay := (rayLoop _ both.1).mpr rfl
  have kn : m (p k)≠0 := fun e => Set.disjoint_left.mp apart both.1 (by change p k∈rim; rw [←mz]; exact e)
  have positive : 0<(m (p k)).re := lt_of_le_of_ne kp.2 (fun e => kn (Complex.ext e.symm kp.1))
  obtain ⟨⟨u,t⟩,eq⟩ := both.2
  change edge (edge B R u) F t=p k at eq
  have tpos : 0<(t:ℝ) := by
    apply lt_of_le_of_ne t.property.1
    intro bad
    apply gk
    rw [←eq]; simp [edge,←bad,gB,gR]; ring
  have depth : 0<D (p k-B) := by
    rw [←eq,meridian_height_affine,meridian_height_affine,sub_self,map_zero,dr,df]
    simpa using! tpos
  let V := B+R-P-F
  let slope := M (E-P)-M (A-P)+(D (E-B)-D (A-B))*M V
  let val (s : ℝ) := M (p s-P)+D (p s-B)*M V
  have expand (s) : val s-val k=(s-k)*slope := by
    change M (edge A E s-P)+D (edge A E s-B)*M V-(M (edge A E k-P)+D (edge A E k-B)*M V)=_
    simp only [meridian_height_affine,slope]; ring
  have formula (s : ℝ) (pos : 0<D (p s-B)) : (m (p s)).im=val s := by
    change (f (H 1 (p s))).im=_
    rw [height,hinge,max_eq_right pos.le,show p s+D (p s-B) • (B+R-P-F)-P=(p s-P)+D (p s-B) • V by dsimp only [V]; abel]
    simp [val]
  have atK : val k=0 := (formula k depth).symm.trans kp.1
  have near : ∀ᶠ s in 𝓝 k, 0<D (p s-B) :=
    (D.continuous.comp (p.continuous.sub continuous_const)).continuousAt.eventually (lt_mem_nhds depth)
  have same : p '' Icc (0:ℝ) 1 ∪ range q=loop := by
    have segEq : p '' Icc (0:ℝ) 1=seg A E := by
      ext z; constructor
      · rintro ⟨s,hs,rfl⟩; exact ⟨⟨s,hs⟩,rfl⟩
      · rintro ⟨s,rfl⟩; exact ⟨s,s.property,rfl⟩
    rw [segEq,qr]; exact (union_assoc _ _ _).symm
  change UnitMeridianWinding loop rim
  rw [←same]
  apply winding_of_local_crossing p q m rim mz hk positive
  · intro s hs; rw [rayLoop _ (inLoop s hs)]; exact inj.eq_iff
  · intro t hit; exact miss ((rayLoop _ (by have mem := mem_range_self (f:=q) t; rw [qr] at mem; exact mem.elim (fun a => Or.inl (Or.inr a)) Or.inr)).mp hit ▸ mem_range_self t)
  · refine ⟨slope,?_⟩
    filter_upwards [near] with s pos
    rw [formula s pos]; simpa [atK] using! expand s

end
end Trefoil.OneHole.Extraction

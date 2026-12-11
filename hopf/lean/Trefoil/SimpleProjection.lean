import TrexagonCompat
import Trefoil.AnalyticDirection
import Trefoil.FiberFrame
import Trefoil.ShortcutCap

namespace Trefoil.Planar
open Set
open Cap (I D xpos)
noncomputable def leftTime (s : ℝ) := (s+1)/4
noncomputable def rightTime (s : ℝ) := 1-leftTime s
private noncomputable def param : D → ℝ := Sum.elim (fun u => leftTime u) (fun u => rightTime u)
private theorem continuous_param : Continuous param := Continuous.sumElim (by unfold leftTime;fun_prop) (by unfold rightTime leftTime;fun_prop)
private def pos : D → ℝ := xpos
private theorem continuous_pos : Continuous pos := continuous_subtype_val.sumElim continuous_subtype_val
private theorem val_bounds (u : I) : 0≤leftTime u ∧ leftTime u≤1/2 := by
  dsimp [leftTime];constructor <;> linarith [u.property.1,u.property.2]
private theorem par_bounds (u : D) : param u ∈ Icc (0:ℝ) 1 := by
  cases u with
  | inl s => have h := val_bounds s;exact ⟨h.1,by change leftTime s≤1;linarith [h.2]⟩
  | inr s => have h := val_bounds s;change 0≤1-leftTime s ∧ 1-leftTime s≤1;constructor <;> linarith [h.1,h.2]
private theorem fold_time (u : D) : 1-4*|param u-1/2|=pos u := by
  cases u with
  | inl s =>
    change 1-4*|leftTime s-1/2|=s.val
    rw [abs_of_nonpos (sub_nonpos.mpr (val_bounds s).2)];dsimp [leftTime];ring
  | inr s =>
    change 1-4*|(1-leftTime s)-1/2|=s.val
    rw [abs_of_nonneg (by linarith [(val_bounds s).2])];dsimp [leftTime];ring
private theorem cover_time {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : ∃ u : D,param u=t := by
  by_cases h : t≤1/2
  · refine ⟨.inl ⟨4*t-1,⟨by linarith [ht.1],by linarith⟩⟩,?_⟩;change (4*t-1+1)/4=t;ring
  · refine ⟨.inr ⟨4*(1-t)-1,⟨by linarith [ht.2],by linarith⟩⟩,?_⟩;change 1-(4*(1-t)-1+1)/4=t;ring

private theorem fold_equal (K : AnalyticKnot) {t s : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1)
    (eq : K.curve t=K.curve s) : 1-4*|t-1/2|=1-4*|s-1/2| := by
  let rep (x : ℝ) := if x=1 then 0 else x
  have mem {x : ℝ} (h : x∈Icc (0:ℝ) 1) : rep x ∈ Ico (0:ℝ) 1 := by
    by_cases z : x=1
    · simp [rep,z]
    · simpa [rep,z] using! And.intro h.1 (lt_of_le_of_ne h.2 z)
  have cv (x : ℝ) : K.curve (rep x)=K.curve x := by
    by_cases h : x=1
    · subst x;simpa [rep] using! (K.periodic 0).symm
    · simp [rep,h]
  have hv (x : ℝ) : |rep x-1/2|=|x-1/2| := by by_cases h : x=1 <;> simp [rep,h] <;> norm_num
  have e := K.embedded (mem ht) (mem hs) ((cv t).trans (eq.trans (cv s).symm))
  rw [←hv t,←hv s,e]

theorem simple_projection_unknot (K : AnalyticKnot)
    (faithful : ∀ s t, side (K.curve s)=side (K.curve t) → K.curve s=K.curve t) :
    IsUnknot (range K.curve) := by
  let f (s : ℝ) := side (K.curve (leftTime s))-side (K.curve (rightTime s))
  have A : AnalyticOnNhd ℝ f univ := by
    intro s _
    have l : AnalyticAt ℝ leftTime s := (analyticAt_id.add analyticAt_const).div analyticAt_const (by norm_num : (4:ℝ)≠0)
    have r : AnalyticAt ℝ rightTime s := analyticAt_const.sub l
    exact ((side.analyticAt _).comp ((K.analytic _ trivial).comp l)).sub
      ((side.analyticAt _).comp ((K.analytic _ trivial).comp r))
  have apart (s : ℝ) (hs : s∈Ioo (-1:ℝ) 1) : f s≠0 := by
    intro zero
    have eq := faithful _ _ (sub_eq_zero.mp zero)
    have lo : 0<leftTime s := by dsimp [leftTime];linarith [hs.1]
    have hi : leftTime s<1/2 := by dsimp [leftTime];linarith [hs.2]
    have e := K.embedded (show leftTime s∈Ico (0:ℝ) 1 from ⟨lo.le,by linarith⟩)
      (show rightTime s∈Ico (0:ℝ) 1 from ⟨by dsimp [rightTime];linarith,by dsimp [rightTime];linarith⟩) eq
    dsimp [rightTime] at e;linarith
  obtain ⟨m,nz,sep⟩ := separating_multiplier A apart
  have CK : Continuous K.curve := continuous_iff_continuousAt.mpr fun s => (K.analytic s trivial).continuousAt
  let S : C(D,Space) := ⟨fun u => K.curve (param u),CK.comp continuous_param⟩
  have R : range S=range K.curve := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u,rfl⟩;exact ⟨param u,rfl⟩
    rintro _ ⟨t,rfl⟩
    obtain ⟨v,hv,e⟩ := K.periodic.exists_mem_Ico zero_lt_one t 0
    obtain ⟨u,h⟩ := cover_time (show v∈Icc (0:ℝ) 1 from ⟨hv.1,by linarith [hv.2]⟩)
    exact ⟨u,by change K.curve (param u)=_;rw [h];exact e.symm⟩
  let P : C(D,Diagram.Plane) := ⟨fun u => (S u 1,S u 2),
    ((EuclideanSpace.proj 1).continuous.comp S.continuous).prodMk ((EuclideanSpace.proj 2).continuous.comp S.continuous)⟩
  let shift : C(D,ℝ) := ⟨fun u => pos u-S u 0,continuous_pos.sub ((EuclideanSpace.proj 0).continuous.comp S.continuous)⟩
  obtain ⟨B,values⟩ := Cap.descend P shift (by
    intro u v h
    have eq : S u=S v := faithful _ _ (by
      apply Complex.ext
      · simpa only [side_re] using! congrArg Prod.fst h
      · simpa only [side_im] using! congrArg Prod.snd h)
    have p := fold_equal K (par_bounds u) (par_bounds v) eq
    rw [fold_time,fold_time] at p
    change pos u-S u 0=pos v-S v 0;rw [eq,p])
  let T (u : D) := pack (pos u) (side (S u))
  have H : AmbientIsotopic (range K.curve) (range T) := by
    rw [←R]
    have iso := height_shear B (range S)
    rw [←range_comp] at iso
    convert! iso using 2
    funext u
    change pack (pos u) _=pack (S u 0+B (P u)) _
    rw [values];change _=pack (S u 0+(pos u-S u 0)) _;rw [show S u 0+(pos u-S u 0)=pos u by ring]
  let z : C(D,ℂ) := ⟨fun u => m (pos u)*side (S u),(m.continuous.comp continuous_pos).mul (side.continuous.comp S.continuous)⟩
  have H2 := frame_motion m nz (range T)
  rw [←range_comp] at H2
  have cap := Cap.graph_cap (⟨fun u => (z u).re,Complex.continuous_re.comp z.continuous⟩)
    (⟨fun u => (z u).im,Complex.continuous_im.comp z.continuous⟩) (by
      intro s ends
      have E : S (.inl s)=S (.inr s) := by
        change K.curve ((s.val+1)/4)=K.curve (1-(s.val+1)/4)
        rcases ends with l|r
        · rw [l];norm_num;simpa using! (K.periodic 0).symm
        · rw [r];norm_num
      have Z : z (.inl s)=z (.inr s) := congrArg (fun x => m s.val*side x) E
      exact ⟨congrArg Complex.re Z,congrArg Complex.im Z⟩) (by
      intro s l r eq
      apply sep s ⟨l,r⟩
      change (m s.val*(side (S (.inl s))-side (S (.inr s)))).re=0
      rw [mul_sub,Complex.sub_re];exact sub_eq_zero.mpr eq)
  apply H.trans (H2.trans _)
  change IsUnknot (range (fun u => pack ((T u) 0) (m ((T u) 0)*side (T u))))
  simpa only [T,pack_zero,side_pack] using! cap
end Trefoil.Planar

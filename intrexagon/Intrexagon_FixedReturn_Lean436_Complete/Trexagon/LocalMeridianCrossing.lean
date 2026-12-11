import TrexagonCompat
import WindingGeometry

namespace Trefoil.OneHole.Extraction
open Filter Set
open scoped Topology
noncomputable section

private noncomputable def part (f : C(ℝ,Space)) (a b : ℝ) : Path (f a) (f b) where
  toFun s := f ((1-(s:ℝ))*a+s*b)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private theorem part_range (f : C(ℝ,Space)) {a b : ℝ} (lt : a<b) :
    range (part f a b)=f '' Icc a b := by
  ext x; constructor
  · rintro ⟨s,rfl⟩
    refine ⟨_,⟨?_,?_⟩,rfl⟩
    · nlinarith only [mul_nonneg s.property.1 (sub_nonneg.mpr lt.le)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr lt.le)]
  · rintro ⟨u,hu,rfl⟩
    have pos := sub_pos.mpr lt
    let t := (u-a)/(b-a)
    refine ⟨⟨t,div_nonneg (sub_nonneg.mpr hu.1) pos.le,(div_le_one pos).mpr (by linarith [hu.2])⟩,?_⟩
    change f ((1-t)*a+t*b)=f u
    congr 1
    have e : t*(b-a)=u-a := div_mul_cancel₀ _ pos.ne'
    linarith only [e,show (1-t)*a+t*b=a+t*(b-a) by ring]

theorem winding_of_local_crossing (p : C(ℝ,Space)) (q : Path (p 1) (p 0))
    (F : C(Space,ℂ)) (rim : Set Space) (zero : F ⁻¹' {0}=rim)
    {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (positive : 0<(F (p k)).re)
    (unique : ∀ s∈Icc (0:ℝ) 1, F (p s)∈closedRay ↔ s=k)
    (rest : ∀ t, F (q t)∉closedRay)
    (affine : ∃ d : ℝ, ∀ᶠ s in 𝓝 k, (F (p s)).im=(s-k)*d) :
    UnitMeridianWinding (p '' Icc (0:ℝ) 1 ∪ range q) rim := by
  obtain ⟨d,loc⟩ := affine
  have cr : Continuous (fun s => (F (p s)).re) := Complex.continuous_re.comp (F.continuous.comp p.continuous)
  have nb := (loc.and (cr.continuousAt.eventually (lt_mem_nhds positive))).and (isOpen_Ioo.mem_nhds hk)
  obtain ⟨u,v,kuv,vals⟩ := nb.exists_Ioo_subset
  let l := (u+k)/2
  let r := (v+k)/2
  have lk : l<k := by dsimp [l]; linarith [kuv.1]
  have kr : k<r := by dsimp [r]; linarith [kuv.2]
  have ul : u<l := by dsimp [l]; linarith [kuv.1]
  have rv : r<v := by dsimp [r]; linarith [kuv.2]
  have lc := vals (show l∈Ioo u v from ⟨ul,lk.trans kuv.2⟩)
  have rc := vals (show r∈Ioo u v from ⟨kuv.1.trans kr,rv⟩)
  have dn : d≠0 := by
    intro e
    have z := lc.1.1; rw [e,mul_zero] at z
    exact lk.ne ((unique l ⟨lc.2.1.le,lc.2.2.le⟩).mp ⟨z,lc.1.2.le⟩)
  let back := ((part p r 1).trans q).trans (part p 0 l)
  have backRange : range back=(p '' Icc r 1 ∪ range q) ∪ p '' Icc 0 l := by
    dsimp only [back]; rw [Path.trans_range,Path.trans_range,part_range p rc.2.2,part_range p lc.2.1]
  have whole : range (part p l r) ∪ range back=p '' Icc (0:ℝ) 1 ∪ range q := by
    rw [part_range p (lk.trans kr),backRange]
    have eq : p '' Icc (0:ℝ) 1=(p '' Icc 0 l ∪ p '' Icc l r) ∪ p '' Icc r 1 := by
      rw [←image_union,←image_union,Icc_union_Icc_eq_Icc lc.2.1.le (lk.trans kr).le,
        Icc_union_Icc_eq_Icc (lc.2.1.trans (lk.trans kr)).le rc.2.2.le]
    rw [eq]; ext; simp only [mem_union]; tauto
  rw [←whole]
  apply winding_of_two_slits (part p l r) back F rim zero
  · intro t
    obtain ⟨s,hs,e⟩ := (part_range p (lk.trans kr)) ▸ mem_range_self (f:=part p l r) t
    left; rw [←e]; exact (vals ⟨ul.trans_le hs.1,hs.2.trans_lt rv⟩).1.2
  · intro t
    have outside : F (back t)∉closedRay := by
      rcases (backRange ▸ mem_range_self (f:=back) t) with (⟨s,hs,e⟩|⟨s,e⟩)|⟨s,hs,e⟩
      · rw [←e]; exact fun m => (kr.trans_le hs.1).ne' ((unique s ⟨rc.2.1.le.trans hs.1,hs.2⟩).mp m)
      · rw [←e]; exact rest _
      · rw [←e]; exact fun m => (hs.2.trans_lt lk).ne ((unique s ⟨hs.1,hs.2.trans lc.2.2.le⟩).mp m)
    by_cases z : (F (back t)).im=0
    · left; rw [Complex.neg_re,neg_pos]; exact lt_of_not_ge (fun nn => outside ⟨z,nn⟩)
    · right; simpa using! z
  · rw [lc.1.1,rc.1.1]
    have eq : ((l-k)*d)*((r-k)*d)=((l-k)*(r-k))*d^2 := by ring
    rw [eq]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr lk) (sub_pos.mpr kr)) (sq_pos_of_ne_zero dn)

end
end Trefoil.OneHole.Extraction

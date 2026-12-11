import TrexagonCompat
import InscribedTrefoilWithHole

namespace Trefoil.OneHole
open Set Diagram
noncomputable section

open private compactRef sites_finite double_height xyz from InscribedTrefoilWithHole

theorem isotopic_of_torus_height (m : Bool) (h : C(torusTrefoil m,ℝ))
    (order : ∀ x y : torusTrefoil m, planar x.val=planar y.val →
        x.val 2 < y.val 2 → h x < h y) :
    AmbientIsotopic (range (fun x : torusTrefoil m => liftPoint (planar x.val) (h x))) (torusTrefoil m) := by
  classical
  let X := torusTrefoil m
  let p : C(X,Plane) := ⟨fun x => planar x.val, ((show Continuous planar by unfold planar; fun_prop).comp continuous_subtype_val)⟩
  let z : C(X,ℝ) := ⟨fun x => x.val 2, (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).continuous.comp continuous_subtype_val⟩
  let sites := (sites_finite m).toFinset
  have unique (x y : X) (eq : p x=p y) (off : p x∉sites) : x=y := by
    by_contra ne
    exact off ((sites_finite m).mem_toFinset.mpr ⟨x,y,rfl,eq.symm,ne⟩)
  have cross (b : (sites:Set Plane)) : ∃ i j, h i < h j ∧ z i<z j ∧ ∀ u, p u=b.val → u=i ∨ u=j := by
    have bad := (sites_finite m).mem_toFinset.mp b.property
    obtain ⟨x,y,hx,hy,ne⟩ := bad
    have different : x.val 2 ≠ y.val 2 := fun e => ne (Subtype.ext (xyz (hx.trans hy.symm) e))
    have build (i j : X) (hi : p i=b.val) (hj : p j=b.val) (less : i.val 2<j.val 2) :
        ∃ i j, h i < h j ∧ z i<z j ∧ ∀ u, p u=b.val → u=i ∨ u=j := by
      have hb := (sites_finite m).mem_toFinset.mp b.property
      have zi := double_height hb i hi
      have zj := double_height hb j hj
      have low : i.val 2 = -1 := by rcases zi with e|e <;> rcases zj with g|g <;> linarith
      have high : j.val 2 = 1 := by rcases zi with e|e <;> rcases zj with g|g <;> linarith
      refine ⟨i,j,order i j (hi.trans hj.symm) less,less,?_⟩
      intro u hu
      rcases double_height hb u hu with e|e
      · exact Or.inl (Subtype.ext (xyz (hu.trans hi.symm) (e.trans low.symm)))
      · exact Or.inr (Subtype.ext (xyz (hu.trans hj.symm) (e.trans high.symm)))
    rcases lt_or_gt_of_ne different with h|h
    · exact build x y hx hy h
    · exact build y x hy hx h
  have ref : range (fun x : X => liftPoint (p x) (z x)) = torusTrefoil m := by
    have e (x : X) : liftPoint (p x) (z x)=x.val := by ext i; fin_cases i <;> rfl
    ext y; constructor
    · rintro ⟨x,rfl⟩
      change liftPoint (p x) (z x) ∈ torusTrefoil m
      rw [e x]
      exact x.property
    · intro hy; exact ⟨⟨y,hy⟩,e _⟩
  change AmbientIsotopic (range (fun x : X => liftPoint (p x) (h x))) (torusTrefoil m)
  have fin := lift_same_diagram p h z sites unique cross
  rw [ref] at fin
  exact fin

end
end Trefoil.OneHole

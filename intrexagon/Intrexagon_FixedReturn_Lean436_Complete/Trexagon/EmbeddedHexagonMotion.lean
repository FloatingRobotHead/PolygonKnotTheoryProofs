import TrexagonCompat
import ResolvedHexagon
import Trefoil.Stability

namespace Trefoil
open Set Filter
open scoped Topology NNReal
noncomputable section

private noncomputable def weight (i : Fin 6) (s : ℝ) : ℝ :=
  (1-s)*(if i=5 then 1 else 0)+s*(if i+1=5 then 1 else 0)

private theorem ratio_bound {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (f g : X → ℝ) (cf : Continuous f) (cg : Continuous g) (pos : ∀ x, 0<g x) :
    ∃ C : ℝ≥0, ∀ x, f x ≤ C*g x := by
  obtain ⟨a,_,greatest⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (univ : Set X).Nonempty)
    (cf.div cg (fun x => (pos x).ne')).continuousOn
  refine ⟨Real.toNNReal (f a/g a),fun x => ?_⟩
  apply (div_le_iff₀ (pos x)).mp
  exact (greatest (mem_univ x)).trans (Real.le_coe_toNNReal _)

private noncomputable def canon (i : Fin 6) (s : Time) : Fin 6 × Ico (0:ℝ) 1 :=
  if h : (s:ℝ)<1 then (i,⟨s,s.property.1,h⟩) else (i+1,⟨0,by constructor <;> norm_num⟩)

private theorem canon_eq (v : Fin 6 → Space) (i : Fin 6) (s : Time) :
    polygonMap v (canon i s)=edge (v i) (v (i+1)) s := by
  unfold canon; split_ifs with h
  · rfl
  · rw [le_antisymm s.property.2 (le_of_not_gt h)]; simp [polygonMap,edge]

private theorem vertex_ne (v : Fin 6 → Space) (emb : Function.Injective (polygonMap v)) (i : Fin 6) :
    v i ≠ v (i+1) := by
  intro eq
  let z : Ico (0:ℝ) 1 := ⟨0,by constructor <;> norm_num⟩
  have e : polygonMap v (i,z)=polygonMap v (i+1,z) := by simpa [z,polygonMap,edge] using! eq
  have bad := congrArg Prod.fst (emb e); change i=i+1 at bad
  revert bad; fin_cases i <;> decide

private theorem corner_bound (v : Fin 6 → Space) (emb : Function.Injective (polygonMap v)) (i : Fin 6) :
    ∃ C : ℝ≥0, ∀ s t : Time, |weight i s-weight (i+1) t| ≤
      C*dist (edge (v i) (v (i+1)) s) (edge (v (i+1)) (v (i+1+1)) t) := by
  let U := v i-v (i+1)
  let V := v (i+1+1)-v (i+1)
  let a : ℝ := (if i=5 then 1 else 0)-(if i+1=5 then 1 else 0)
  let b : ℝ := (if i+1+1=5 then 1 else 0)-(if i+1=5 then 1 else 0)
  let f (w : Time) := |(w:ℝ)*a-(1-(w:ℝ))*b|
  let g (w : Time) := ‖(w:ℝ) • U-(1-(w:ℝ)) • V‖
  have pos (w : Time) : 0<g w := by
    apply norm_pos_iff.mpr
    intro e
    by_cases wz : (w:ℝ)=0
    · exact (vertex_ne v emb (i+1)) (sub_eq_zero.mp (by simpa [wz,V] using! e))
    · have wt : 1-(w:ℝ)<1 := by linarith [lt_of_le_of_ne w.property.1 (Ne.symm wz)]
      let z : Ico (0:ℝ) 1 := ⟨1-(w:ℝ),sub_nonneg.mpr w.property.2,wt⟩
      have eq : polygonMap v (i,z)=polygonMap v (i+1,z) := by
        apply sub_eq_zero.mp
        calc
          _ = (w:ℝ) • U-(1-(w:ℝ)) • V := by dsimp [polygonMap,z,edge,U,V]; module
          _ = 0 := e
      have bad := congrArg Prod.fst (emb eq); change i=i+1 at bad
      revert bad; fin_cases i <;> decide
  obtain ⟨C,bound⟩ := ratio_bound f g (by dsimp [f]; fun_prop) (by dsimp [g]; fun_prop) pos
  refine ⟨C,fun s t => ?_⟩
  let u := 1-(s:ℝ)
  let z := (t:ℝ)
  have hu : 0≤u := sub_nonneg.mpr s.property.2
  have hz : 0≤z := t.property.1
  have num : weight i s-weight (i+1) t=u*a-z*b := by dsimp [weight,u,z,a,b]; ring
  have den : edge (v i) (v (i+1)) s-edge (v (i+1)) (v (i+1+1)) t=u • U-z • V := by
    dsimp [edge,u,z,U,V]; module
  rw [num,dist_eq_norm,den]
  by_cases n : u+z=0
  · have u0 : u=0 := by linarith
    have z0 : z=0 := by linarith
    simp [u0,z0]
  have p := lt_of_le_of_ne (add_nonneg hu hz) (Ne.symm n)
  let w : Time := ⟨u/(u+z),div_nonneg hu p.le,(div_le_one p).mpr (by linarith)⟩
  have d1 : (u+z)*(w:ℝ)=u := by change (u+z)*(u/(u+z))=u; field_simp
  have d2 : (u+z)*(1-(w:ℝ))=z := by rw [mul_sub,mul_one,d1]; ring
  have sc : (u+z) • ((w:ℝ) • U-(1-(w:ℝ)) • V)=u • U-z • V := by rw [smul_sub,smul_smul,smul_smul,d1,d2]
  have sr : (u+z)*((w:ℝ)*a-(1-(w:ℝ))*b)=u*a-z*b := by rw [mul_sub,←mul_assoc,d1,←mul_assoc,d2]
  rw [←sr,←sc,abs_mul,norm_smul,Real.norm_eq_abs,abs_of_pos p,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bound w) p.le

private theorem pair_bound (v : Fin 6 → Space) (emb : Function.Injective (polygonMap v)) (i j : Fin 6) :
    ∃ C : ℝ≥0, ∀ s t : Time, |weight i s-weight j t| ≤
      C*dist (edge (v i) (v (i+1)) s) (edge (v j) (v (j+1)) t) := by
  by_cases eq : i=j
  · subst j
    let d : ℝ := (if i+1=5 then 1 else 0)-(if i=5 then 1 else 0)
    have nz := norm_pos_iff.mpr (sub_ne_zero.mpr (vertex_ne v emb i).symm)
    refine ⟨⟨|d|/‖v (i+1)-v i‖,div_nonneg (abs_nonneg _) nz.le⟩,fun s t => ?_⟩
    have num : weight i s-weight i t=((s:ℝ)-(t:ℝ))*d := by dsimp [weight,d]; ring
    have den : edge (v i) (v (i+1)) s-edge (v i) (v (i+1)) t=((s:ℝ)-(t:ℝ)) • (v (i+1)-v i) := by dsimp [edge]; module
    rw [num,dist_eq_norm,den,abs_mul,norm_smul,Real.norm_eq_abs]
    change _≤(|d|/‖v (i+1)-v i‖)*_
    apply le_of_eq; field_simp <;> ring
  by_cases ij : i+1=j
  · subst j; exact corner_bound v emb i
  by_cases ji : j+1=i
  · subst i; obtain ⟨C,h⟩ := corner_bound v emb j
    exact ⟨C,fun s t => by rw [abs_sub_comm,dist_comm]; exact h t s⟩
  let f (p : Time × Time) := |weight i p.1-weight j p.2|
  let g (p : Time × Time) := dist (edge (v i) (v (i+1)) p.1) (edge (v j) (v (j+1)) p.2)
  have pos (p : Time × Time) : 0<g p := by
    apply dist_pos.mpr; intro meet
    have e := congrArg Prod.fst (emb ((canon_eq v i _).trans (meet.trans (canon_eq v j _).symm)))
    simp only [canon] at e
    split_ifs at e <;> simp only at e <;> first | exact eq e | exact ij e | exact ji e.symm | exact eq (add_right_cancel e)
  obtain ⟨C,h⟩ := ratio_bound f g (by dsimp [f,weight]; fun_prop) (by dsimp [g,edge]; fun_prop) pos
  exact ⟨C,fun s t => h (s,t)⟩

private theorem sixth_vertex_weight (v : Fin 6 → Space) (emb : Function.Injective (polygonMap v)) :
    ∃ (C : ℝ≥0) (f : Space → ℝ), LipschitzWith C f ∧
      ∀ (i : Fin 6) (s : Ico (0:ℝ) 1), f (polygonMap v (i,s))=weight i s := by
  classical
  let P := polygonMap v
  let u (x : Space) := if hx : x∈range P then weight hx.choose.1 hx.choose.2 else 0
  have exactAt (q : Fin 6 × Ico (0:ℝ) 1) : u (P q)=weight q.1 q.2 := by
    have h := mem_range_self (f:=P) q
    dsimp only [u]; rw [dif_pos h,emb h.choose_spec]
  choose c hc using pair_bound v emb
  let C : ℝ≥0 := Finset.univ.sup (fun ij : Fin 6 × Fin 6 => c ij.1 ij.2)
  have lip : LipschitzOnWith C u (range P) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨⟨i,s⟩,rfl⟩ _ ⟨⟨j,t⟩,rfl⟩
    rw [exactAt,exactAt,Real.dist_eq]
    apply (hc i j ⟨s,s.property.1,s.property.2.le⟩ ⟨t,t.property.1,t.property.2.le⟩).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.le_sup (f:=fun ij : Fin 6 × Fin 6 => c ij.1 ij.2) (Finset.mem_univ (i,j)))) dist_nonneg
  obtain ⟨f,lf,agree⟩ := lip.extend_real
  exact ⟨C,f,lf,fun i s => (agree (mem_range_self (f:=P) (i,s))).symm.trans (exactAt _)⟩

theorem embedded_hexagon_stable (v : Fin 6 → Space) (emb : Function.Injective (polygonMap v)) :
    ∀ᶠ w in 𝓝 v, Function.Injective (polygonMap w) ∧
      AmbientIsotopic (range (polygonMap v)) (range (polygonMap w)) := by
  apply hexagon_stability_of_weights v emb
  intro a
  let k := a-5
  let u (i : Fin 6) := v (i+k)
  have rotated (i : Fin 6) (s : Ico (0:ℝ) 1) :
      polygonMap u (i,s)=polygonMap v (i+k,s) := by simp [polygonMap,u,add_right_comm]
  have e : Function.Injective (polygonMap u) := by
    rintro ⟨i,s⟩ ⟨j,t⟩ eq
    rw [rotated,rotated] at eq
    obtain ⟨ij,st⟩ := Prod.mk.inj (emb eq)
    exact Prod.ext (add_right_cancel ij) st
  obtain ⟨C,f,lip,vals⟩ := sixth_vertex_weight u e
  refine ⟨C,f,lip,fun i s => ?_⟩
  have h := vals (i-k) s
  rw [rotated,sub_add_cancel] at h
  have first : i-k=5 ↔ a=i := by dsimp [k]; fin_cases i <;> fin_cases a <;> decide
  have second : i-k+1=5 ↔ a=i+1 := by dsimp [k]; fin_cases i <;> fin_cases a <;> decide
  simpa only [weight,Interpolation.indicator,first,second] using! h

theorem embedded_hexagon_path (v : Time → Fin 6 → Space) (cv : Continuous v)
    (emb : ∀ t, Function.Injective (polygonMap (v t))) :
    AmbientIsotopic (range (polygonMap (v 0))) (range (polygonMap (v 1))) := by
  let P (t : Time) := range (polygonMap (v t))
  let S := {t : Time | AmbientIsotopic (P 0) (P t)}
  have near (t : Time) : ∀ᶠ s in 𝓝 t, AmbientIsotopic (P t) (P s) :=
    (cv.continuousAt.eventually (embedded_hexagon_stable _ (emb t))).mono (fun _ h => h.2)
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr (fun t yes => (near t).mono (fun _ h => yes.trans h))
  have hc : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr (fun t no => (near t).mono (fun _ h yes => no (yes.trans h.symm)))
  have all := (show IsClopen S from ⟨isOpen_compl_iff.mp hc,ho⟩).eq_univ
    (show S.Nonempty from ⟨0,AmbientIsotopic.refl _⟩)
  exact (show (1:Time)∈S by rw [all]; trivial)

theorem move_sixth_vertex (v : Fin 6 → Space) (emb : Function.Injective (polygonMap v)) :
    ∀ᶠ y in 𝓝 (v 5), AmbientIsotopic (range (polygonMap v))
      (range (polygonMap (Function.update v 5 y))) := by
  obtain ⟨C,f,lip,vals⟩ := sixth_vertex_weight v emb
  have near : ∀ᶠ y in 𝓝 (v 5), C*‖y-v 5‖₊<1 :=
    (show Continuous (fun y : Space => C*‖y-v 5‖₊) by fun_prop).continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [near] with y small
  let d (x : Space) := f x • (y-v 5)
  have ld : LipschitzWith (C*‖y-v 5‖₊) d := by
    apply LipschitzWith.of_dist_le_mul
    intro x z; simp only [d,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,NNReal.coe_mul,coe_nnnorm]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (lip.dist_le_mul x z) (norm_nonneg _)
  have eq (q : Fin 6 × Ico (0:ℝ) 1) : polygonMap v q+d (polygonMap v q)=polygonMap (Function.update v 5 y) q := by
    obtain ⟨i,s⟩ := q
    have vertex (j : Fin 6) : Function.update v 5 y j=v j+((if j=5 then 1 else 0):ℝ) • (y-v 5) := by
      by_cases e : j=5
      · subst j; simp
      · simp [Function.update_of_ne e,e]
    dsimp only [d]; rw [vals]
    simp only [polygonMap,edge,vertex,weight]; module
  have image : (fun x => x+d x) '' range (polygonMap v)=range (polygonMap (Function.update v 5 y)) := by
    rw [←range_comp]; exact congrArg range (funext eq)
  rw [←image]; exact small_displacement small ld _

end
end Trefoil

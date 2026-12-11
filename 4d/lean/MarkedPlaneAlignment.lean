import KnotRemanence.DescendingCrossingNeighborhoods
import KnotRemanence.DescendingGraphComparison
namespace KnotRemanence.MarkedPlane
open Set Filter Topology
noncomputable section

private def gate (a b x : ℝ) := min 1 (max 0 (3 * ((x-b)/(a-b)) - 1))

private theorem gate_one {a b : ℝ} (h : a ≠ b) :
    ∀ᶠ x in 𝓝 a, gate a b x = 1 := by
  have hc : Continuous (fun x : ℝ => 3*((x-b)/(a-b))-1) := by fun_prop
  have ha : 1 < 3*((a-b)/(a-b))-1 := by rw [div_self (sub_ne_zero.mpr h)]; norm_num
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ha)] with x hx
  exact min_eq_left ((le_of_lt hx).trans (le_max_right _ _))

private theorem gate_zero {a b : ℝ} :
    ∀ᶠ x in 𝓝 b, gate a b x = 0 := by
  have hc : Continuous (fun x : ℝ => 3*((x-b)/(a-b))-1) := by fun_prop
  have hb : 3*((b-b)/(a-b))-1 < 0 := by simp
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hb)] with x hx
  simp only [gate,max_eq_left (le_of_lt hx),min_eq_right zero_le_one]

/-- Interpolate independently prescribed translations with constant germs at all knots. -/
theorem interpolate {J : Type*} [Fintype J] (t v : J → ℝ) (ht : Function.Injective t) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ i, ∀ᶠ x in 𝓝 (t i), f x = v i := by
  classical
  let basis (j : J) (x : ℝ) := ∏ k ∈ Finset.univ.erase j, gate (t j) (t k) x
  let f (x : ℝ) := ∑ j, v j * basis j x
  refine ⟨f,by dsimp [f,basis,gate]; fun_prop,?_⟩
  intro i
  have one : ∀ᶠ x in 𝓝 (t i), basis i x = 1 := by
    have all := (Finset.eventually_all (I := Finset.univ.erase i)).mpr
      (fun j hj => gate_one (ht.ne (Finset.ne_of_mem_erase hj).symm))
    filter_upwards [all] with x hx
    exact Finset.prod_eq_one hx
  have zero (j : J) (h : j ≠ i) : ∀ᶠ x in 𝓝 (t i), basis j x = 0 := by
    filter_upwards [gate_zero (a := t j) (b := t i)] with x hx
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩) hx
  have all := (Finset.eventually_all (I := Finset.univ.erase i)).mpr
    (fun j hj => zero j (Finset.ne_of_mem_erase hj))
  filter_upwards [one,all] with x hx hzero
  unfold f
  rw [Finset.sum_eq_single i]
  · simp [hx]
  · intro b hb hbi
    rw [hzero b (Finset.mem_erase.mpr ⟨hbi,hb⟩),mul_zero]
  · simp

private def xShear (f : ℝ → ℝ) (hf : Continuous f) : AmbientIsotopy ProjectionPlane where
  homeomorph t := {
    toFun p := (p.1 + (t:ℝ)*f p.2,p.2)
    invFun p := (p.1 - (t:ℝ)*f p.2,p.2)
    left_inv := by intro p; simp
    right_inv := by intro p; simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  continuous := by change Continuous (fun w : unitInterval × ProjectionPlane => (w.2.1 + (w.1:ℝ)*f w.2.2,w.2.2)); fun_prop
  continuous_symm := by change Continuous (fun w : unitInterval × ProjectionPlane => (w.2.1 - (w.1:ℝ)*f w.2.2,w.2.2)); fun_prop
  start := by ext p <;> simp

private def yShear (f : ℝ → ℝ) (hf : Continuous f) : AmbientIsotopy ProjectionPlane where
  homeomorph t := {
    toFun p := (p.1,p.2 + (t:ℝ)*f p.1)
    invFun p := (p.1,p.2 - (t:ℝ)*f p.1)
    left_inv := by intro p; simp
    right_inv := by intro p; simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  continuous := by change Continuous (fun w : unitInterval × ProjectionPlane => (w.2.1,w.2.2 + (w.1:ℝ)*f w.2.1)); fun_prop
  continuous_symm := by change Continuous (fun w : unitInterval × ProjectionPlane => (w.2.1,w.2.2 - (w.1:ℝ)*f w.2.1)); fun_prop
  start := by ext p <;> simp


private def projection (c : ℝ) (p : ProjectionPlane) := p.1+c*p.2

private theorem separating {J : Type*} [Finite J] (P Q : J → ProjectionPlane)
    (hp : Function.Injective P) (hq : Function.Injective Q) :
    ∃ c : ℝ, Function.Injective (projection c ∘ P) ∧ Function.Injective (projection c ∘ Q) := by
  let bad (F : J → ProjectionPlane) (i : J × J) := ((F i.2).1-(F i.1).1)/((F i.1).2-(F i.2).2)
  obtain ⟨c,h⟩ := ((Set.finite_range (bad P)).union (Set.finite_range (bad Q))).exists_notMem
  have inj (F : J → ProjectionPlane) (hf : Function.Injective F) (avoid : c ∉ range (bad F)) :
      Function.Injective (projection c ∘ F) := by
    intro i j h
    change (F i).1+c*(F i).2=(F j).1+c*(F j).2 at h
    by_cases same : (F i).2=(F j).2
    · rw [same] at h
      exact hf (Prod.ext (add_right_cancel h) same)
    · exfalso
      apply avoid
      exact ⟨(i,j),(div_eq_iff (sub_ne_zero.mpr same)).mpr (by linarith only [h, mul_sub c (F i).2 (F j).2])⟩
  exact ⟨c,inj P hp (fun h' => h (Or.inl h')),inj Q hq (fun h' => h (Or.inr h'))⟩

private theorem normalize {J : Type*} [Fintype J] (P : J → ProjectionPlane) (c : ℝ)
    (sep : Function.Injective (projection c ∘ P)) (u : J → ℝ) (hu : Function.Injective u) :
    ∃ H : AmbientIsotopy ProjectionPlane, ∀ i, ∀ᶠ d : ProjectionPlane in 𝓝 0,
      H.homeomorph 1 (P i + d) = (u i+projection c d,u i+d.2) := by
  let x := projection c ∘ P
  obtain ⟨f,hf,first⟩ := interpolate x (fun i => u i - (P i).2) sep
  obtain ⟨g,hg,second⟩ := interpolate u (fun i => u i - x i) hu
  refine ⟨((xShear (fun y => c*y) (by fun_prop)).trans (yShear f hf)).trans (xShear g hg),?_⟩
  intro i
  have hx : Tendsto (fun d : ProjectionPlane => projection c (P i+d)) (𝓝 0) (𝓝 (x i)) := by
    have h : Continuous (fun d : ProjectionPlane => projection c (P i+d)) := by unfold projection; fun_prop
    simpa [x] using (h.continuousAt (x := 0)).tendsto
  have hy : Tendsto (fun d : ProjectionPlane => u i+d.2) (𝓝 0) (𝓝 (u i)) := by
    have hd : Continuous (fun d : ProjectionPlane => u i+d.2) := by fun_prop
    simpa only [Prod.snd_zero,add_zero] using (hd.continuousAt (x := 0)).tendsto
  filter_upwards [hx.eventually (first i),hy.eventually (second i)] with d h1 h2
  change f (projection c (P i+d)) = u i - (P i).2 at h1
  change g (u i+d.2) = u i - x i at h2
  have he : (P i + d).2 + 1*f (projection c (P i+d)) = u i+d.2 := by rw [h1]; change (P i).2+d.2+1*(u i-(P i).2)=_; ring
  let v := P i+d
  change (v.1+1*(c*v.2)+1*g (v.2+1*f (v.1+1*(c*v.2))),v.2+1*f (v.1+1*(c*v.2)))=_
  simp only [one_mul] at *
  change (projection c v+g (v.2+f (projection c v)),v.2+f (projection c v))=_
  change v.2+f (projection c v)=_ at he
  rw [he,h2]
  congr 1
  change projection c (P i+d)+(u i-x i)=_
  dsimp [x,projection]; ring

/-- One ambient isotopy of the whole plane matches a finite labelled collection
of crossing centers. In a neighborhood of each center the endpoint map is the
exact translation from the first drawing to the second. -/
theorem align_marked_germs {J : Type*} [Finite J] (P Q : J → ProjectionPlane)
    (hp : Function.Injective P) (hq : Function.Injective Q) :
    ∃ H : AmbientIsotopy ProjectionPlane, ∀ i, ∀ᶠ d : ProjectionPlane in 𝓝 0,
      H.homeomorph 1 (P i+d) = Q i+d := by
  classical
  let _ := Fintype.ofFinite J
  obtain ⟨c,px,qx⟩ := separating P Q hp hq
  let u := projection c ∘ P
  obtain ⟨F,hF⟩ := normalize P c px u px
  obtain ⟨G,hG⟩ := normalize Q c qx u px
  refine ⟨F.trans G.symm,fun i => ?_⟩
  filter_upwards [hF i,hG i] with d h k
  change (G.homeomorph 1).symm (F.homeomorph 1 (P i+d)) = _
  rw [h,← k,Homeomorph.symm_apply_apply]

/-- A single global plane motion relocates all marked singular centers of two
complete curves simultaneously and preserves the translated germ of each
incident branch in its own parameter. -/
theorem align_paired_crossing_centers {J A B : Type*} [Finite J]
    (P : PlanarPairedCurve A) (Q : PlanarPairedCurve B) (ι : J ↪ A) (κ : J ↪ B) :
    ∃ H : AmbientIsotopy ProjectionPlane, ∀ i,
      H.homeomorph 1 (P.curve (P.endpoints (ι i,false))) = Q.curve (Q.endpoints (κ i,false)) ∧
      ∀ e : Bool, ∀ᶠ t : ℝ in 𝓝 (P.endpoints (ι i,e)),
        H.homeomorph 1 (P.curve t) = Q.curve (Q.endpoints (κ i,e)) +
          (P.curve t-P.curve (P.endpoints (ι i,e))) := by
  let F (i : J) := P.curve (P.endpoints (ι i,false))
  let G (i : J) := Q.curve (Q.endpoints (κ i,false))
  obtain ⟨H,hh⟩ := align_marked_germs F G (P.crossing_points_injective.comp ι.injective)
    (Q.crossing_points_injective.comp κ.injective)
  refine ⟨H,fun i => ⟨?_,fun e => ?_⟩⟩
  · simpa using (hh i).self_of_nhds
  · have eqP : P.curve (P.endpoints (ι i,e)) = F i := by cases e <;> first | rfl | exact (P.paired _).symm
    have eqQ : Q.curve (Q.endpoints (κ i,e)) = G i := by cases e <;> first | rfl | exact (Q.paired _).symm
    have hc : Continuous (fun t => P.curve t - F i) := P.continuous.sub continuous_const
    have tend : Tendsto (fun t => P.curve t - F i) (𝓝 (P.endpoints (ι i,e))) (𝓝 0) := by
      simpa only [eqP,sub_self] using (hc.continuousAt (x := P.endpoints (ι i,e))).tendsto
    filter_upwards [tend.eventually (hh i)] with t ht
    simp only [eqP,eqQ]
    convert ht using 2
    change P.curve t = F i + (P.curve t-F i)
    abel

end
end KnotRemanence.MarkedPlane

#print axioms KnotRemanence.MarkedPlane.align_marked_germs
#print axioms KnotRemanence.MarkedPlane.align_paired_crossing_centers

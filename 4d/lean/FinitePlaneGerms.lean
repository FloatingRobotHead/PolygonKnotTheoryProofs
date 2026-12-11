import LocalizedPlaneGerms
namespace KnotRemanence.MarkedPlane
open Set Filter Metric Topology
noncomputable section

/-- The endpoint map agrees with the given germ and the motion fixes every
point outside the prescribed neighborhood at every time. -/
def SupportedGerm (p : ProjectionPlane) (u : Set ProjectionPlane) (F : ProjectionPlane → ProjectionPlane) : Prop :=
  ∃ H : AmbientIsotopy ProjectionPlane, (∀ᶠ x in 𝓝 p, H.homeomorph 1 x = F x) ∧
    ∀ t x, x ∉ u → H.homeomorph t x = x

theorem SupportedGerm.comp {p : ProjectionPlane} {u : Set ProjectionPlane}
    {f g : ProjectionPlane → ProjectionPlane} (hf : SupportedGerm p u f) (hg : SupportedGerm p u g)
    (fix : f p = p) (cont : ContinuousAt f p) : SupportedGerm p u (g ∘ f) := by
  obtain ⟨H,h,ho⟩ := hf
  obtain ⟨G,k,ko⟩ := hg
  have tend : Tendsto f (𝓝 p) (𝓝 p) := by simpa only [fix] using cont.tendsto
  refine ⟨H.trans G,?_,?_⟩
  · filter_upwards [h,tend.eventually k] with x hx hy
    exact (congrArg (G.homeomorph 1) hx).trans hy
  · intro t x hx
    exact (congrArg (G.homeomorph t) (ho t x hx)).trans (ko t x hx)

def affineAt (p : ProjectionPlane) (T : ProjectionPlane →L[ℝ] ProjectionPlane) (x : ProjectionPlane) :=
  p + T (x-p)

theorem affineAt_deriv (p : ProjectionPlane) (T : ProjectionPlane →L[ℝ] ProjectionPlane) (x : ProjectionPlane) :
    HasStrictFDerivAt (affineAt p T) T x := by
  unfold affineAt
  have h := (T.hasStrictFDerivAt (x := x-p)).comp x ((hasStrictFDerivAt_id (𝕜 := ℝ) x).sub_const p)
  simpa only [id_eq,ContinuousLinearMap.comp_id] using h.const_add p

/-- Local realizability of a linear germ is closed under composition and
contains the entire operator-norm ball of radius one about the identity. -/
theorem affineAt_generators (p : ProjectionPlane) {u : Set ProjectionPlane} (hu : u ∈ 𝓝 p) :
    (∀ T : ProjectionPlane →L[ℝ] ProjectionPlane, ‖T - ContinuousLinearMap.id ℝ ProjectionPlane‖ < 1 →
      SupportedGerm p u (affineAt p T)) ∧
    (∀ A B : ProjectionPlane →L[ℝ] ProjectionPlane, SupportedGerm p u (affineAt p A) →
      SupportedGerm p u (affineAt p B) → SupportedGerm p u (affineAt p (B.comp A))) := by
  refine ⟨fun T ht => extend_small_germ _ _ (by simp [affineAt]) (affineAt_deriv _ _ _) ht hu,?_⟩
  intro A B a b
  have w := a.comp b (by simp [affineAt]) (affineAt_deriv p A p).continuousAt
  unfold affineAt
  simpa only [Function.comp_def,affineAt,add_sub_cancel_left,ContinuousLinearMap.comp_apply] using w

theorem extend_from_linear_germ (F : ProjectionPlane → ProjectionPlane) (p : ProjectionPlane)
    (fix : F p = p) (T : ProjectionPlane ≃L[ℝ] ProjectionPlane) (der : HasStrictFDerivAt F T.toContinuousLinearMap p)
    {u : Set ProjectionPlane} (hu : u ∈ 𝓝 p) (lin : SupportedGerm p u (affineAt p T.toContinuousLinearMap)) :
    SupportedGerm p u F := by
  let g := fun x => p + T.symm (F x - p)
  have gd : HasStrictFDerivAt g (ContinuousLinearMap.id ℝ ProjectionPlane) p := by
    unfold g
    have h := ((T.symm.toContinuousLinearMap.hasStrictFDerivAt (x := (fun x => F x - p) p)).comp (f := fun x => F x - p) p
      (der.sub_const p)).const_add p
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext; intro x
    exact T.symm_apply_apply x
  have gfix : g p = p := by simp [g,fix]
  have gs := extend_small_germ g p gfix gd (by simp) hu
  have h := SupportedGerm.comp gs lin gfix gd.continuousAt
  simpa [g,affineAt,Function.comp_def] using h

/-- Simultaneously extend any finite family of locally realizable chart germs
fixing distinct centers. No compatibility or global disjointness of the
original chart domains is required. -/
theorem simultaneous_fixed_germs {J : Type*} [Finite J] (p : J → ProjectionPlane)
    (hp : Function.Injective p) (f : J → ProjectionPlane → ProjectionPlane)
    (fix : ∀ i, f i (p i) = p i)
    (ext : ∀ i (u : Set ProjectionPlane), u ∈ 𝓝 (p i) → SupportedGerm (p i) u (f i)) :
    ∃ H : AmbientIsotopy ProjectionPlane, ∀ i, ∀ᶠ x in 𝓝 (p i), H.homeomorph 1 x = f i x := by
  classical
  let _ := Fintype.ofFinite J
  obtain ⟨U,hU,sep⟩ := (finite_range p).t2_separation
  have nb i := (hU (p i)).2.mem_nhds (hU (p i)).1
  have single (i : J) := ext i _ (nb i)
  have inductionClaim (S : Finset J) : ∃ H : AmbientIsotopy ProjectionPlane, ∀ i,
      ∀ᶠ x in 𝓝 (p i), H.homeomorph 1 x = if i ∈ S then f i x else x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨AmbientIsotopy.refl _,fun i => Filter.Eventually.of_forall (fun x => by rw [ite_eq_right (Finset.notMem_empty _)]; rfl)⟩
    | @insert j S fresh ih =>
      obtain ⟨A,a⟩ := ih
      obtain ⟨B,b,bo⟩ := single j
      refine ⟨A.trans B,fun i => ?_⟩
      by_cases ij : i=j
      · subst i
        filter_upwards [a j,b] with x ha hb
        change B.homeomorph 1 (A.homeomorph 1 x) = _
        simp only [fresh,ite_false] at ha
        simpa [ha] using hb
      · have boi : ∀ᶠ y in 𝓝 (p i), B.homeomorph 1 y = y := by
          filter_upwards [nb i] with y hy
          exact bo 1 y (Set.disjoint_left.mp (sep (mem_range_self i) (mem_range_self j) (hp.ne ij)) hy)
        have ai : A.homeomorph 1 (p i) = p i := by
          have he := (a i).self_of_nhds
          split_ifs at he with h
          · exact he.trans (fix i)
          · exact he
        have tend : Tendsto (A.homeomorph 1) (𝓝 (p i)) (𝓝 (p i)) :=
          by simpa only [ai] using ((A.homeomorph 1).continuous.continuousAt (x := p i)).tendsto
        filter_upwards [a i,tend.eventually boi] with x ha hb
        change B.homeomorph 1 (A.homeomorph 1 x) = _
        simpa only [hb,Finset.mem_insert,ij,false_or] using ha
  obtain ⟨H,h⟩ := inductionClaim Finset.univ
  exact ⟨H,fun i => by simpa using h i⟩

end
end KnotRemanence.MarkedPlane
#print axioms KnotRemanence.MarkedPlane.simultaneous_fixed_germs
#print axioms KnotRemanence.MarkedPlane.extend_from_linear_germ

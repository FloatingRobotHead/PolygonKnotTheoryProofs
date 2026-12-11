import TrexagonCompat
import Trefoil.CentralPrivateSmoothing
import Trefoil.SingleSitePassage

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology

noncomputable def IsolatedPassage.window {K : AnalyticKnot} {E : Event K} {i t x y : ℝ}
    (p : IsolatedPassage E i t x y) (fan : Slide.SourceFan K E.a p.center) : CrossingWindow K :=
  let c := p.center
  let left := (x+c)/2
  let right := (c+y)/2
  have xc : x<c := p.interior.1
  have cy : c<y := p.interior.2
  have lx := (p.inSweep (left_mem_Icc.mpr (xc.trans cy).le)).1
  have yr := (p.inSweep (right_mem_Icc.mpr (xc.trans cy).le)).2
  have xl : x<left := by dsimp [left]; linarith
  have lc : left<c := by dsimp [left]; linarith
  have cr : c<right := by dsimp [right]; linarith
  have ry : right<y := by dsimp [right]; linarith
  have ev : c∈E.D.events := (p.onlyEvent _ (Ioo_subset_Icc_self p.interior)).mpr rfl
  ⟨E.a,E.L,E.R,c,left,right,E.D,E.anchor,
    ⟨E.times.1,lx.trans_lt xl,lc,cr,ry.trans_le yr,E.times.2.2.2.2.2⟩,ev,
    fun s hs => p.onlyEvent s ⟨(xl.trans hs.1).le,(hs.2.trans ry).le⟩,
    E.D.punctured_motion E.anchor E.times.2.2.2.2.2 ev fan⟩

theorem IsolatedPassage.localized_window {K : AnalyticKnot} {E : Event K} {a i j t x y ε : ℝ}
    (p : IsolatedPassage E i t x y) (fan : Slide.SourceFan K E.a p.center)
    (loc : LocalizedLoss K a t j ε E) :
    LocalizedLoss K a t i ε (p.window fan) := by
  have reg := E.D.originalRegularAtEvents i p.active p.center p.secant
  have base : E.a=a := loc.anchor
  rw [base] at reg
  exact ⟨base,loc.bracket,⟨p.distinct,reg⟩,loc.before,loc.after,loc.support,loc.sites,p.active,p.secant⟩

theorem single_site_all_steps_split (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K)
    {a t i : ℝ} (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀ j∈physicalSites K a t, j=i) (exposed : Exposed K a)
    (fans : ∀ s∈Ioo a (a+1), Nonempty (Slide.SourceFan K a s))
    (height : EndpointHeight K a t) :
    ∃ ε>0, ∀ E : Event K, LocalizedLoss K a t i ε E →
      ∀ x y, ∀ p : IsolatedPassage E i t x y,
        ∃ (F : Slide.SourceFan K E.a p.center) (C : MarkedCrossingChart (p.window F))
          (S : Space ≃ₜ Space) (ρ : ℝ), C.i=i ∧ 0<ρ ∧
          ∀ᶠ s in 𝓝 p.center,
            MapsTo S (range (C.smoothingCircle s false)) (ball 0 ρ) ∧
            MapsTo S (range (C.smoothingCircle s true)) (closedBall 0 ρ)ᶜ ∧
            (s≠p.center → bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s) =
              range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true)) := by
  have obs := fans i ⟨site.1.1,site.1.2.trans span⟩
  obtain ⟨ε,ep,applyWindow⟩ := single_site_split_nearby K knotted noHex span site single exposed (.inr obs) height
  refine ⟨ε,ep,?_⟩
  intro E loc x y p
  have center := p.inSweep (Ioo_subset_Icc_self p.interior)
  have turn : p.center∈Ioo E.a (E.a+1) :=
    ⟨E.times.1.trans_le center.1,center.2.trans_lt E.times.2.2.2.2.2⟩
  have base : E.a=a := loc.anchor
  have all : ∀ s∈Ioo E.a (E.a+1), Nonempty (Slide.SourceFan K E.a s) := base ▸ fans
  obtain ⟨F⟩ := all _ turn
  obtain ⟨C,S,ρ,ci,rp,near⟩ := applyWindow (p.window F) (p.localized_window F loc) F
  exact ⟨F,C,S,ρ,ci,rp,near⟩

end Trefoil.OneHole.Extraction

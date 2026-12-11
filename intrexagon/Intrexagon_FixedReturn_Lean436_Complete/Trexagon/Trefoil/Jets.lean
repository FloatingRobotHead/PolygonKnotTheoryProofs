import Trefoil.Normalize
import TrexagonCompat

namespace Trefoil
open Set Filter Cone
open scoped Topology

theorem scaled_analytic_jet {f : ℝ → ℝ} {p : ℝ} (af : AnalyticAt ℝ f p)
    {n : ℕ} (ord : af.order = n) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (q m : ℕ) (a : ℝ), 0 < q → m ≤ q*n →
      Tendsto (fun r : ℝ => f (p+r^q*a)/r^m) (𝓝[>] 0)
        (𝓝 (if m=q*n then a^n*c else 0)) := by
  obtain ⟨g,hg,hc,agree⟩ := af.order_eq_nat_iff.mp ord
  refine ⟨g p,hc,?_⟩
  intro q m a hq hm
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ts : Tendsto (fun r : ℝ => p+r^q*a) (𝓝[>] 0) (𝓝 p) := by
    simpa [zero_pow hq.ne'] using! (tendsto_const_nhds (x := p)).add ((hr.pow q).mul_const a)
  have rep : (fun r : ℝ => f (p+r^q*a)/r^m) =ᶠ[𝓝[>] 0]
      (fun r => r^(q*n-m)*a^n*g (p+r^q*a)) := by
    filter_upwards [ts.eventually agree,self_mem_nhdsWithin] with r h pos
    have ne : r ≠ 0 := (show 0 < r from pos).ne'
    rw [h,smul_eq_mul,add_sub_cancel_left,mul_pow,←pow_mul]
    apply (div_eq_iff (pow_ne_zero _ ne)).mpr
    have e : r^(q*n) = r^(q*n-m)*r^m := by rw [←pow_add,Nat.sub_add_cancel hm]
    rw [e]; ring
  apply Tendsto.congr' rep.symm
  have lim := ((hr.pow (q*n-m)).mul_const (a^n)).mul (hg.continuousAt.tendsto.comp ts)
  by_cases eq : m=q*n
  · simpa [eq] using! lim
  · have ne : q*n-m ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (lt_of_le_of_ne hm eq))
    simpa [eq,zero_pow ne] using! lim

theorem ordered_jet_times (p a : Fin 6 → ℝ) (q : Fin 6 → ℕ)
    (inside : ∀ i, p i ∈ Ioo 0 1) (positive : ∀ i, 0 < q i)
    (order : ∀ i j, i<j → p i < p j ∨ p i = p j ∧ q i = q j ∧ a i < a j) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, StrictMono (fun i => p i+r^(q i)*a i) ∧
      ∀ i, p i+r^(q i)*a i ∈ Ico 0 1 := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim (i : Fin 6) : Tendsto (fun r : ℝ => p i+r^(q i)*a i) (𝓝[>] 0) (𝓝 (p i)) := by
    simpa [zero_pow (positive i).ne'] using!
      (tendsto_const_nhds (x := p i)).add ((hr.pow (q i)).mul_const (a i))
  have bounds (i : Fin 6) := (lim i).eventually (isOpen_Ioo.mem_nhds (inside i))
  have pair (i j : Fin 6) : ∀ᶠ r : ℝ in 𝓝[>] 0, i<j → p i+r^(q i)*a i < p j+r^(q j)*a j := by
    by_cases ij : i<j
    · rcases order i j ij with lt | ⟨eq,e,lt⟩
      · exact ((lim i).eventually_lt (lim j) lt).mono (fun _ h _ => h)
      · filter_upwards [self_mem_nhdsWithin] with r hr _
        rw [eq,e]
        exact add_lt_add_right (mul_lt_mul_of_pos_left lt (pow_pos (show 0<r from hr) _)) _
    · exact Eventually.of_forall (fun _ h => (ij h).elim)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (pair i)),eventually_all.mpr bounds]
    with r h hb
  exact ⟨fun _ _ ij => h _ _ ij,fun i => ⟨(hb i).1.le,(hb i).2⟩⟩

theorem lateral_and_focus_limits {y z : ℝ → ℝ} {p : ℝ}
    (ay : AnalyticAt ℝ y p) (az : AnalyticAt ℝ z p)
    (ord : ay.order = 1 ∧ az.order = 2 ∨ ay.order = 2 ∧ az.order = 3) :
    (∃ b c : ℝ, b ≠ 0 ∧ c ≠ 0 ∧ ∀ a : ℝ,
      Tendsto (fun r : ℝ => y (p+r^3*a)/r^3) (𝓝[>] 0) (𝓝 (a*b)) ∧
      Tendsto (fun r : ℝ => z (p+r^3*a)/r^6) (𝓝[>] 0) (𝓝 (a^2*c))) ∨
    (∃ c : ℝ, c ≠ 0 ∧ ∀ a : ℝ,
      Tendsto (fun r : ℝ => y (p+r^2*a)/r^3) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ => z (p+r^2*a)/r^6) (𝓝[>] 0) (𝓝 (a^3*c))) := by
  rcases ord with ⟨hy,hz⟩ | ⟨hy,hz⟩
  · obtain ⟨b,hb,Y⟩ := scaled_analytic_jet ay (n := 1) hy
    obtain ⟨c,hc,Z⟩ := scaled_analytic_jet az (n := 2) hz
    exact Or.inl ⟨b,c,hb,hc,fun a => ⟨by simpa using! Y 3 3 a (by decide) (by decide),
      by simpa using! Z 3 6 a (by decide) (by decide)⟩⟩
  · obtain ⟨b,_,Y⟩ := scaled_analytic_jet ay (n := 2) hy
    obtain ⟨c,hc,Z⟩ := scaled_analytic_jet az (n := 3) hz
    exact Or.inr ⟨c,hc,fun a => ⟨by simpa using! Y 2 3 a (by decide) (by decide),
      by simpa using! Z 2 6 a (by decide) (by decide)⟩⟩

end Trefoil

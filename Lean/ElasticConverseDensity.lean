import ElasticConverseProjection

/-! Projection of test densities under maps preserving null preimages. -/
noncomputable section
namespace Elastic.Rank
open MeasureTheory Set Filter
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → ℝ}

theorem projected_nonneg_density (hm : Measurable T)
    (hac : μ.map T ≪ unitMeasure) {g : X → ℝ} (hg : Integrable g μ)
    (hg0 : ∀ x, 0 ≤ g x) :
    ∃ f : ℝ → ℝ, Integrable f unitMeasure ∧ ∀ φ : ℝ → ℝ, Measurable φ →
      (∫ x, φ (T x) * g x ∂μ) = ∫ t, φ t * f t ∂unitMeasure := by
  let w := fun x => ENNReal.ofReal (g x)
  let ν := (μ.withDensity w).map T
  have h0 : 0 ≤ᵐ[μ] g := Eventually.of_forall hg0
  have hi : IsFiniteMeasure (μ.withDensity w) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
      hg.aestronglyMeasurable h0).mpr hg)
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have : IsFiniteMeasure unitMeasure := by unfold unitMeasure; infer_instance
  have hν : ν ≪ unitMeasure :=
    ((withDensity_absolutelyContinuous μ w).map hm).trans hac
  let f := fun t => (ν.rnDeriv unitMeasure t).toReal
  have hf : Integrable f unitMeasure := by
    exact integrableOn_univ.mp
      (Measure.integrableOn_toReal_rnDeriv (μ := ν) (ν := unitMeasure) (measure_ne_top ν univ))
  refine ⟨f,hf,?_⟩
  intro φ hφ
  have hw : AEMeasurable w μ := hg.aemeasurable.ennreal_ofReal
  have hwt : ∀ᵐ x ∂μ, w x < ⊤ := Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  calc
    (∫ x, φ (T x) * g x ∂μ) = ∫ x, φ (T x) ∂μ.withDensity w := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hw hwt]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp only
      rw [smul_eq_mul,mul_comm]
      simp [w,ENNReal.toReal_ofReal (hg0 x)]
    _ = ∫ t, φ t ∂ν := (integral_map hm.aemeasurable hφ.aestronglyMeasurable).symm
    _ = ∫ t, φ t * f t ∂unitMeasure := by
      rw [← integral_toReal_rnDeriv_mul hν]
      simp only [f,mul_comm]

theorem bounded_mul_integrable {g u : X → ℝ} (hg : Integrable g μ)
    (hu : Measurable u) (hb : ∀ x, ‖u x‖ ≤ 1) :
    Integrable (fun x => u x * g x) μ := by
  apply hg.mono (hu.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

theorem projected_density (hm : Measurable T) (hac : μ.map T ≪ unitMeasure)
    {g : X → ℝ} (hg : Integrable g μ) :
    ∃ f : ℝ → ℝ, Integrable f unitMeasure ∧ ∀ φ : ℝ → ℝ, Measurable φ →
      (∀ t, ‖φ t‖ ≤ 1) → (∫ x, φ (T x) * g x ∂μ) = ∫ t, φ t * f t ∂unitMeasure := by
  obtain ⟨p,hp,he⟩ := projected_nonneg_density hm hac hg.pos_part (fun x => le_max_right _ _)
  obtain ⟨q,hq,hf⟩ := projected_nonneg_density hm hac hg.neg_part (fun x => le_max_right _ _)
  refine ⟨fun x => p x - q x,hp.sub hq,?_⟩
  intro φ hφ hb
  have hu : Measurable (fun x => φ (T x)) := hφ.comp hm
  have hv : ∀ x, ‖φ (T x)‖ ≤ 1 := fun x => hb _
  calc
    _ = ∫ x, φ (T x) * max (g x) 0 - φ (T x) * max (-g x) 0 ∂μ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp only
      rw [← mul_sub]
      congr 1
      rcases le_total (g x) 0 with h | h
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
        ring
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
        ring
    _ = _ := by
      rw [integral_sub (bounded_mul_integrable hg.pos_part hu hv)
          (bounded_mul_integrable hg.neg_part hu hv),he φ hφ,hf φ hφ,
          ← integral_sub (bounded_mul_integrable hp hφ hb) (bounded_mul_integrable hq hφ hb)]
      simp only [mul_sub]

end Elastic.Rank

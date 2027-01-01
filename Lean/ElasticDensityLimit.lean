import ElasticDensityControl

/-! Simultaneous shrinking and regularization in L¹. The estimate uses
one compactly supported continuous approximation on the whole space and
the mass of a nonnegative scalar convolution. -/
noncomputable section
namespace Elastic.Density
open MeasureTheory Metric Module Filter Set
open scoped Topology ENNReal NNReal ContDiff Convolution

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {a : E} {r : ℝ}

omit [CompleteSpace Y] in
private theorem integral_error {s : ℝ} (b : Kernel E s)
    {h g : E → Y} (ih : Integrable h) (ig : Integrable g)
    {ε t : ℝ} (ht : 1/2 ≤ t) (hε : (∫ x, ‖h x - g x‖) ≤ ε)
    (hc : ∀ x ∈ ball a r, dist (b.op g (shrink a t x)) (g x) ≤ ε) :
    (∫ x in ball a r, ‖h x - b.op h (shrink a t x)‖) ≤
      (1 + volume.real (ball a r) + 2 ^ finrank ℝ E) * ε := by
  let d := fun x => ‖h x - g x‖
  have id : Integrable d := (ih.sub ig).norm
  have pd : ∀ x, 0 ≤ d x := fun _ => norm_nonneg _
  have idb : IntegrableOn d (ball a r) := id.integrableOn
  have ie : IntegrableOn (fun _ : E => ε) (ball a r) := integrableOn_const measure_ball_lt_top.ne
  have iid : IntegrableOn (fun x => d x + ε) (ball a r) := idb.add ie
  have ib : IntegrableOn (fun x => b.op d (shrink a t x)) (ball a r) :=
    (shrink_integrable (b.op_integrable id) a (show 0 < t by linarith)).integrableOn
  have h₁ : (∫ x in ball a r, d x) ≤ ε :=
    (setIntegral_le_integral id (Eventually.of_forall pd)).trans hε
  have h₂ : (∫ x in ball a r, b.op d (shrink a t x)) ≤ 2 ^ finrank ℝ E * ε := by
    refine (shrink_cost (b.op_integrable id) (b.op_pos pd) a (ball a r) ht).trans ?_
    rw [b.op_mass id]
    exact mul_le_mul_of_nonneg_left hε (by positivity)
  calc
    _ ≤ ∫ x in ball a r, d x + ε + b.op d (shrink a t x) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (iid.add ib)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      let y := shrink a t x
      have h₃ : dist (h x) (b.op g y) ≤ d x + ε := by
        refine (dist_triangle _ (g x) _).trans (add_le_add ?_ ?_)
        · exact (dist_eq_norm _ _).le
        · rw [dist_comm]
          exact hc x hx
      have h₄ : dist (b.op g y) (b.op h y) ≤ b.op d y := by
        rw [dist_comm, dist_eq_norm]
        exact b.op_sub ih ig y
      exact (dist_eq_norm _ _).ge.trans
        ((dist_triangle (h x) (b.op g y) (b.op h y)).trans (add_le_add h₃ h₄))
    _ ≤ _ := by
      rw [integral_add iid ib, integral_add idb ie, setIntegral_const, smul_eq_mul]
      linarith

/-- Arbitrary integrable data, with no regularity up to the boundary. -/
theorem tendsto_op {h : E → Y} (ih : Integrable h)
    {s t : ℕ → ℝ} (b : ∀ j, Kernel E (s j)) (ht : ∀ j, 1/2 ≤ t j)
    (ht' : ∀ j, t j ≤ 1)
    (hs : Tendsto (fun j => s j + (1-t j)*r) atTop (𝓝 0)) (a : E) :
    Tendsto (fun j => ∫ x in ball a r, ‖h x - (b j).op h (shrink a (t j) x)‖)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let C := 1 + volume.real (ball a r) + 2 ^ finrank ℝ E
  have pc : 0 < C := by
    have hm : 0 ≤ volume.real (ball a r) := measureReal_nonneg
    unfold C
    positivity
  let η := ε / (2 * C)
  have hp : 0 < η := by unfold η; positivity
  have hb : C * η < ε := by
    have hu : C * η = ε / 2 := by unfold η; field_simp
    rw [hu]
    linarith
  obtain ⟨g, hg, hη, cg, ig⟩ := ih.exists_hasCompactSupport_integral_sub_le hp
  obtain ⟨δ, hd, hc⟩ := Metric.uniformContinuous_iff.mp
    (hg.uniformContinuous_of_continuous cg) η hp
  filter_upwards [hs.eventually (gt_mem_nhds hd)] with j hj
  have hu : ∀ x ∈ ball a r, dist ((b j).op g (shrink a (t j) x)) (g x) ≤ η :=
    fun _ hx => (b j).op_uniform cg hp.le (ht' j) (fun _ _ h => hc h)
      (le_of_lt hj) hx
  have hn : 0 ≤ ∫ x in ball a r, ‖h x - (b j).op h (shrink a (t j) x)‖ :=
    integral_nonneg fun _ => norm_nonneg _
  rw [dist_zero_right, Real.norm_of_nonneg hn]
  exact (integral_error (b j) ih ig (ht j) hη hu).trans_lt hb

end Elastic.Density

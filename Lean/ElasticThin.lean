import ElasticEndExample
import ElasticEndpoint

open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Elastic.Endpoint

/-- A single profile witnesses all parts of the endpoint example.
The field is eventually equal off the central hyperplane to a fixed
scalar multiple of the identity, but is not uniformly integrable. -/
theorem thin_layer (n : ℕ) :
    let X := Fin (n+2) → ℝ
    let u := fun j : ℕ => (layer Real.smoothTransition ((j:ℝ)+1) : X → X)
    let G := fun j : ℕ => fderiv ℝ (u j)
    (∀ j, ContDiff ℝ ∞ (u j)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ j,
      (∀ x ∈ strip n 1, ‖u j x‖ ≤ 1) ∧ IntegrableOn (G j) (strip n 1) ∧
      (∫ x in strip n 1, ‖G j x‖) ≤ C) ∧
    (∀ᵐ x : X ∂volume, ∀ᶠ j in atTop, G j x =
        if x 0 < 0 then ContinuousLinearMap.id ℝ X
        else (1/2:ℝ) • ContinuousLinearMap.id ℝ X) ∧
    ¬ UniformIntegrable G 1 (volume.restrict (strip n 1)) := by
  obtain ⟨C,hC,hj,ha⟩ := layer_smooth_example n
  obtain ⟨h,_,hl,hr⟩ := smooth_cutoff
  refine ⟨?_, ⟨C,hC,fun j => (hj j).2⟩, ha, not_uniform n h (hl _ le_rfl) (hr _ le_rfl)⟩
  intro j
  dsimp [layer]
  exact (contDiff_const.sub ((Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin (n+2) => ℝ) (0 : Fin (n+2))))).div_const _)).smul contDiff_id

end Elastic.Endpoint
end

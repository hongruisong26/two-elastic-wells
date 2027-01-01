import ElasticConnected
import ElasticChange
import ElasticRigid

open MeasureTheory Metric Filter Topology Set Elastic.Sobolev Elastic.Young Elastic.Rank
open scoped ENNReal NNReal ZeroAtInfty
noncomputable section
namespace Elastic.Forward

open Elastic.Radial Elastic.Change Elastic.Good
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

omit [Nontrivial E] in
theorem Patch.pullback {S T : Set (E →L[ℝ] E)} (ht : Patch T)
    (A : E ≃L[ℝ] E) (hn : S.Nonempty)
    (hs : ∀ R ∈ S, R.comp A.symm.toContinuousLinearMap ∈ T) : Patch S := by
  intro a r hr f G if' ig ha hd
  have op := A.isOpenMap _ (isOpen_ball (x := a) (ε := r))
  obtain ⟨t,ht',sub⟩ := Metric.isOpen_iff.mp op (A a)
    (mem_image_of_mem A (mem_ball_self hr))
  have lim := forward_dist A isBounded_ball ig hn hs sub hd
  have aux (j : ℕ) := transport A isBounded_ball (if' j) (ig j) (ha j).some sub
  obtain ⟨V,hv,hav,hV,s,Q,hss,hl⟩ := ht (A a) t ht' (fun j y => f j (A.symm y))
    (fun j => transform A (G j)) (fun j => (aux j).1) (fun j => (aux j).2.1)
    (fun j => (aux j).2.2) lim
  refine ⟨A ⁻¹' V,hv.preimage A.continuous,hav,?_,s,Q.comp A.toContinuousLinearMap,hss,?_⟩
  · intro x hx
    obtain ⟨z,hz,hzx⟩ := sub (hV hx)
    exact A.injective hzx ▸ hz
  · exact pullback_l1 A (isBounded_ball.subset hV)
      (G := fun j => G (s j)) (fun j => (aux (s j)).2.1.mono_set hV) Q hl

local notation "Iop" => ContinuousLinearMap.id ℝ (E →L[ℝ] E)
theorem rotation_patch (hs : WeakSingleWell volume Iop) : Patch (SO E) := by
  intro a r hr f G hf hg ha ht
  obtain ⟨s,Q,hss,_,hl⟩ := Elastic.Rigid.rotation_l1 volume hs hr hf hg ha ht
  exact ⟨ball a r,isOpen_ball,mem_ball_self hr,Subset.rfl,s,Q,hss,hl⟩

theorem orbit_patch (hs : WeakSingleWell volume Iop) (A : E ≃L[ℝ] E) :
    Patch (orbit A.toLinearEquiv.toLinearMap) :=
  (rotation_patch hs).pullback A (nonempty_orbit _) (orbit_to_SO A)

end Elastic.Forward
end

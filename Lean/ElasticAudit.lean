import Lean.Util.FoldConsts
import ElasticApproach
import ElasticApprox
import ElasticApproxOn
import ElasticAssemble
import ElasticAverage
import ElasticBall
import ElasticBalls
import ElasticBest
import ElasticBounds
import ElasticBridge
import ElasticChange
import ElasticChangeMeasure
import ElasticChord
import ElasticCoincide
import ElasticCommute
import ElasticConnected
import ElasticConverse
import ElasticConverseDensity
import ElasticConverseLaw
import ElasticConverseProjection
import ElasticConverseWeak
import ElasticCost
import ElasticCov
import ElasticCovChord
import ElasticCovExact
import ElasticCovExample
import ElasticCovFrob
import ElasticCovModes
import ElasticCovMoment
import ElasticCovPoincare
import ElasticCovWeighted
import ElasticCriterion
import ElasticCubic
import ElasticDensity
import ElasticDensityControl
import ElasticDensityKernel
import ElasticDensityLimit
import ElasticDensitySequence
import ElasticDensityWeak
import ElasticDifference
import ElasticDirac
import ElasticDirectCof
import ElasticDirectColumn
import ElasticDirectEnergy
import ElasticDirectSquare
import ElasticDirectTesting
import ElasticDirectWeight
import ElasticDistance
import ElasticEnd
import ElasticEndBound
import ElasticEndDerivative
import ElasticEndExample
import ElasticEndStrip
import ElasticEndpoint
import ElasticEnergy
import ElasticEnergyBase
import ElasticEnergyFrob
import ElasticEnergyPoint
import ElasticExample
import ElasticExampleData
import ElasticExampleHull
import ElasticExampleMinors
import ElasticExampleRank
import ElasticExampleSpectrum
import ElasticExampleWells
import ElasticFJM
import ElasticForward
import ElasticFrame
import ElasticFrameTilt
import ElasticFrob
import ElasticFull
import ElasticGeometric
import ElasticGoodApprox
import ElasticGoodChord
import ElasticGoodDyadic
import ElasticGoodExtension
import ElasticGoodMain
import ElasticGoodMean
import ElasticGoodSmooth
import ElasticGoodTransfer
import ElasticHigher
import ElasticHull
import ElasticIdentify
import ElasticIntegral
import ElasticKorn
import ElasticKornCompact
import ElasticKornEstimate
import ElasticKornExact
import ElasticKornLaw
import ElasticKornPairs
import ElasticKornPoincare
import ElasticKornSamples
import ElasticKornSquare
import ElasticLayer
import ElasticLayerMass
import ElasticLine
import ElasticLocality
import ElasticMain
import ElasticMasses
import ElasticMoment
import ElasticPair
import ElasticPairChord
import ElasticPairFinish
import ElasticPairGain
import ElasticPiola
import ElasticPiolaAlg
import ElasticPiolaApprox
import ElasticPiolaDef
import ElasticPiolaDiv
import ElasticPiolaParts
import ElasticPiolaSmooth
import ElasticPlane
import ElasticProject
import ElasticProposition
import ElasticPull
import ElasticQAffine
import ElasticQCell
import ElasticQCompare
import ElasticQCover
import ElasticQEnvelope
import ElasticQGlue
import ElasticQScale
import ElasticQSingle
import ElasticQSingleBall
import ElasticQSinglePaper
import ElasticQSingleSym
import ElasticQThin
import ElasticRadial
import ElasticRadialJoined
import ElasticRadialLower
import ElasticRadialLowerIntegral
import ElasticRadialLowerPoint
import ElasticRadialTest
import ElasticRadialTestScalar
import ElasticRadialTestSum
import ElasticRadialTestVector
import ElasticRadialTestWeight
import ElasticRank
import ElasticRankAverage
import ElasticRankCompact
import ElasticRankContract
import ElasticRankInertia
import ElasticRankLaminate
import ElasticRankMatrix
import ElasticRankPlane
import ElasticRankPulse
import ElasticRankSPD
import ElasticRankSpectral
import ElasticRankTensor
import ElasticRankWeak
import ElasticRescale
import ElasticResidual
import ElasticRigid
import ElasticRigidBall
import ElasticRigidCost
import ElasticRigidMetric
import ElasticRigidUnit
import ElasticRotation
import ElasticSelect
import ElasticSeparation
import ElasticSign
import ElasticSignFamily
import ElasticSignNearest
import ElasticSimilarity
import ElasticSix
import ElasticSmall
import ElasticSobolevBall
import ElasticSobolevCube
import ElasticSobolevField
import ElasticSobolevLp
import ElasticSobolevMain
import ElasticSobolevRepresentative
import ElasticSobolevShift
import ElasticSobolevWeak
import ElasticSobolevYoung
import ElasticStrong
import ElasticSupport
import ElasticTail
import ElasticTests
import ElasticThin
import ElasticTransfer
import ElasticTruncate
import ElasticUniform
import ElasticVariation
import ElasticVariationCoord
import ElasticVariationCost
import ElasticVariationPlane
import ElasticVerified
import ElasticWeight
import ElasticYoung
import ElasticYoungLocal

#print axioms Elastic.Forward.approach
#print axioms Elastic.Flux.term_limit
#print axioms Elastic.Flux.pass
#print axioms Elastic.Flux.determinant
#print axioms Elastic.Flux.trace_test
#print axioms Elastic.Single.best_gradient
#print axioms Elastic.Single.assemble
#print axioms Elastic.BallEstimate.level_mass
#print axioms Elastic.BallEstimate.unit
#print axioms Elastic.Analysis.interior_ball
#print axioms Elastic.Analysis.intersection_volume
#print axioms Elastic.Analysis.conditional_chord
#print axioms Elastic.Analysis.chord_density
#print axioms Elastic.Balls.cover_estimate
#print axioms Elastic.Balls.geom
#print axioms Elastic.Balls.avgContinuous
#print axioms Elastic.Balls.diff
#print axioms Elastic.Balls.cross
#print axioms Elastic.Balls.minority
#print axioms Elastic.Balls.tail
#print axioms Elastic.Single.translate
#print axioms Elastic.Single.best_matrix
#print axioms Elastic.Single.gradient_compare
#print axioms Elastic.Single.transfer
#print axioms Elastic.Radial.mass_bounds
#print axioms Elastic.Radial.cone_cover
#print axioms Elastic.Radial.cross_bound
#print axioms Elastic.Radial.Control.inner
#print axioms Elastic.Radial.cone_int
#print axioms Elastic.Radial.Control.outer
#print axioms Elastic.Bridge.glue
#print axioms Elastic.Bridge.choose_phase
#print axioms Elastic.Bridge.uniform_tail
#print axioms Elastic.Bridge.uncut
#print axioms Elastic.Bridge.select_well
#print axioms Elastic.Change.transform_inverse
#print axioms Elastic.Change.integrable_transform
#print axioms Elastic.Change.bound
#print axioms Elastic.Change.zero_of_bound
#print axioms Elastic.Change.norm_comp_sub_le
#print axioms Elastic.Change.transport
#print axioms Elastic.Change.pullback_l1
#print axioms Elastic.Change.dist_right_le
#print axioms Elastic.Change.forward_bound
#print axioms Elastic.Change.forward_dist
#print axioms Elastic.Change.orbit_to_SO
#print axioms Elastic.Change.forward_orbit
#print axioms Elastic.Change.jac_pos
#print axioms Elastic.Change.volume_image
#print axioms Elastic.Change.exists_volume_image
#print axioms Elastic.Change.map_symm
#print axioms Elastic.Change.integral_image
#print axioms Elastic.Change.integrable_image
#print axioms Elastic.Change.integral_preimage
#print axioms Elastic.Change.integrable_preimage
#print axioms Elastic.Analysis.chord_identity
#print axioms Elastic.Analysis.chord_coercive
#print axioms Elastic.Analysis.chord_bound
#print axioms Elastic.Analysis.chord_L1
#print axioms Elastic.Analysis.exponent_gain
#print axioms Elastic.Locality.frequent_returns
#print axioms Elastic.Locality.steps_tendsto
#print axioms Elastic.Locality.quotient_limit
#print axioms Elastic.Locality.coincide
#print axioms Elastic.Weak.diff_times_limit
#print axioms Elastic.Weak.cross_limit
#print axioms Elastic.Weak.commute_integrable
#print axioms Elastic.Weak.commute
#print axioms Elastic.Weak.parts_full
#print axioms Elastic.Weak.parts_integrable
#print axioms Elastic.Weak.parts_right_integrable
#print axioms Elastic.Weak.parts
#print axioms Elastic.Forward.connected_dirac
#print axioms Elastic.Forward.connected_of_patch
#print axioms Elastic.Rank.laminate_limit
#print axioms Elastic.Rank.converse_witness
#print axioms Elastic.Rank.matrix_converse_witness
#print axioms Elastic.Rank.projected_nonneg_density
#print axioms Elastic.Rank.bounded_mul_integrable
#print axioms Elastic.Rank.projected_density
#print axioms Elastic.Rank.mixture_is_probability
#print axioms Elastic.Rank.mixture_outside
#print axioms Elastic.Rank.mixture_not_dirac
#print axioms Elastic.Rank.integral_mixture
#print axioms Elastic.Rank.fract_meas
#print axioms Elastic.Rank.fract_preserving_null
#print axioms Elastic.Rank.pulse_reduce
#print axioms Elastic.Rank.height_preserving_null
#print axioms Elastic.Rank.folded_height_preserving_null
#print axioms Elastic.Rank.height_pulse_weak
#print axioms Elastic.Rank.laminate_derivative_ae
#print axioms Elastic.Rank.laminate_weak_star
#print axioms Elastic.Rank.laminate_on_domain
#print axioms Elastic.Cost.combine
#print axioms Elastic.Cost.absorb
#print axioms Elastic.Cost.relabel
#print axioms Elastic.Covariance.preserve
#print axioms Elastic.Covariance.rotate
#print axioms Elastic.Covariance.center
#print axioms Elastic.Covariance.integral_sq_pos
#print axioms Elastic.Covariance.integral_sq
#print axioms Elastic.Covariance.covariance
#print axioms Elastic.Covariance.isotropy
#print axioms Elastic.Covariance.lower
#print axioms Elastic.Covariance.directional
#print axioms Elastic.Covariance.chord
#print axioms Elastic.Covariance.radius_tail
#print axioms Elastic.Covariance.radial_second
#print axioms Elastic.Covariance.centered_weight
#print axioms Elastic.Covariance.exact_isotropy
#print axioms Elastic.Covariance.example_coordinates
#print axioms Elastic.Covariance.example_smooth
#print axioms Elastic.Covariance.example_derivative
#print axioms Elastic.Covariance.example_minor
#print axioms Elastic.Covariance.example_integrable
#print axioms Elastic.Covariance.example_mean_gradient
#print axioms Elastic.Covariance.example_mean_minor
#print axioms Elastic.Covariance.example_failure
#print axioms Elastic.Covariance.smooth_example
#print axioms Elastic.Covariance.linear_second
#print axioms Elastic.Covariance.average_linear_second
#print axioms Elastic.Covariance.average_rotations
#print axioms Elastic.Covariance.modes_energy
#print axioms Elastic.Covariance.local_parseval
#print axioms Elastic.Covariance.gap_of_orthogonal
#print axioms Elastic.Covariance.moment_from_modes
#print axioms Elastic.Covariance.pair_poincare
#print axioms Elastic.Covariance.localization
#print axioms Elastic.Covariance.homogeneous_mass
#print axioms Elastic.Covariance.profile
#print axioms Elastic.Covariance.gap_of_decay
#print axioms Elastic.Covariance.homogeneous_second
#print axioms Elastic.Covariance.decay_of_local_series
#print axioms Elastic.Covariance.gap_of_local_modes
#print axioms Elastic.Forward.of_single
#print axioms Elastic.Forward.matrix_forward
#print axioms Elastic.Forward.two_wells
#print axioms Elastic.Analysis.zeta_derivative
#print axioms Elastic.Analysis.dzeta_selfadjoint
#print axioms Elastic.Analysis.boundary_flux
#print axioms Elastic.Analysis.dzeta_contraction
#print axioms Elastic.Analysis.row_contraction
#print axioms Elastic.Analysis.ball_moment
#print axioms Elastic.Density.mollify_deriv
#print axioms Elastic.Density.approx
#print axioms Elastic.Density.of_sobolev
#print axioms Elastic.Density.shrink_deriv
#print axioms Elastic.Density.shrink_inside
#print axioms Elastic.Density.shrink_near
#print axioms Elastic.Density.shrink_integrable
#print axioms Elastic.Density.shrink_cost
#print axioms Elastic.Density.Kernel.op_pos
#print axioms Elastic.Density.Kernel.op_mass
#print axioms Elastic.Density.Kernel.op_sub
#print axioms Elastic.Density.Kernel.op_uniform
#print axioms Elastic.Density.Kernel.closed_support
#print axioms Elastic.Density.Kernel.compact
#print axioms Elastic.Density.Kernel.integ
#print axioms Elastic.Density.Kernel.op_continuous
#print axioms Elastic.Density.Kernel.op_integrable
#print axioms Elastic.Density.Kernel.exists_at
#print axioms Elastic.Density.tendsto_op
#print axioms Elastic.Density.ratio_ge
#print axioms Elastic.Density.ratio_pos
#print axioms Elastic.Density.ratio_lt
#print axioms Elastic.Density.ratio_limit
#print axioms Elastic.Density.radius_pos
#print axioms Elastic.Density.radius_margin
#print axioms Elastic.Density.offset_limit
#print axioms Elastic.Density.mollify_continuous
#print axioms Elastic.Density.mollify_limit
#print axioms Elastic.Density.mollify_scaled_limit
#print axioms Elastic.Density.Kernel.weak_derivative
#print axioms Elastic.Weak.mesh_pos
#print axioms Elastic.Weak.mesh_le
#print axioms Elastic.Weak.mesh_tendsto
#print axioms Elastic.Weak.neg_mesh_tendsto
#print axioms Elastic.Weak.diff_continuous
#print axioms Elastic.Weak.diff_bound
#print axioms Elastic.Weak.diff_tendsto
#print axioms Elastic.Weak.diff_swap
#print axioms Elastic.Weak.diff_vanish
#print axioms Elastic.Weak.diff_parts
#print axioms Elastic.Weak.diff_commute
#print axioms Elastic.Forward.local_dirac
#print axioms Elastic.Direct.rotation
#print axioms Elastic.Direct.smooth_cof
#print axioms Elastic.Direct.cof_dist
#print axioms Elastic.Direct.mean_column
#print axioms Elastic.Direct.gradient
#print axioms Elastic.Direct.rotation_energy
#print axioms Elastic.Direct.moment_size
#print axioms Elastic.Direct.column_square
#print axioms Elastic.Direct.tested
#print axioms Elastic.Direct.cutoff
#print axioms Elastic.Direct.trace_formula
#print axioms Elastic.Radial.phase_mem
#print axioms Elastic.Radial.error_bound
#print axioms Elastic.Radial.assigned_image
#print axioms Elastic.Radial.phase_integrable
#print axioms Elastic.Radial.error_integrable
#print axioms Elastic.Radial.derivative_integrable
#print axioms Elastic.Endpoint.layer_l1_sequence
#print axioms Elastic.Endpoint.layer_ae_eventual
#print axioms Elastic.Endpoint.layer_ae_limit
#print axioms Elastic.Endpoint.spike_integral
#print axioms Elastic.Endpoint.layer_l1
#print axioms Elastic.Endpoint.layer_C1
#print axioms Elastic.Endpoint.layer_integrable
#print axioms Elastic.Endpoint.layer_norm_bound
#print axioms Elastic.Endpoint.layer_eventual
#print axioms Elastic.Endpoint.smooth_cutoff
#print axioms Elastic.Endpoint.layer_value_le
#print axioms Elastic.Endpoint.layer_smooth_example
#print axioms Elastic.Endpoint.strip_norm_one
#print axioms Elastic.Endpoint.strip_finite_one
#print axioms Elastic.Endpoint.strip_integrable_one
#print axioms Elastic.Endpoint.outside_layer
#print axioms Elastic.Endpoint.cost
#print axioms Elastic.Endpoint.entry_bound
#print axioms Elastic.Endpoint.layer_meas_tendsto
#print axioms Elastic.Endpoint.strip_sub
#print axioms Elastic.Endpoint.not_uniform
#print axioms Elastic.Radial.weak_to_single
#print axioms Elastic.Radial.from_weak_single_well
#print axioms Elastic.Radial.frobenius_weak_small_volume
#print axioms Elastic.Radial.rotation_integral_bound
#print axioms Elastic.Radial.energy_disp_integrable
#print axioms Elastic.Radial.energy_grad_integrable
#print axioms Elastic.Radial.integrated_diagonal
#print axioms Elastic.Radial.gradient_encoded_integrable
#print axioms Elastic.Radial.weak_of_encoded_quadratics
#print axioms Elastic.Radial.weak_of_translated_quadratics
#print axioms Elastic.Radial.rotation_comparison
#print axioms Elastic.Radial.diagonal_identity
#print axioms Elastic.Radial.distortion_bound
#print axioms Elastic.Radial.diagonal_bound
#print axioms Elastic.Example.entries
#print axioms Elastic.Example.second_minor
#print axioms Elastic.Example.counterexample
#print axioms Elastic.Example.D_one
#print axioms Elastic.Example.D_t
#print axioms Elastic.Example.D_mul
#print axioms Elastic.Example.D_add
#print axioms Elastic.Example.D_smul
#print axioms Elastic.Example.D_det
#print axioms Elastic.Example.D_adj
#print axioms Elastic.Example.Q_proper
#print axioms Elastic.Example.H_pos
#print axioms Elastic.Example.F_square
#print axioms Elastic.Example.H_det
#print axioms Elastic.Example.F_det
#print axioms Elastic.Example.F_gram
#print axioms Elastic.Example.H_ne_one
#print axioms Elastic.Example.gram_ne_sq
#print axioms Elastic.Example.avg_minors
#print axioms Elastic.Example.in_polyHull
#print axioms Elastic.Example.strict_polyHull
#print axioms Elastic.Example.first_formula
#print axioms Elastic.Example.second_formula
#print axioms Elastic.Example.positive
#print axioms Elastic.Example.normed
#print axioms Elastic.Example.mass_each
#print axioms Elastic.Example.avg_Q
#print axioms Elastic.Example.avg_Q_formula
#print axioms Elastic.Example.avg_first
#print axioms Elastic.Example.avg_second
#print axioms Elastic.Example.avg_cofactor
#print axioms Elastic.Example.F_adjugate
#print axioms Elastic.Example.A_det
#print axioms Elastic.Example.atom_det
#print axioms Elastic.Example.avg_third
#print axioms Elastic.Example.middle_singular
#print axioms Elastic.Example.rankCondition
#print axioms Elastic.Example.singular_options
#print axioms Elastic.Example.all_negative
#print axioms Elastic.Example.ordered_spectrum
#print axioms Elastic.Example.at_identity
#print axioms Elastic.Example.at_stretch
#print axioms Elastic.Example.atom_mem
#print axioms Elastic.Example.gram_of_mem
#print axioms Elastic.Example.gram_left
#print axioms Elastic.Example.gram_right
#print axioms Elastic.Example.outside
#print axioms Elastic.Example.disjoint_wells
#print axioms Elastic.Example.Q_injective
#print axioms Elastic.Example.atom_injective
#print axioms Elastic.Example.eight_atoms
#print axioms Elastic.Single.energy_of_fjm
#print axioms Elastic.Single.criterion_of_weak
#print axioms Elastic.Forward.density
#print axioms Elastic.Forward.combine
#print axioms Elastic.Forward.ordered_patch
#print axioms Elastic.Forward.forward
#print axioms Elastic.Frame.initial_pair
#print axioms Elastic.Frame.quadratic_min
#print axioms Elastic.Frame.select_frames
#print axioms Elastic.Frame.finite_frames
#print axioms Elastic.Frame.weight_nonneg
#print axioms Elastic.Frame.weight_continuous
#print axioms Elastic.Frame.weight_smul
#print axioms Elastic.Frame.pair_norm_sq
#print axioms Elastic.Frame.tilt_good
#print axioms Elastic.Frame.tilt_exists
#print axioms Elastic.Frame.detect
#print axioms Elastic.MetricLink.encode_apply
#print axioms Elastic.MetricLink.norm_sq
#print axioms Elastic.MetricLink.upper
#print axioms Elastic.MetricLink.dominates
#print axioms Elastic.MetricLink.distance_sq
#print axioms Elastic.MetricLink.dist_dominates
#print axioms Elastic.MetricLink.dist_upper
#print axioms Elastic.MetricLink.injective
#print axioms Elastic.MetricLink.entries_sq
#print axioms Elastic.MetricLink.norm_basis_independent
#print axioms Elastic.MetricLink.distance_basis_independent
#print axioms Elastic.MetricLink.norm_adjoint
#print axioms Elastic.MetricLink.norm_comp_left
#print axioms Elastic.MetricLink.norm_comp_right
#print axioms Elastic.MetricLink.distance_comp_left
#print axioms Elastic.MetricLink.distance_comp_right
#print axioms Elastic.MetricLink.frobenius_norm
#print axioms Elastic.MetricLink.frobenius_distance
#print axioms Elastic.QC.zero_iff
#print axioms Elastic.QC.hull_eq
#print axioms Elastic.QC.two_wells_hull
#print axioms Elastic.Verified.full
#print axioms Elastic.Verified.strict_example
#print axioms Elastic.Single.linear_bound
#print axioms Elastic.Single.rigidity_to_energy
#print axioms Elastic.Good.SmoothApprox.poincare
#print axioms Elastic.Good.joint_chord
#print axioms Elastic.Good.integrable_segments
#print axioms Elastic.Good.oscillation_le_pairs
#print axioms Elastic.Good.poincare_of_lines
#print axioms Elastic.Good.dyadic_telescope
#print axioms Elastic.Good.Poincare.oscillation_at
#print axioms Elastic.Good.mean_distance
#print axioms Elastic.Good.distance_to_mean
#print axioms Elastic.Good.two_points
#print axioms Elastic.Good.ae_mean_limit
#print axioms Elastic.Good.ae_omitted
#print axioms Elastic.Good.Data.lipschitz
#print axioms Elastic.Good.Data.extend_real
#print axioms Elastic.Good.Data.extend_vector
#print axioms Elastic.Good.truncation_of_approx
#print axioms Elastic.Good.clip_finite
#print axioms Elastic.Good.clip_pos
#print axioms Elastic.Good.clip_mono
#print axioms Elastic.Good.clip_pair
#print axioms Elastic.Good.ball_volume_ratio
#print axioms Elastic.Good.clip_volume_ratio
#print axioms Elastic.Good.gradient_integral_bound
#print axioms Elastic.Good.mean_comparison
#print axioms Elastic.Good.smooth_lines
#print axioms Elastic.Good.omitted_size
#print axioms Elastic.Good.Data.truncation
#print axioms Elastic.Good.compact_data
#print axioms Elastic.Forward.uniform_of_higher
#print axioms Elastic.Forward.affine_limit
#print axioms Elastic.Forward.baryHull_eq
#print axioms Elastic.Locality.identify
#print axioms Elastic.Radial.from_single_well
#print axioms Elastic.Radial.frobenius_small_volume
#print axioms Elastic.Korn.gain
#print axioms Elastic.Korn.compact_gain
#print axioms Elastic.Korn.estimate
#print axioms Elastic.Korn.coeff_scale
#print axioms Elastic.Korn.gain_average
#print axioms Elastic.Korn.law
#print axioms Elastic.Korn.pull
#print axioms Elastic.Korn.pullPair
#print axioms Elastic.Korn.lower
#print axioms Elastic.Korn.centred_diameter
#print axioms Elastic.Korn.mass
#print axioms Elastic.Korn.ci
#print axioms Elastic.Korn.centred_pairs
#print axioms Elastic.Korn.poincare
#print axioms Elastic.Korn.sample_iso
#print axioms Elastic.Korn.sample_min
#print axioms Elastic.Korn.sample_chord
#print axioms Elastic.Korn.chord_square_ftc
#print axioms Elastic.Korn.square_difference
#print axioms Elastic.Endpoint.strip_mem
#print axioms Elastic.Endpoint.strip_meas
#print axioms Elastic.Endpoint.strip_integral
#print axioms Elastic.Endpoint.strip_size
#print axioms Elastic.Endpoint.abs_integral
#print axioms Elastic.Endpoint.derivative
#print axioms Elastic.Endpoint.entry
#print axioms Elastic.Endpoint.rescale
#print axioms Elastic.Endpoint.mass
#print axioms Elastic.Analysis.arc_eq
#print axioms Elastic.Analysis.null_on_chords
#print axioms Elastic.Analysis.chord_ftc
#print axioms Elastic.Analysis.projected_difference
#print axioms Elastic.Locality.local_gradient
#print axioms Elastic.Locality.small_phase
#print axioms Elastic.Single.single_well
#print axioms Elastic.Single.sobolev_ball
#print axioms Elastic.Single.main_from_energy
#print axioms Elastic.Single.main_from_FJM
#print axioms Elastic.Forward.phase_cost
#print axioms Elastic.Forward.distance_masses
#print axioms Elastic.Analysis.gapConst_pos
#print axioms Elastic.Analysis.radial_gap
#print axioms Elastic.Analysis.series_gap
#print axioms Elastic.Analysis.orthogonal_split
#print axioms Elastic.Analysis.weighted_error
#print axioms Elastic.Analysis.center_moment
#print axioms Elastic.Analysis.gap_perturb
#print axioms Elastic.Analysis.moment_bound
#print axioms Elastic.Radial.radial_minor
#print axioms Elastic.Radial.radial_determinant
#print axioms Elastic.Radial.radial_trace
#print axioms Elastic.PairGain.excess_ftc
#print axioms Elastic.PairGain.excess_on_pairs
#print axioms Elastic.PairGain.rotation_norm
#print axioms Elastic.PairGain.expansion_bound
#print axioms Elastic.PairGain.cost_bound
#print axioms Elastic.PairGain.expansion
#print axioms Elastic.PairGain.centered_variance
#print axioms Elastic.PairGain.column_energy
#print axioms Elastic.PairGain.mean_columns
#print axioms Elastic.PairGain.project_bound
#print axioms Elastic.PairGain.column_integral
#print axioms Elastic.PairGain.variance_bound
#print axioms Elastic.PairGain.finish
#print axioms Elastic.PairGain.ci
#print axioms Elastic.PairGain.ci2
#print axioms Elastic.PairGain.left_integral
#print axioms Elastic.PairGain.right_integral
#print axioms Elastic.PairGain.pair_inner
#print axioms Elastic.PairGain.weighted_mass
#print axioms Elastic.PairGain.weighted_cross
#print axioms Elastic.PairGain.weighted_chord
#print axioms Elastic.PairGain.vector_moment
#print axioms Elastic.PairGain.identity_moment
#print axioms Elastic.PairGain.weighted_bound
#print axioms Elastic.PairGain.gain
#print axioms Elastic.Piola.testPair_C1
#print axioms Elastic.Piola.grad_pair_mem
#print axioms Elastic.Piola.integrable_testPair
#print axioms Elastic.Piola.piola_volume
#print axioms Elastic.Piola.piola
#print axioms Elastic.Piola.row_expansion
#print axioms Elastic.Piola.pairing
#print axioms Elastic.Piola.mixed_cancel
#print axioms Elastic.Piola.kernel_bound
#print axioms Elastic.Piola.smooth_approx
#print axioms Elastic.Piola.mat_apply
#print axioms Elastic.Piola.mat_cof
#print axioms Elastic.Piola.inner_cof
#print axioms Elastic.Piola.entry_smooth
#print axioms Elastic.Piola.entry_deriv
#print axioms Elastic.Piola.minor_smooth
#print axioms Elastic.Piola.minor_deriv
#print axioms Elastic.Piola.divergence_zero
#print axioms Elastic.Piola.derivative_outside
#print axioms Elastic.Piola.weak_parts
#print axioms Elastic.Piola.scalar_parts
#print axioms Elastic.Piola.row_integral
#print axioms Elastic.Piola.piola_smooth
#print axioms Elastic.Plane.flux
#print axioms Elastic.Plane.determinant_flux
#print axioms Elastic.Plane.trace_flux
#print axioms Elastic.Plane.determinant_sign
#print axioms Elastic.Plane.perturb_det
#print axioms Elastic.Plane.tangential
#print axioms Elastic.Plane.frames
#print axioms Elastic.Radial.coord_lip
#print axioms Elastic.Radial.coord_deriv
#print axioms Elastic.Radial.orth
#print axioms Elastic.Radial.coord_bound
#print axioms Elastic.Radial.component_bound
#print axioms Elastic.Radial.spin_bound
#print axioms Elastic.Radial.diag_eq
#print axioms Elastic.Radial.projected_signs
#print axioms Elastic.Radial.Energy.project
#print axioms Elastic.BallEstimate.all_subballs
#print axioms Elastic.BallEstimate.proposition_five
#print axioms Elastic.BallEstimate.from_quadratics
#print axioms Elastic.Forward.Patch.pullback
#print axioms Elastic.Forward.rotation_patch
#print axioms Elastic.Forward.orbit_patch
#print axioms Elastic.QC.identify
#print axioms Elastic.QC.limit_mem
#print axioms Elastic.QC.affine
#print axioms Elastic.QC.mass
#print axioms Elastic.QC.costs_zero
#print axioms Elastic.QC.low
#print axioms Elastic.QC.cell_nonneg
#print axioms Elastic.QC.cell_le
#print axioms Elastic.QC.cell_dist
#print axioms Elastic.QC.select
#print axioms Elastic.QC.cont_cost
#print axioms Elastic.QC.dist_shift
#print axioms Elastic.QC.variation
#print axioms Elastic.QC.lip
#print axioms Elastic.QC.ci
#print axioms Elastic.QC.compare_local
#print axioms Elastic.QC.localize
#print axioms Elastic.QC.pack
#print axioms Elastic.QC.recovery
#print axioms Elastic.QC.cell_test
#print axioms Elastic.QC.cell_qc
#print axioms Elastic.QC.join_balls
#print axioms Elastic.QC.integrate_packing
#print axioms Elastic.QC.glue
#print axioms Elastic.QC.insert_cell
#print axioms Elastic.QSingle.distance
#print axioms Elastic.QSingle.base
#print axioms Elastic.QSingle.encoded_average
#print axioms Elastic.QSingle.single
#print axioms Elastic.QSingle.chord_lip
#print axioms Elastic.QSingle.ball_lip
#print axioms Elastic.QSingle.ball_full
#print axioms Elastic.QSingle.ball_displacement
#print axioms Elastic.QSingle.ball_rotation
#print axioms Elastic.QSingle.entry_bound
#print axioms Elastic.QSingle.sym_bound
#print axioms Elastic.QSingle.energy_bound
#print axioms Elastic.QSingle.full
#print axioms Elastic.Endpoint.generates_of_eventually_eq
#print axioms Elastic.Endpoint.thin_layer_tests
#print axioms Elastic.Endpoint.thin_layer_nonconstant
#print axioms Elastic.Radial.expansion
#print axioms Elastic.Radial.deriv_le
#print axioms Elastic.Radial.outside
#print axioms Elastic.Radial.det_int
#print axioms Elastic.Radial.weighted_minor
#print axioms Elastic.RadialTest.center_bound
#print axioms Elastic.RadialTest.projection
#print axioms Elastic.RadialTest.lower
#print axioms Elastic.RadialTest.column_integrable
#print axioms Elastic.RadialTest.cross_integrable
#print axioms Elastic.RadialTest.cost_integrable
#print axioms Elastic.RadialTest.length_error
#print axioms Elastic.RadialTest.pointwise
#print axioms Elastic.RadialTest.weighted
#print axioms Elastic.RadialTest.identity_dir
#print axioms Elastic.RadialTest.identity
#print axioms Elastic.RadialTest.scalar_field
#print axioms Elastic.RadialTest.sum_direction
#print axioms Elastic.RadialTest.sum_det
#print axioms Elastic.RadialTest.sum_spin
#print axioms Elastic.RadialTest.project_ae
#print axioms Elastic.RadialTest.weighted_dir
#print axioms Elastic.RadialTest.field
#print axioms Elastic.RadialTest.scalar_weighted
#print axioms Elastic.RadialTest.test_integrable
#print axioms Elastic.RadialTest.dir_integrable
#print axioms Elastic.RadialTest.moment_integrable
#print axioms Elastic.RadialTest.weight_integrable
#print axioms Elastic.RadialTest.field_integrable
#print axioms Elastic.Rank.proper_extend
#print axioms Elastic.Rank.shrink_to_hyperplane
#print axioms Elastic.Rank.linked_iff_hyperplane
#print axioms Elastic.Rank.definite_excludes_hyperplane
#print axioms Elastic.Rank.pulse_continuous_test
#print axioms Elastic.Rank.compact_SO
#print axioms Elastic.Rank.compact_orbit
#print axioms Elastic.Rank.nonempty_orbit
#print axioms Elastic.Rank.mem_orbit
#print axioms Elastic.Rank.orbit_small_phase_iff
#print axioms Elastic.Rank.small_phase_after_swap
#print axioms Elastic.Rank.disjoint_orbits
#print axioms Elastic.Rank.separation_on_orbits
#print axioms Elastic.Rank.contracts_of_bound
#print axioms Elastic.Rank.contracts_iff_penultimate
#print axioms Elastic.Rank.contracts_after_swap
#print axioms Elastic.Rank.penultimate_after_swap
#print axioms Elastic.Rank.defect_axes
#print axioms Elastic.Rank.pos_le_one
#print axioms Elastic.Rank.neg_le_one
#print axioms Elastic.Rank.hyperplane_iff_inertia
#print axioms Elastic.Rank.linked_iff_inertia
#print axioms Elastic.Rank.two_wells_three
#print axioms Elastic.Rank.exact_rank_one_inertia
#print axioms Elastic.Rank.profile_scaled
#print axioms Elastic.Rank.profile_derivative
#print axioms Elastic.Rank.laminate_derivative
#print axioms Elastic.Rank.laminate_gradient_average
#print axioms Elastic.Rank.profile_lipschitz
#print axioms Elastic.Rank.laminate_lipschitz
#print axioms Elastic.Rank.matrix_spd
#print axioms Elastic.Rank.euclid_mul
#print axioms Elastic.Rank.euclid_one
#print axioms Elastic.Rank.euclid_det
#print axioms Elastic.Rank.euclid_rank
#print axioms Elastic.Rank.matrix_relative
#print axioms Elastic.Rank.matrix_rotation
#print axioms Elastic.Rank.matrix_difference_rank
#print axioms Elastic.Rank.matrix_separation
#print axioms Elastic.Rank.matrix_test
#print axioms Elastic.Rank.matrix_exact_link
#print axioms Elastic.Rank.axes_dim
#print axioms Elastic.Rank.pair_squares
#print axioms Elastic.Rank.axis_bounds
#print axioms Elastic.Rank.uniform_of_test
#print axioms Elastic.Rank.definite_of_uniform
#print axioms Elastic.Rank.hyperplane_of_not_test
#print axioms Elastic.Rank.no_link_iff_test
#print axioms Elastic.Rank.no_link_iff_definite
#print axioms Elastic.Rank.pulse_periodic
#print axioms Elastic.Rank.pulse_measurable
#print axioms Elastic.Rank.pulse_bound
#print axioms Elastic.Rank.pulse_integrable
#print axioms Elastic.Rank.pulse_int
#print axioms Elastic.Rank.pulse_mean
#print axioms Elastic.Rank.tooth_periodic
#print axioms Elastic.Rank.tooth_lipschitz
#print axioms Elastic.Rank.tooth_slope
#print axioms Elastic.Rank.tooth_slope_ae
#print axioms Elastic.Rank.pulse_cell
#print axioms Elastic.Rank.SPD.injective
#print axioms Elastic.Rank.SPD.squares
#print axioms Elastic.Rank.SPD.same_axis
#print axioms Elastic.Rank.SPD.eq_of_norm
#print axioms Elastic.Rank.distinct_rank_pos
#print axioms Elastic.Rank.exact_iff_not_separated
#print axioms Elastic.Rank.range_relative
#print axioms Elastic.Rank.separated_iff_no_link
#print axioms Elastic.Rank.two_wells
#print axioms Elastic.Rank.exact_rank_one
#print axioms Elastic.Rank.gram_axis
#print axioms Elastic.Rank.eigen_norm
#print axioms Elastic.Rank.sq_sing
#print axioms Elastic.Rank.sing_eq_norm
#print axioms Elastic.Rank.sing_antitone
#print axioms Elastic.Rank.eig_antitone
#print axioms Elastic.Rank.norm_defect
#print axioms Elastic.Rank.iso_of_middle
#print axioms Elastic.Rank.orbit_test
#print axioms Elastic.Rank.tensor_of_rank_one
#print axioms Elastic.Rank.laminate_witness
#print axioms Elastic.Rank.pulse_mul_integrable
#print axioms Elastic.Rank.pulse_weak_star
#print axioms Elastic.Rank.alternating_test
#print axioms Elastic.Good.ApproxOn.rescale
#print axioms Elastic.Good.StrongApprox.residual
#print axioms Elastic.Rigid.rotation_l1
#print axioms Elastic.Rigid.ball_bound
#print axioms Elastic.Rigid.fixed_limit
#print axioms Elastic.Rigid.integral_le_root
#print axioms Elastic.Rigid.replacement_error
#print axioms Elastic.Rigid.distance_transfer
#print axioms Elastic.Rigid.error_compare
#print axioms Elastic.Rigid.weak_compare
#print axioms Elastic.Rigid.weak_id
#print axioms Elastic.Rigid.weak_iff_id
#print axioms Elastic.Rigid.rotError_id
#print axioms Elastic.Rigid.derivative_estimate
#print axioms Elastic.Rigid.unit_bound
#print axioms Elastic.Analysis.rotation_stationary
#print axioms Elastic.Analysis.energy_near_max
#print axioms Elastic.Analysis.displacement_growth
#print axioms Elastic.Bridge.distance_integrable
#print axioms Elastic.Bridge.assign
#print axioms Elastic.Bridge.one_well
#print axioms Elastic.Example.matrix_mem
#print axioms Elastic.Example.separating_witness
#print axioms Elastic.Sign.gap_le_one
#print axioms Elastic.Sign.form_eq
#print axioms Elastic.Sign.phase_contraction
#print axioms Elastic.Sign.quadratic_bound
#print axioms Elastic.Sign.entry_bound
#print axioms Elastic.Sign.entry_error
#print axioms Elastic.Sign.determinant_bound
#print axioms Elastic.Sign.tangential_bound
#print axioms Elastic.Sign.bounds_mono
#print axioms Elastic.Sign.bounds
#print axioms Elastic.Sign.finite_signs
#print axioms Elastic.Sign.SO_nonempty
#print axioms Elastic.Sign.nearest
#print axioms Elastic.Sign.nearest_bounds
#print axioms Elastic.Similarity.ball_indicator
#print axioms Elastic.Similarity.scale_integrable
#print axioms Elastic.Similarity.scale_integral
#print axioms Elastic.Similarity.scale_average
#print axioms Elastic.Similarity.scale
#print axioms Elastic.Radial.Controlled.cost
#print axioms Elastic.Radial.small_fraction
#print axioms Elastic.Radial.after_truncation
#print axioms Elastic.Radial.Input.positive
#print axioms Elastic.Radial.Input.controlled
#print axioms Elastic.Radial.bounded
#print axioms Elastic.Radial.transferred
#print axioms Elastic.Single.lem4_prop5
#print axioms Elastic.Sobolev.lawSupport_mixture
#print axioms Elastic.Sobolev.openCube_open
#print axioms Elastic.Sobolev.openCube_nonempty
#print axioms Elastic.Sobolev.openCube_bounded
#print axioms Elastic.Sobolev.openCube_convex
#print axioms Elastic.Sobolev.openCube_connected
#print axioms Elastic.Sobolev.openCube_pos
#print axioms Elastic.Sobolev.tests_to_field
#print axioms Elastic.Sobolev.homogeneous_to_field
#print axioms Elastic.Sobolev.constant_dirac_of_ae
#print axioms Elastic.Sobolev.connected_forces_point_mass
#print axioms Elastic.Sobolev.matrix_connected_converse
#print axioms Elastic.Sobolev.uniform_norm_bound
#print axioms Elastic.Sobolev.uniform_integrable_of_bound
#print axioms Elastic.Sobolev.memLp_on_bounded
#print axioms Elastic.Sobolev.sobolev_of_lipschitz
#print axioms Elastic.Sobolev.family_sobolev
#print axioms Elastic.Sobolev.common_of_limit
#print axioms Elastic.Sobolev.laminate_all_p
#print axioms Elastic.Sobolev.point_mass_forces_separation
#print axioms Elastic.Sobolev.matrix_sobolev_mixture
#print axioms Elastic.Sobolev.matrix_converse
#print axioms Elastic.Sobolev.matrix_failure
#print axioms Elastic.Sobolev.scalar_weak_gradient
#print axioms Elastic.Sobolev.tests_of_ae_constant
#print axioms Elastic.Sobolev.homogeneous_iff_ae_constant
#print axioms Elastic.Sobolev.shift_limit
#print axioms Elastic.Sobolev.shift_bound
#print axioms Elastic.Sobolev.shift_integral_zero
#print axioms Elastic.Sobolev.compact_derivative_integral
#print axioms Elastic.Sobolev.test_product_bound
#print axioms Elastic.Sobolev.directional_derivative_memLp_top
#print axioms Elastic.Sobolev.lipschitz_weak_gradient
#print axioms Elastic.Sobolev.lipschitz_family_of_limit
#print axioms Elastic.Sobolev.sobolev_family_of_limit
#print axioms Elastic.Sobolev.tests_of_limit
#print axioms Elastic.Sobolev.generated_of_limit
#print axioms Elastic.Sobolev.homogeneous_of_limit
#print axioms Elastic.Forward.support_ae
#print axioms Elastic.Forward.test_generation
#print axioms Elastic.Forward.truncation_limit
#print axioms Elastic.BallEstimate.tail_of_subballs
#print axioms Elastic.Cost.weighted
#print axioms Elastic.Cost.Tests.estimate
#print axioms Elastic.Cost.from_tests
#print axioms Elastic.Endpoint.thin_layer
#print axioms Elastic.Analysis.rotation_transfer
#print axioms Elastic.Analysis.moment_to_variance
#print axioms Elastic.Analysis.symmetric_control
#print axioms Elastic.Cost.weak_bad_set
#print axioms Elastic.Cost.label_change
#print axioms Elastic.Analysis.uniform_mass
#print axioms Elastic.Analysis.uniform_lower
#print axioms Elastic.Analysis.centred_diameter
#print axioms Elastic.Analysis.energy_coords
#print axioms Elastic.Analysis.mean_coords
#print axioms Elastic.Analysis.uniform_chord
#print axioms Elastic.Analysis.uniform_displacement
#print axioms Elastic.Variation.exists_minimum
#print axioms Elastic.Variation.pair_minimum
#print axioms Elastic.Variation.energy_id
#print axioms Elastic.Variation.energy_Q
#print axioms Elastic.Variation.chord_Q
#print axioms Elastic.Variation.competitor
#print axioms Elastic.Variation.plane
#print axioms Elastic.Verified.main
#print axioms Elastic.Verified.lem4_prop5
#print axioms Elastic.Verified.separating_witness
#print axioms Elastic.Radial.weight_mem
#print axioms Elastic.Radial.weight_in
#print axioms Elastic.Radial.weight_out
#print axioms Elastic.Radial.weight_lip
#print axioms Elastic.Radial.weight_support
#print axioms Elastic.Radial.product_lip
#print axioms Elastic.Radial.weight_deriv
#print axioms Elastic.Radial.off_support
#print axioms Elastic.Radial.weighted_partial
#print axioms Elastic.Young.tent_continuous
#print axioms Elastic.Young.tent_nonneg
#print axioms Elastic.Young.tent_le
#print axioms Elastic.Young.tent_norm_le
#print axioms Elastic.Young.tent_one
#print axioms Elastic.Young.tent_singleton_one_iff
#print axioms Elastic.Young.tent_compact
#print axioms Elastic.Young.tent_integrable
#print axioms Elastic.Young.measurable_mean_tent
#print axioms Elastic.Young.dirac_of_mean_tent_one
#print axioms Elastic.Young.dirac_of_integrated_tent
#print axioms Elastic.Young.Generates.dirac_of_subseq_ae
#print axioms Elastic.Young.Generates.dirac_of_subseq_inMeasure
#print axioms Elastic.Young.Generates.truncated_distance
#print axioms Elastic.Young.GeneratesC0.restrict
#print axioms Elastic.Young.GeneratesC0.generates
#print axioms Elastic.Young.glue_ae_constants
#print axioms Elastic.Young.global_dirac_of_local_generation
#print axioms Elastic.Young.dirac_value_mem
#print axioms Elastic.Young.global_dirac_mem_finiteDimensional

#check Elastic.Verified.full
#check Elastic.QSingle.ball_rotation
#check Elastic.QSingle.ball_displacement
#check Elastic.Verified.lem4_prop5
#check Elastic.Verified.strict_example

/- A dependency check for the unconditioned endpoint. Only declarations
from the project are traversed. Imported mathlib never imports this project. -/
open Lean in
run_cmd
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [`Elastic.Verified.full]
  repeat
    let name :: rest := todo | break
    todo := rest
    if seen.contains name then continue
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if !mod.toString.startsWith "Elastic" then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "Missing declaration {name}"
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then todo := dep :: todo
  for name in [`Elastic.Single.FJM, `Elastic.Single.main_from_FJM,
      `Elastic.Single.energy_of_fjm, `Elastic.Single.lem4_prop5,
      `Elastic.Single.GeometricRigidity] do
    if seen.contains name then throwError "Unexpected dependency {name}"
  for name in [`Elastic.Piola.piola, `Elastic.Direct.rotation_energy,
      `Elastic.QC.cell_qc, `Elastic.QC.affine, `Elastic.QC.glue,
      `Elastic.QC.two_wells_hull, `Elastic.Forward.baryHull_eq,
      `Elastic.Sobolev.laminate_all_p, `Elastic.Density.approx,
      `Elastic.Forward.matrix_forward] do
    unless seen.contains name do throwError "Expected dependency missing {name}"
  logInfo m!"Project dependency scan for Elastic.Verified.full passed ({seen.toList.length} declarations)."
  for name in seen do
    if name.toString.startsWith "Elastic." then
      logInfo m!"USED {name}"

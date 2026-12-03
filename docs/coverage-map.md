# Coverage map data: Materials science

Date: 2 Dec 2026.
Repo: richardsondx/lean-materials-science.
Bench: 50 problems, 7 subfields, each problem in exactly one subfield and exactly one set.
Counts: Science in Lean covers 45. Other Lean work covers 5. Neither covers (the gap) 0. Total 50.

## Bonding and crystals (8)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 1 | Vacancy defect test | Science in Lean covers | richardsondx/lean-materials-science, Floor.lean landed file, DefectType.isVacancy, vacancy proved true, dislocation proved false |
| 2 | Crystal lattice types | Other Lean work covers | Physlib, CondensedMatter.Crystal module, module list checked at physlib.io on 2 Dec 2026 |
| 3 | Bonds in a crystal lattice | Other Lean work covers | Physlib, CondensedMatter.Crystal.Bonds module, module list checked at physlib.io on 2 Dec 2026 |
| 4 | Unit cell atom count | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02, CubicCell, atomsTimesEight, atomsPerCell, simple_atomsPerCell (1), bodyCentered_atomsPerCell (2), faceCentered_atomsPerCell (4), atomsPerCell_order |
| 5 | Packing fraction of a lattice | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02, packingPerMille, simple_packing (524), bodyCentered_packing (680), faceCentered_packing (740), packing_order, packing_at_most_faceCentered, packing_add_empty |
| 6 | Miller index plane families | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02, MillerIndex, SameFamily, doubled_sameFamily, diagonal_not_sameFamily, spacingDenomSq, spacingDenom_order, doubled_denomSq |
| 7 | Grain boundary energy sign | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02, boundaryEnergyPerAreaMilliJ, totalBoundaryEnergyMilliJ, boundaryEnergyPerArea_pos, totalBoundaryEnergy_pos, totalBoundaryEnergy_mono, bulk_add_boundary_ge |
| 8 | Dislocation Burgers vector | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave2, BurgersVector, burgersAdd, burgersMagSq, burgersUnitX_magSq (1), burgers_opposite_cancel, burgersMagSq_nonneg |

## Phase diagrams and phase changes (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 9 | Lever rule phase shares | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave2, leverAlphaNum, leverBetaNum, lever_shares_sum, lever_at_alpha, lever_at_beta, lever_midpoint_perMille (500 each) |
| 10 | Eutectic point behaviour | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave2, eutecticTempC (183), eutecticCompPct (62), gibbsFreedom, eutectic_invariant (0), melt_order, phases_at_eutectic |
| 11 | Diffusion flux from a gradient, Fick law | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave2, fickFlux, fick_example (-15), fick_neg_of_pos, fick_pos_of_neg, fick_double_gradient, fick_neg_gradient |
| 12 | Nucleation barrier form | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave3, criticalRadius (2), barrierHeight (16), nucleationEnergy, nucleationEnergy_at_critical, nucleationEnergy_le_barrier, nucleationEnergy_symmetric |
| 13 | Grain growth with time | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave3, grainSizeSq, grainSizeSq_zero, grainSizeSq_example, grainSizeSq_ge_start, grainSizeSq_mono, grainSizeSq_step |
| 14 | Heat treatment hardening path | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave3, HeatTreatment, hardnessHV, annealed_hardness (150), quenched_hardness (650), tempered_hardness (450), hardness_order, hardness_at_most_quenched, quench_gain, temper_drop |
| 15 | Phase fraction from cooling | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave3, transformedPerMille, transformed_zero, transformed_examples, transformed_full, transformed_at_most_whole, transformed_mono, transformed_add_remainder |

## Mechanical behaviour (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 16 | Stress and strain, elastic slope | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave4, youngsModulusSteelGPa (200), elasticStressMPa, elasticStress_zero_strain, steel_slope_one, steel_stress_example, elasticStress_mono_modulus, elasticStress_mono_strain, elasticStress_double_strain, elasticStress_pos |
| 17 | Yield point offset rule | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave4, offsetStrainPerMille (2), offsetStressMPa, plasticStrainPerMille, offsetStrain_value, offsetStress_at_offset, offsetStress_example, plastic_at_offset, offsetStress_mono, offsetStress_zero_below |
| 18 | Fracture toughness threshold | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave4, fractureToughnessThreshold (50), stressIntensity, reachesFractureThreshold, fractureToughness_value, stressIntensity_below, stressIntensity_at_threshold, stressIntensity_above, stressIntensity_zero_crack, stressIntensity_mono_stress, stressIntensity_mono_crack |
| 19 | Fatigue life in cycles | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave4, FatigueLoad, fatigueLifeCycles, minerDamagePerMille, low_fatigue_life (1000000), medium_fatigue_life (100000), high_fatigue_life (10000), fatigueLife_order, fatigueLife_pos, fatigueLife_at_most_low, minerDamage_examples |
| 20 | Creep rate with temperature | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave5, creepRateMicro, creepRate_zero_temp, creepRate_zero_stress, creepRate_examples (100, 400, 900), creepRate_mono_temp, creepRate_mono_stress, creepRate_pos, creepRate_accelerates |
| 21 | Hardness scale conversion limits | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave5, hardnessConversionLimitHV (650), hardnessConvertible, brinellFromVickers, hardness_limit_boundary, brinellFromVickers_examples (190, 380), brinellFromVickers_mono |
| 22 | Composite rule of mixtures | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave5, compositeModulusTimesThousand, compositeModulusGPa, composite_no_fibre, composite_all_fibre, composite_half_example (105), composite_shares_sum, composite_bounds, composite_mono_fibre |

## Electronic and thermal properties (8)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 23 | Tight-binding chain model | Other Lean work covers | Physlib, CondensedMatter.TightBindingChain module, module list checked at physlib.io on 2 Dec 2026 |
| 24 | Band theory basics | Other Lean work covers | Physlib, CondensedMatter.BandTheory module, module list checked at physlib.io on 2 Dec 2026 |
| 25 | Thermoelectric response | Other Lean work covers | Physlib, CondensedMatter.Thermoelectric module, module list checked at physlib.io on 2 Dec 2026 |
| 26 | Semiconductor carrier count | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave5, intrinsicCarriers, totalCarriers, intrinsicCarriers_zero (1), intrinsicCarriers_examples (2, 8, 32), intrinsicCarriers_step, intrinsicCarriers_mono, totalCarriers_mono_dopant, totalCarriers_mono_temp |
| 27 | Hall effect sign | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave6, HallCarrier, carrierChargeSign, hallVoltage, electron_charge_sign (-1), hole_charge_sign (1), hallVoltage_examples, hallVoltage_electron_neg, hallVoltage_hole_pos, hallVoltage_opposite |
| 28 | Thermal conductivity from carriers | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave6, carrierThermalConductivity, carrierThermal_zero_carriers, carrierThermal_zero_step, carrierThermal_examples (10, 30, 15), carrierThermal_mono_carriers, carrierThermal_mono_step, carrierThermal_pos, carrierThermal_double_carriers |
| 29 | Superconductor zero resistance state | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave6, superconductorResistance, isSuperconducting, superconductorVoltageDrop, superconductorResistance_examples, superconductorResistance_zero_below, superconductorResistance_normal_above, superconductorVoltageDrop_zero_below, superconductorResistance_le_normal |
| 30 | Magnetoresistance change | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave6, magnetoresistanceChange, resistanceInField, magnetoresistanceChange_zero_field, magnetoresistance_examples (10, 40, 90), magnetoresistanceChange_mono_field, magnetoresistanceChange_mono_resistance, resistanceInField_ge_zeroField, magnetoresistanceChange_pos, magnetoresistanceChange_accelerates |

## Magnetic materials and polymers (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 31 | Hysteresis loop area meaning | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave7, hysteresisLoopArea, hysteresisEnergyPerCycle, hysteresisTotalLoss, hysteresisLoopArea_example (12), hysteresisLoopArea_zero_width, hysteresisLoopArea_mono_width, hysteresisEnergyPerCycle_pos, hysteresisTotalLoss_examples (60) |
| 32 | Curie temperature order | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave7, MagneticMaterial, curieTempK, isFerromagnetic, iron_curie (1043), cobalt_curie (1388), nickel_curie (627), gadolinium_curie (294), curieTemp_order, curieTemp_at_most_cobalt, all_ferromagnetic_at_200, curie_split_at_1000, not_ferromagnetic_at_curie |
| 33 | Domain wall motion | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave7, wallPinningField (5), wallDisplacement, wallPosition, wallDisplacement_at_pinning, wallDisplacement_below_pinning, wallDisplacement_examples (12, 20), wallDisplacement_mono_field, wallDisplacement_mono_steps, wallDisplacement_pos |
| 34 | Polymer chain length averages | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave7, numberAverageLength, weightAverageLength, polydispersityPerMille, polymerAverages_example (20, 25), weight_ge_number_example, polymerAverages_uniform_example, numberAverageLength_symm, numberAverageLength_uniform, polydispersity_examples (1250, 1000) |
| 35 | Glass transition step | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave8, glassTransitionTempC (100), isGlassy, heatCapacityStep, heatCapacityStep_examples (30, 50), heatCapacityStep_below, heatCapacityStep_above, heatCapacityStep_up, heatCapacityStep_bounds |
| 36 | Rubber elasticity from entropy | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave8, rubberEntropyDrop, rubberRetractiveForce, rubber_examples (30, 12), rubberEntropyDrop_mono, rubberForce_mono_temp, rubberForce_mono_stretch, rubber_pos, rubberForce_double_stretch |
| 37 | Crosslink density and stiffness | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave8, crosslinkModulus, crosslinkStiffness, crosslinkModulus_zero_density, crosslinkModulus_examples (6, 12), crosslinkModulus_mono_density, crosslinkModulus_mono_temp, crosslinkModulus_pos, crosslinkModulus_double_density |

## Metals, ceramics and composites (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 38 | Alloy strengthening routes | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave8, StrengtheningRoute, strengtheningIncrementMPa, strengthenedYieldMPa, strengtheningIncrement_order, strengtheningIncrement_at_most_precipitation (150), strengthenedYield_example (350), strengthenedYield_ge_base, strengthenedYield_precipitation_max |
| 39 | Corrosion cell potential | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave9, zincPotentialMilliV (-760), ironPotentialMilliV (-440), copperPotentialMilliV (340), cellPotentialMilliV, zinc_copper_cell (1100), iron_copper_cell (780), potential_order, zinc_is_anode_against_copper, cell_self_zero, cellPotential_pos, cellPotential_swap, cellPotential_mono_cathode |
| 40 | Ceramic brittleness origin | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave9, SlipMaterial, usableSlipSystems, fracturePlasticStrainPerMille, ceramic_slip_systems (2), metal_slip_systems (12), ceramic_fewer_slip_systems, plasticStrain_examples (1, 300), ceramic_more_brittle, brittleness_gaps |
| 41 | Glass fracture mirror pattern | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave9, FractureStress, mirrorRadius, mistRadius, low_mirror_radius (30), medium_mirror_radius (15), high_mirror_radius (5), mirrorRadius_order, mistRadius_examples (60, 30, 10), mirror_lt_mist, mirrorRadius_at_most_low |
| 42 | Fibre composite load share | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-02-wave9, fibreLoadPart, matrixLoadPart, totalLoadPart, fibreLoadSharePerMille, loadParts_sum, loadParts_example (100000, 5000, 105000), fibreLoadShare_example (952), fibreLoadShare_above_volume, fibreLoadShare_no_fibre, fibreLoadShare_all_fibre, fibreLoadPart_ratio_example |
| 43 | Interface bond strength test | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-03, typicalBondStrengthMPa, interfaceMaxLoadN, interfaceBondStrengthMPa, interfaceHolds, interfaceMaxLoad_examples (1000, 200), interfaceBondStrength_examples (20, 10), interfaceHolds_at_max, interfaceMaxLoad_mono_area, interfaceMaxLoad_mono_strength |
| 44 | Coating wear rate | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-03, coatingWearVolume, coatingWearRatePerMetre, coatingWear_examples (1000, 2000, 500), coatingWear_mono_load, coatingWear_mono_sliding, coatingWear_double_sliding, coatingWear_add_sliding, coatingWear_pos |

## Surfaces, nanomaterials and selection (6)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 45 | Thin film growth modes | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-03, GrowthMode, wettingBalance, thinFilmGrowthMode, thinFilm_layer_example, thinFilm_island_example, thinFilm_mixed_example, thinFilm_modes_distinct, thinFilm_boundary_layer, wettingBalance_mono_substrate |
| 46 | Nanoparticle surface share | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-03, particleTotalAtoms, particleBulkAtoms, particleSurfaceAtoms, particleSurfaceSharePerMille, particleSurface_examples (26, 98, 488), particleSurfaceShare_examples (962, 784, 488), particleSurfaceShare_order, particleSurface_le_total, particle_one_all_surface |
| 47 | Catalyst surface site count | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-03-wave3, catalystSurfaceSites, catalystTotalSites, catalystSitesForParticle, catalystSurfaceSites_examples (500, 100), catalystSurfaceSites_mono_area, catalystSurfaceSites_mono_density, catalystSurfaceSites_pos, catalystSitesForParticle_examples (52, 488), catalystTotalSites_examples (5000) |
| 48 | Material selection index, Ashby rule | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-03-wave3, SelectionMaterial, selectionModulusGPa, selectionDensityUnits, specificStiffnessTimesHundred, ashbyIndexTimesThousand, specificStiffness_examples (256, 259, 937), specificStiffness_order, specificStiffness_at_most_composite, ashbyIndexTimesThousand_mono_modulus |
| 49 | Life cycle carbon per part | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-03-wave3, lifeCycleCarbonGrams, batchCarbonGrams, carbonSavingGrams, lifeCycleCarbon_example (950), lifeCycleCarbon_ge_production, lifeCycleCarbon_mono_production, lifeCycleCarbon_mono_use, batchCarbon_examples (9500), carbonSaving_examples (250) |
| 50 | Recycling loss per loop | Science in Lean covers | richardsondx/lean-materials-science, Core.lean file on branch steward/coverage-2026-12-03-wave3, recyclingLossGrams, recycledMassGrams, recyclingLoss_examples (50, 150, 500), recycledMass_examples (950, 850), recycledMass_add_loss, recyclingLoss_mono_loops, recycledMass_mono_loops, recycledMass_le_start, recyclingLoss_pos |

## Counting rule

Rule: ours means a landed Science in Lean library states the bench task or a recorded schema form of that bench task's class. Other Lean means a named Lean project outside Science in Lean holds a library start for that bench domain. Neither means the rest. Each problem sits in exactly one set. Source: the bench is defined by Science in Lean for this field, from COVERAGE-MATERIALS-SCIENCE.md and standard textbook structure, 2 Dec 2026. There is no OpenRSI bench for this field, and no external bench is implied.

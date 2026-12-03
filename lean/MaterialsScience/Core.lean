import Init

/-!
# Materials science, core

Textbook results for the first gap problems in the coverage map:
unit cell atom counts, packing fractions, Miller index plane families,
the sign of grain boundary energy, dislocation Burgers vectors,
the lever rule, the eutectic point, Fick diffusion, the nucleation
barrier, grain growth, heat treatment hardening, phase fractions
from cooling, stress and strain, the yield offset rule, fracture
toughness, fatigue life, creep rate with temperature, hardness
scale conversion limits, the composite rule of mixtures,
semiconductor carrier counts, the Hall effect sign, thermal
conductivity from carriers, the superconductor zero resistance
state, the magnetoresistance change, the hysteresis loop area,
Curie temperature order, domain wall motion, polymer chain
length averages, the glass transition step, rubber elasticity
from entropy, crosslink density and stiffness, alloy
strengthening routes, the corrosion cell potential, the ceramic
brittleness origin, the glass fracture mirror pattern, the
fibre composite load share, interface bond strength, coating
wear, thin film growth modes, nanoparticle surface share,
catalyst surface site counts, the Ashby material selection
index, life cycle carbon per part, and recycling loss per loop.
This file uses Lean core only. Every proof in this file is complete.
-/

namespace MaterialsScience.Core

/-! ## Problem 4: Unit cell atom count

Rule: a corner atom is shared by 8 cells, so it counts 1/8.
A face atom is shared by 2 cells, so it counts 1/2.
A body atom belongs to 1 cell, so it counts 1.
Simple cubic: 8 corners. Body centred cubic: 8 corners and 1 body atom.
Face centred cubic: 8 corners and 6 face atoms.
Counts: simple cubic 1, body centred cubic 2, face centred cubic 4.
Counts are computed in eighths of an atom, so every step is whole numbers.
-/

inductive CubicCell where
  | simple | bodyCentered | faceCentered
  deriving DecidableEq, Repr

/-- Every cubic cell has 8 corners. -/
def cornerCount : CubicCell -> Nat
  | _ => 8

/-- Face atoms: only the face centred cell has them, 6 faces. -/
def faceCount : CubicCell -> Nat
  | .simple => 0
  | .bodyCentered => 0
  | .faceCentered => 6

/-- Body atoms: only the body centred cell has one, at the centre. -/
def bodyCount : CubicCell -> Nat
  | .simple => 0
  | .bodyCentered => 1
  | .faceCentered => 0

/-- Atoms per cell, in eighths: a corner gives 1 eighth, a face atom
gives 4 eighths (one half), and a body atom gives 8 eighths (one whole). -/
def atomsTimesEight (c : CubicCell) : Nat :=
  cornerCount c * 1 + faceCount c * 4 + bodyCount c * 8

/-- Atoms per cell: eighths divided back by 8. -/
def atomsPerCell (c : CubicCell) : Nat :=
  atomsTimesEight c / 8

theorem simple_atoms_eighths : atomsTimesEight .simple = 8 := rfl

theorem bodyCentered_atoms_eighths : atomsTimesEight .bodyCentered = 16 := rfl

theorem faceCentered_atoms_eighths : atomsTimesEight .faceCentered = 32 := rfl

theorem simple_atomsPerCell : atomsPerCell .simple = 1 := rfl

theorem bodyCentered_atomsPerCell : atomsPerCell .bodyCentered = 2 := rfl

theorem faceCentered_atomsPerCell : atomsPerCell .faceCentered = 4 := rfl

theorem atomsPerCell_order :
    atomsPerCell .simple < atomsPerCell .bodyCentered ∧
    atomsPerCell .bodyCentered < atomsPerCell .faceCentered := by
  decide

/-- In a block of `n` face centred cells the atom count adds up:
`n` cells hold `4 * n` atoms in total. -/
theorem faceCentered_totalAtoms (n : Nat) :
    n * atomsPerCell .faceCentered = 4 * n := by
  rw [faceCentered_atomsPerCell, Nat.mul_comm]

/-! ## Problem 5: Packing fraction of a lattice

Rule: the atomic packing factor is the share of the cell volume filled
by atoms, counting atoms as hard spheres that touch along the close
direction of each lattice.
Simple cubic: pi / 6, about 0.52.
Body centred cubic: sqrt 3 * pi / 8, about 0.68.
Face centred cubic: pi / (3 * sqrt 2), about 0.74, the highest value
for equal spheres.
Values are stored as whole thousandths, rounded to the nearest one:
524, 680, and 740.
-/

/-- Packing fraction in thousandths, rounded to the nearest thousandth. -/
def packingPerMille : CubicCell -> Nat
  | .simple => 524
  | .bodyCentered => 680
  | .faceCentered => 740

/-- Empty share of the cell in thousandths: 1000 minus the packing. -/
def emptyPerMille (c : CubicCell) : Nat :=
  1000 - packingPerMille c

theorem simple_packing : packingPerMille .simple = 524 := rfl

theorem bodyCentered_packing : packingPerMille .bodyCentered = 680 := rfl

theorem faceCentered_packing : packingPerMille .faceCentered = 740 := rfl

theorem packing_order :
    packingPerMille .simple < packingPerMille .bodyCentered ∧
    packingPerMille .bodyCentered < packingPerMille .faceCentered := by
  decide

/-- No cubic cell of equal touching spheres packs above the face
centred value: every packing value here is at most 740 thousandths. -/
theorem packing_at_most_faceCentered (c : CubicCell) :
    packingPerMille c ≤ packingPerMille .faceCentered := by
  cases c <;> decide

/-- The face centred cell also has the least empty space. -/
theorem empty_order :
    emptyPerMille .faceCentered < emptyPerMille .bodyCentered ∧
    emptyPerMille .bodyCentered < emptyPerMille .simple := by
  decide

theorem faceCentered_empty : emptyPerMille .faceCentered = 260 := rfl

/-- Packing and empty shares always add back to the whole cell. -/
theorem packing_add_empty (c : CubicCell) :
    packingPerMille c + emptyPerMille c = 1000 := by
  cases c <;> rfl

/-! ## Problem 6: Miller index plane families

Rule: a plane that cuts the three crystal axes at intercepts
`a / h`, `a / k`, `a / l` (in units of the lattice constant `a`)
has Miller indices `(h k l)`: take reciprocals of the intercepts
and clear fractions to the smallest whole numbers.
Planes with proportional indices are the same family of parallel planes.
For a cubic crystal the spacing of the `(h k l)` family falls as
`h^2 + k^2 + l^2` grows: spacing is `a / sqrt (h^2 + k^2 + l^2)`,
so the squared denominator orders the spacings.
-/

structure MillerIndex where
  h : Nat
  k : Nat
  l : Nat
  deriving DecidableEq, Repr

/-- The cube face family (1 0 0). -/
def cubeFace : MillerIndex := ⟨1, 0, 0⟩

/-- The face diagonal family (1 1 0). -/
def faceDiagonal : MillerIndex := ⟨1, 1, 0⟩

/-- The body diagonal family (1 1 1). -/
def bodyDiagonal : MillerIndex := ⟨1, 1, 1⟩

/-- (2 0 0): the same family as (1 0 0), at half the spacing. -/
def cubeFaceDoubled : MillerIndex := ⟨2, 0, 0⟩

/-- Two index triples name the same plane family when every pair of
indices is in the same ratio, checked by cross multiplication. -/
def SameFamily (a b : MillerIndex) : Prop :=
  a.h * b.k = b.h * a.k ∧ a.h * b.l = b.h * a.l ∧ a.k * b.l = b.k * a.l

theorem sameFamily_refl (a : MillerIndex) : SameFamily a a :=
  ⟨rfl, rfl, rfl⟩

theorem sameFamily_symm {a b : MillerIndex} (h : SameFamily a b) :
    SameFamily b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- (2 0 0) and (1 0 0) are the same family. -/
theorem doubled_sameFamily : SameFamily cubeFaceDoubled cubeFace :=
  ⟨rfl, rfl, rfl⟩

/-- (1 1 0) is a different family from (1 0 0). -/
theorem diagonal_not_sameFamily : ¬ SameFamily faceDiagonal cubeFace := by
  intro h
  obtain ⟨h1, -, -⟩ := h
  change (0 : Nat) = 1 at h1
  exact Nat.noConfusion h1

/-- The squared spacing denominator `h^2 + k^2 + l^2`. -/
def spacingDenomSq (m : MillerIndex) : Nat :=
  m.h * m.h + m.k * m.k + m.l * m.l

theorem cubeFace_denomSq : spacingDenomSq cubeFace = 1 := rfl

theorem faceDiagonal_denomSq : spacingDenomSq faceDiagonal = 2 := rfl

theorem bodyDiagonal_denomSq : spacingDenomSq bodyDiagonal = 3 := rfl

/-- Spacing order: (1 0 0) planes are the widest spaced of the three,
then (1 1 0), then (1 1 1), because the denominator grows. -/
theorem spacingDenom_order :
    spacingDenomSq cubeFace < spacingDenomSq faceDiagonal ∧
    spacingDenomSq faceDiagonal < spacingDenomSq bodyDiagonal := by
  decide

/-- Doubling every index multiplies the squared denominator by 4,
which is the spacing falling by half. -/
theorem doubled_denomSq :
    spacingDenomSq cubeFaceDoubled = 4 * spacingDenomSq cubeFace := rfl

/-! ## Problem 7: Grain boundary energy sign

Rule: a grain boundary costs energy. The boundary energy per unit
area is positive (about 0.5 joules per square metre for a typical
high angle boundary), so a boundary always raises the total energy
of a piece of material, and more boundary area means more energy.
Values are stored in millijoules per square metre: 500.
-/

/-- Boundary energy per unit area, in millijoules per square metre. -/
def boundaryEnergyPerAreaMilliJ : Nat := 500

/-- Total boundary energy for a boundary of the given area,
in millijoules when the area is in square metres. -/
def totalBoundaryEnergyMilliJ (area : Nat) : Nat :=
  boundaryEnergyPerAreaMilliJ * area

theorem boundaryEnergyPerArea_pos : 0 < boundaryEnergyPerAreaMilliJ := by
  decide

/-- The sign rule: any boundary with positive area has positive
boundary energy, so it raises the total energy. -/
theorem totalBoundaryEnergy_pos {area : Nat} (harea : 0 < area) :
    0 < totalBoundaryEnergyMilliJ area :=
  Nat.mul_pos boundaryEnergyPerArea_pos harea

/-- No boundary area, no boundary energy. -/
theorem totalBoundaryEnergy_zeroArea :
    totalBoundaryEnergyMilliJ 0 = 0 := rfl

/-- More boundary area never means less boundary energy. -/
theorem totalBoundaryEnergy_mono {a b : Nat} (h : a ≤ b) :
    totalBoundaryEnergyMilliJ a ≤ totalBoundaryEnergyMilliJ b :=
  Nat.mul_le_mul_left _ h

/-- Adding a boundary to a bulk energy never lowers the total. -/
theorem bulk_add_boundary_ge (bulk area : Nat) :
    bulk ≤ bulk + totalBoundaryEnergyMilliJ area :=
  Nat.le_add_right bulk _

/-! ## Problem 8: Dislocation Burgers vector

Rule: a Burgers circuit drawn around a dislocation fails to close.
The closure failure is the Burgers vector `b`. It is conserved along
the dislocation line and when dislocations meet at a node the vectors
sum to zero. For a perfect dislocation in a cubic crystal `b` is one
lattice translation, for example `(1, 0, 0)` in lattice units.
Components are signed whole numbers, so opposite slip cancels.
-/

structure BurgersVector where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

/-- No dislocation: the circuit closes, so the vector is zero. -/
def burgersZero : BurgersVector := ⟨0, 0, 0⟩

/-- One lattice translation along `x`: a perfect dislocation. -/
def burgersUnitX : BurgersVector := ⟨1, 0, 0⟩

/-- The opposite slip direction. -/
def burgersNegUnitX : BurgersVector := ⟨-1, 0, 0⟩

/-- Twice the unit translation. -/
def burgersDoubleX : BurgersVector := ⟨2, 0, 0⟩

/-- Componentwise sum: the vector of two dislocations taken together. -/
def burgersAdd (a b : BurgersVector) : BurgersVector :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

/-- Squared length `x^2 + y^2 + z^2`, in lattice units. -/
def burgersMagSq (b : BurgersVector) : Int :=
  b.x ^ 2 + b.y ^ 2 + b.z ^ 2

theorem burgersZero_magSq : burgersMagSq burgersZero = 0 := rfl

theorem burgersUnitX_magSq : burgersMagSq burgersUnitX = 1 := rfl

theorem burgersDoubleX_magSq : burgersMagSq burgersDoubleX = 4 := rfl

/-- Adding no dislocation changes nothing. -/
theorem burgersAdd_zero (b : BurgersVector) :
    burgersAdd b burgersZero = b := by
  cases b with
  | mk x y z => simp [burgersAdd, burgersZero]

/-- Node conservation in the simplest case: a unit dislocation and
its opposite cancel, so the sum at the node is zero. -/
theorem burgers_opposite_cancel :
    burgersAdd burgersUnitX burgersNegUnitX = burgersZero := rfl

/-- Two unit dislocations in the same direction give the double
vector, whose squared length is four times the unit one. -/
theorem burgers_unit_add_unit :
    burgersAdd burgersUnitX burgersUnitX = burgersDoubleX := rfl

theorem burgersMagSq_nonneg (b : BurgersVector) : 0 ≤ burgersMagSq b := by
  unfold burgersMagSq
  have h1 := Int.sq_nonneg b.x
  have h2 := Int.sq_nonneg b.y
  have h3 := Int.sq_nonneg b.z
  omega

/-! ## Problem 9: Lever rule phase shares

Rule: in a two phase field with phase compositions `a` (alpha) and
`b` (beta), with `a ≤ b`, an alloy of overall composition `c`
between them splits so the alpha share is `(b - c) / (b - a)` and
the beta share is `(c - a) / (b - a)`. The shares sum to the whole.
Compositions are in weight percent. The numerators are recorded
here, and their sum is the tie line length `b - a`.
-/

/-- Alpha share numerator: distance from the overall composition
to the beta end of the tie line. -/
def leverAlphaNum (beta overall : Nat) : Nat := beta - overall

/-- Beta share numerator: distance from the alpha end to the
overall composition. -/
def leverBetaNum (alpha overall : Nat) : Nat := overall - alpha

/-- The two numerators add back to the full tie line length. -/
theorem lever_shares_sum {alpha overall beta : Nat}
    (h1 : alpha ≤ overall) (h2 : overall ≤ beta) :
    leverAlphaNum beta overall + leverBetaNum alpha overall = beta - alpha := by
  unfold leverAlphaNum leverBetaNum
  omega

/-- At the alpha end the alloy is all alpha: the beta share is 0. -/
theorem lever_at_alpha (alpha _beta : Nat) :
    leverBetaNum alpha alpha = 0 := by
  unfold leverBetaNum
  omega

/-- At the beta end the alloy is all beta: the alpha share is 0. -/
theorem lever_at_beta (_alpha beta : Nat) :
    leverAlphaNum beta beta = 0 := by
  unfold leverAlphaNum
  omega

/-- Worked example: alpha at 10, beta at 90, overall at 50.
Both numerators are 40, so the split is half and half. -/
theorem lever_midpoint_example :
    leverAlphaNum 90 50 = 40 ∧ leverBetaNum 10 50 = 40 := ⟨rfl, rfl⟩

/-- Worked example in thousandths at the midpoint: each phase
holds 500 thousandths of the alloy. -/
def leverSharePerMille (num denom : Nat) : Nat := num * 1000 / denom

theorem lever_midpoint_perMille :
    leverSharePerMille (leverAlphaNum 90 50) (90 - 10) = 500 ∧
    leverSharePerMille (leverBetaNum 10 50) (90 - 10) = 500 := ⟨rfl, rfl⟩

/-- Moving the overall composition toward beta never raises the
alpha numerator. -/
theorem leverAlphaNum_mono {beta c1 c2 : Nat} (h : c1 ≤ c2) :
    leverAlphaNum beta c2 ≤ leverAlphaNum beta c1 := by
  unfold leverAlphaNum
  omega

/-! ## Problem 10: Eutectic point behaviour

Rule: at the eutectic point a liquid of one fixed composition
turns, at one fixed temperature, directly into two solids at once:
`L -> alpha + beta`. The lead tin eutectic is the textbook case:
183 degrees C and 62 percent tin, below the melting points of both
pure metals (lead 327, tin 232). At fixed pressure the point is
invariant: Gibbs rule `F = C - P + 1` with 2 components and
3 phases (liquid, alpha, beta) gives 0 degrees of freedom.
-/

/-- Eutectic temperature of lead tin, in degrees C. -/
def eutecticTempC : Nat := 183

/-- Eutectic composition of lead tin, in percent tin. -/
def eutecticCompPct : Nat := 62

/-- Melting point of pure tin, in degrees C. -/
def tinMeltC : Nat := 232

/-- Melting point of pure lead, in degrees C. -/
def leadMeltC : Nat := 327

/-- Number of solid products of the eutectic reaction. -/
def eutecticSolidProducts : Nat := 2

/-- Gibbs degrees of freedom at fixed pressure: `C - P + 1`,
recorded with natural subtraction guarded by the phase count. -/
def gibbsFreedom (components phases : Nat) : Nat :=
  components + 1 - phases

theorem eutectic_below_tin : eutecticTempC < tinMeltC := by decide

theorem eutectic_below_lead : eutecticTempC < leadMeltC := by decide

theorem melt_order : eutecticTempC < tinMeltC ∧ tinMeltC < leadMeltC := by
  decide

/-- The eutectic composition lies strictly inside the range:
it is neither pure lead (0 percent tin) nor pure tin (100). -/
theorem eutecticComp_inside : 0 < eutecticCompPct ∧ eutecticCompPct < 100 := by
  decide

/-- Invariance: 2 components and 3 phases leave no freedom,
so temperature and composition are both fixed at the point. -/
theorem eutectic_invariant : gibbsFreedom 2 3 = 0 := rfl

/-- One liquid becomes two solids: the solid product count of the
reaction exceeds the single liquid reactant count. -/
theorem eutectic_two_solids : eutecticSolidProducts = 2 ∧ 1 < eutecticSolidProducts := by
  decide

/-- Above the eutectic temperature the eutectic alloy is liquid;
at or below it the alloy is the two solid mixture. The count of
phases present therefore steps from 1 to 3 at the point when the
liquid is counted with the two solids in equilibrium there. -/
def phasesAtEutectic (tempC : Nat) : Nat :=
  if tempC ≤ eutecticTempC then 3 else 1

theorem phases_above_eutectic : phasesAtEutectic (eutecticTempC + 1) = 1 := by
  unfold phasesAtEutectic eutecticTempC
  decide

theorem phases_at_eutectic : phasesAtEutectic eutecticTempC = 3 := by
  unfold phasesAtEutectic
  simp

/-! ## Problem 11: Diffusion flux from a gradient, Fick law

Rule: Fick first law, `J = -D * grad C`. The flux runs down the
concentration gradient: a positive gradient gives a negative
(downhill) flux, no gradient gives no flux, and doubling the
gradient doubles the flux. The diffusion coefficient `D` is
positive. Flux and gradient are signed whole numbers in recorded
units, with `D` a whole number in the same recorded units.
-/

/-- Fick flux for diffusion coefficient `d` and gradient `grad`. -/
def fickFlux (d grad : Int) : Int := -(d * grad)

theorem fick_zero_gradient (d : Int) : fickFlux d 0 = 0 := by
  simp [fickFlux]

/-- Worked example: `D = 5` and gradient 3 give flux -15,
downhill, opposite in sign to the gradient. -/
theorem fick_example : fickFlux 5 3 = -15 := rfl

/-- A positive gradient with a positive coefficient always gives
a negative flux: diffusion runs downhill. -/
theorem fick_neg_of_pos {d grad : Int} (hd : 0 < d) (hg : 0 < grad) :
    fickFlux d grad < 0 := by
  unfold fickFlux
  have h : 0 < d * grad := Int.mul_pos hd hg
  omega

/-- A negative gradient gives a positive flux, again downhill. -/
theorem fick_pos_of_neg {d grad : Int} (hd : 0 < d) (hg : grad < 0) :
    0 < fickFlux d grad := by
  unfold fickFlux
  have h : d * grad < 0 := Int.mul_neg_of_pos_of_neg hd hg
  omega

/-- Doubling the gradient, written as `grad + grad`, doubles the flux. -/
theorem fick_double_gradient (d grad : Int) :
    fickFlux d (grad + grad) = fickFlux d grad + fickFlux d grad := by
  unfold fickFlux
  rw [Int.mul_add]
  omega

/-- Reversing the gradient reverses the flux. -/
theorem fick_neg_gradient (d grad : Int) :
    fickFlux d (-grad) = -fickFlux d grad := by
  unfold fickFlux
  simp [Int.mul_neg]

/-! ## Problem 12: Nucleation barrier form

Rule: forming a solid nucleus of radius `r` from a liquid costs
surface energy, which grows like `r^2`, and gains volume energy,
which grows like `r^3`. The net free energy therefore rises to a
peak, the nucleation barrier, at a critical radius `r*`, and falls
past it: nuclei smaller than `r*` shrink back, nuclei larger than
`r*` grow. In recorded units the critical radius here is 2 and the
barrier height is 16, and the net energy takes the barrier form
`16 - (r - 2)^2` around the peak, symmetric on both sides.
-/

/-- Critical nucleus radius, in recorded units. -/
def criticalRadius : Int := 2

/-- Barrier height: the peak net free energy, in recorded units. -/
def barrierHeight : Int := 16

/-- Net free energy of a nucleus of radius `r`, in recorded units:
the barrier form `barrier - (r - critical)^2`. -/
def nucleationEnergy (r : Int) : Int :=
  barrierHeight - (r - criticalRadius) ^ 2

/-- At the critical radius the energy is exactly the barrier. -/
theorem nucleationEnergy_at_critical :
    nucleationEnergy criticalRadius = barrierHeight := rfl

/-- Worked values on the way up: the energy rises toward the peak. -/
theorem nucleationEnergy_zero : nucleationEnergy 0 = 12 := rfl

theorem nucleationEnergy_one : nucleationEnergy 1 = 15 := rfl

theorem nucleationEnergy_three : nucleationEnergy 3 = 15 := rfl

/-- The barrier is a true peak: no radius has energy above it. -/
theorem nucleationEnergy_le_barrier (r : Int) :
    nucleationEnergy r ≤ barrierHeight := by
  unfold nucleationEnergy
  have h := Int.sq_nonneg (r - criticalRadius)
  omega

/-- The form is symmetric about the critical radius: equal steps
below and above the peak cost the same energy. -/
theorem nucleationEnergy_symmetric (d : Int) :
    nucleationEnergy (criticalRadius + d) =
      nucleationEnergy (criticalRadius - d) := by
  unfold nucleationEnergy criticalRadius barrierHeight
  grind

/-- Below the peak the energy is still positive in the worked
range, so a subcritical nucleus costs energy to hold. -/
theorem nucleationEnergy_one_pos : 0 < nucleationEnergy 1 := by decide

/-! ## Problem 13: Grain growth with time

Rule: normal grain growth is parabolic: the square of the mean
grain size grows linearly with time, `D^2 = D0^2 + K * t`, where
`D0` is the starting size and `K` is a positive rate constant.
So the squared size never falls, it is unchanged at time zero,
and equal extra time always adds the same extra squared size.
Sizes are in micrometres, times in recorded steps.
-/

/-- Squared grain size after time `t`: `D0^2 + K * t`. -/
def grainSizeSq (d0 k t : Nat) : Nat := d0 * d0 + k * t

/-- At time zero the squared size is the starting square. -/
theorem grainSizeSq_zero (d0 k : Nat) :
    grainSizeSq d0 k 0 = d0 * d0 := by
  unfold grainSizeSq
  simp

/-- Worked example: starting size 10 and rate 5 give squared
size 100 at time 0, 125 at time 5, and 150 at time 10. -/
theorem grainSizeSq_example :
    grainSizeSq 10 5 0 = 100 ∧ grainSizeSq 10 5 5 = 125 ∧
    grainSizeSq 10 5 10 = 150 := ⟨rfl, rfl, rfl⟩

/-- Growth never shrinks the squared size: it is at least the
starting square at every time. -/
theorem grainSizeSq_ge_start (d0 k t : Nat) :
    d0 * d0 ≤ grainSizeSq d0 k t :=
  Nat.le_add_right _ _

/-- Later time never means a smaller squared size. -/
theorem grainSizeSq_mono {d0 k t1 t2 : Nat} (h : t1 ≤ t2) :
    grainSizeSq d0 k t1 ≤ grainSizeSq d0 k t2 :=
  Nat.add_le_add_left (Nat.mul_le_mul_left k h) _

/-- Equal extra time adds equal extra squared size: the gain
over a step of length `s` is always `K * s`. -/
theorem grainSizeSq_step (d0 k t s : Nat) :
    grainSizeSq d0 k (t + s) = grainSizeSq d0 k t + k * s := by
  unfold grainSizeSq
  rw [Nat.mul_add]
  omega

/-! ## Problem 14: Heat treatment hardening path

Rule: the standard hardening path for a steel is anneal, quench,
then temper. Annealing leaves the steel soft. Quenching from the
austenite field traps martensite and gives the peak hardness.
Tempering then trades some of that hardness back for toughness:
the tempered hardness sits strictly between the annealed and the
quenched values. Hardness is in Vickers points, recorded values
150 annealed, 650 quenched, and 450 tempered.
-/

inductive HeatTreatment where
  | annealed | quenched | tempered
  deriving DecidableEq, Repr

/-- Hardness in Vickers points for each step of the path. -/
def hardnessHV : HeatTreatment -> Nat
  | .annealed => 150
  | .quenched => 650
  | .tempered => 450

theorem annealed_hardness : hardnessHV .annealed = 150 := rfl

theorem quenched_hardness : hardnessHV .quenched = 650 := rfl

theorem tempered_hardness : hardnessHV .tempered = 450 := rfl

/-- The path order: quenching hardens past tempering, and
tempering stays harder than the annealed start. -/
theorem hardness_order :
    hardnessHV .annealed < hardnessHV .tempered ∧
    hardnessHV .tempered < hardnessHV .quenched := by
  decide

/-- Quenching is the peak: no step of the path is harder. -/
theorem hardness_at_most_quenched (s : HeatTreatment) :
    hardnessHV s ≤ hardnessHV .quenched := by
  cases s <;> decide

/-- The quench gain over the annealed state is 500 points. -/
theorem quench_gain :
    hardnessHV .quenched - hardnessHV .annealed = 500 := rfl

/-- Tempering gives back 200 of those points, not all of them. -/
theorem temper_drop :
    hardnessHV .quenched - hardnessHV .tempered = 200 ∧
    hardnessHV .tempered - hardnessHV .annealed = 300 := ⟨rfl, rfl⟩

/-! ## Problem 15: Phase fraction from cooling

Rule: as an alloy cools through a transformation range the new
phase fraction rises from nothing to the whole. In this recorded
step model each cooling step transforms 200 thousandths of the
material, capped at the whole 1000 thousandths, so the fraction
is full after five steps. The fraction never falls as cooling
proceeds and never exceeds the whole.
-/

/-- Transformed fraction in thousandths after `steps` cooling
steps: 200 per step, capped at 1000. -/
def transformedPerMille (steps : Nat) : Nat :=
  min 1000 (200 * steps)

/-- Before cooling starts nothing has transformed. -/
theorem transformed_zero : transformedPerMille 0 = 0 := rfl

/-- Worked values: 200 after one step, 600 after three steps. -/
theorem transformed_examples :
    transformedPerMille 1 = 200 ∧ transformedPerMille 3 = 600 := ⟨rfl, rfl⟩

/-- After five steps the transformation is complete, and it
stays complete for every later step. -/
theorem transformed_full (steps : Nat) (h : 5 ≤ steps) :
    transformedPerMille steps = 1000 := by
  unfold transformedPerMille
  have h2 : 1000 ≤ 200 * steps := by
    calc 1000 = 200 * 5 := rfl
    _ ≤ 200 * steps := Nat.mul_le_mul_left 200 h
  exact Nat.min_eq_left h2

/-- The fraction never exceeds the whole material. -/
theorem transformed_at_most_whole (steps : Nat) :
    transformedPerMille steps ≤ 1000 :=
  Nat.min_le_left _ _

/-- More cooling never lowers the transformed fraction. -/
theorem transformed_mono {a b : Nat} (h : a ≤ b) :
    transformedPerMille a ≤ transformedPerMille b := by
  unfold transformedPerMille
  omega

/-- The untransformed remainder falls to zero at five steps:
fraction and remainder always add back to the whole. -/
theorem transformed_add_remainder (steps : Nat) :
    transformedPerMille steps + (1000 - transformedPerMille steps) = 1000 :=
  Nat.add_sub_cancel' (transformed_at_most_whole steps)

/-! ## Problem 16: Stress and strain, elastic slope

Rule: in the elastic range stress is proportional to strain,
Hooke law `sigma = E * epsilon`, where `E` is the Young modulus,
the slope of the stress strain line. For steel `E` is about
200 gigapascals. With strain recorded in thousandths, the stress
in megapascals is the modulus in gigapascals times the strain
in thousandths, since one gigapascal times one thousandth is
one megapascal. No strain means no stress, and doubling the
strain doubles the stress.
-/

/-- Young modulus of steel, in gigapascals. -/
def youngsModulusSteelGPa : Nat := 200

/-- Elastic stress in megapascals for a modulus in gigapascals
and a strain in thousandths: the Hooke law product. -/
def elasticStressMPa (modulusGPa strainPerMille : Nat) : Nat :=
  modulusGPa * strainPerMille

/-- No strain, no stress, whatever the modulus. -/
theorem elasticStress_zero_strain (modulusGPa : Nat) :
    elasticStressMPa modulusGPa 0 = 0 := by
  unfold elasticStressMPa
  simp

/-- The slope itself: one thousandth of strain in steel gives
200 megapascals of stress, the modulus read off the line. -/
theorem steel_slope_one :
    elasticStressMPa youngsModulusSteelGPa 1 = 200 := rfl

/-- Worked example: five thousandths of strain in steel give
1000 megapascals of stress. -/
theorem steel_stress_example :
    elasticStressMPa youngsModulusSteelGPa 5 = 1000 := rfl

/-- A stiffer material (larger modulus) at the same strain
carries at least as much stress: the slope orders the stress. -/
theorem elasticStress_mono_modulus {e1 e2 strain : Nat} (h : e1 ≤ e2) :
    elasticStressMPa e1 strain ≤ elasticStressMPa e2 strain :=
  Nat.mul_le_mul_right strain h

/-- More strain never means less elastic stress. -/
theorem elasticStress_mono_strain {modulus s1 s2 : Nat} (h : s1 ≤ s2) :
    elasticStressMPa modulus s1 ≤ elasticStressMPa modulus s2 :=
  Nat.mul_le_mul_left modulus h

/-- Doubling the strain doubles the stress: the elastic line
is straight, with no curvature term. -/
theorem elasticStress_double_strain (modulus strain : Nat) :
    elasticStressMPa modulus (strain + strain) =
      elasticStressMPa modulus strain + elasticStressMPa modulus strain := by
  unfold elasticStressMPa
  rw [Nat.mul_add]

/-- Any positive strain in a material with positive modulus
gives a positive stress. -/
theorem elasticStress_pos {modulus strain : Nat}
    (he : 0 < modulus) (hs : 0 < strain) :
    0 < elasticStressMPa modulus strain :=
  Nat.mul_pos he hs

/-! ## Problem 17: Yield point offset rule

Rule: many metals have no sharp yield point, so the yield
strength is defined by the 0.2 percent offset rule: draw a line
parallel to the elastic slope, shifted by a plastic strain of
0.2 percent (2 thousandths), and read the stress where it meets
the stress strain curve. That stress is the proof stress. On the
offset line the stress is the modulus times the strain past the
offset, so it is zero exactly at the offset strain.
-/

/-- The offset strain of the rule, in thousandths: 0.2 percent. -/
def offsetStrainPerMille : Nat := 2

/-- Stress on the offset line, in megapascals: the modulus times
the strain in thousandths past the offset strain. -/
def offsetStressMPa (modulusGPa totalStrainPerMille : Nat) : Nat :=
  modulusGPa * (totalStrainPerMille - offsetStrainPerMille)

/-- Plastic strain in thousandths: total strain minus the
elastic part recovered on unloading. -/
def plasticStrainPerMille (totalStrain elasticStrain : Nat) : Nat :=
  totalStrain - elasticStrain

theorem offsetStrain_value : offsetStrainPerMille = 2 := rfl

/-- At the offset strain itself the offset line is at zero
stress: the line starts there on the strain axis. -/
theorem offsetStress_at_offset (modulusGPa : Nat) :
    offsetStressMPa modulusGPa offsetStrainPerMille = 0 := by
  unfold offsetStressMPa offsetStrainPerMille
  simp

/-- Worked example: steel at seven thousandths of total strain
sits at 1000 megapascals on the offset line, five thousandths
past the offset at a slope of 200. -/
theorem offsetStress_example :
    offsetStressMPa youngsModulusSteelGPa 7 = 1000 := rfl

/-- The defining check of the rule: when the plastic strain is
exactly the offset, the total strain is the elastic strain plus
the offset strain. -/
theorem plastic_at_offset (elasticStrain : Nat) :
    plasticStrainPerMille (elasticStrain + offsetStrainPerMille)
      elasticStrain = offsetStrainPerMille := by
  unfold plasticStrainPerMille offsetStrainPerMille
  omega

/-- Past the offset, more total strain never means less stress
on the offset line: it stays parallel to the elastic slope. -/
theorem offsetStress_mono {modulus s1 s2 : Nat} (h : s1 ≤ s2) :
    offsetStressMPa modulus s1 ≤ offsetStressMPa modulus s2 :=
  Nat.mul_le_mul_left modulus (Nat.sub_le_sub_right h _)

/-- Below the offset strain the offset line has not started:
its recorded stress is zero for every smaller strain. -/
theorem offsetStress_zero_below {modulus strain : Nat}
    (h : strain ≤ offsetStrainPerMille) :
    offsetStressMPa modulus strain = 0 := by
  unfold offsetStressMPa
  have h2 : strain - offsetStrainPerMille = 0 := by omega
  rw [h2, Nat.mul_zero]

/-! ## Problem 18: Fracture toughness threshold

Rule: a crack grows when the stress intensity at its tip
reaches the fracture toughness of the material, the threshold
`K_IC`. In recorded units the stress intensity is the applied
stress times a crack size factor, and the threshold here is
50 megapascal root metres. Below the threshold the crack is
stable, at or above it the part fails by fast fracture.
-/

/-- Fracture toughness threshold, in megapascal root metres. -/
def fractureToughnessThreshold : Nat := 50

/-- Stress intensity in recorded units: applied stress in
megapascals times the crack size factor. -/
def stressIntensity (stressMPa crackFactor : Nat) : Nat :=
  stressMPa * crackFactor

/-- The crack reaches the failure threshold when the stress
intensity is at least the fracture toughness. -/
def reachesFractureThreshold (stressMPa crackFactor : Nat) : Prop :=
  fractureToughnessThreshold ≤ stressIntensity stressMPa crackFactor

theorem fractureToughness_value : fractureToughnessThreshold = 50 := rfl

/-- Worked safe case: stress 10 and crack factor 4 give an
intensity of 40, strictly below the threshold. -/
theorem stressIntensity_below :
    stressIntensity 10 4 = 40 ∧
    stressIntensity 10 4 < fractureToughnessThreshold := by
  decide

/-- At stress 10 and crack factor 5 the intensity is exactly
the threshold, so the crack reaches it and the part fails. -/
theorem stressIntensity_at_threshold :
    stressIntensity 10 5 = fractureToughnessThreshold ∧
    reachesFractureThreshold 10 5 := by
  constructor
  · rfl
  · unfold reachesFractureThreshold stressIntensity fractureToughnessThreshold
    decide

/-- Past the threshold: stress 10 and crack factor 6 give an
intensity of 60, above the toughness. -/
theorem stressIntensity_above :
    stressIntensity 10 6 = 60 ∧
    fractureToughnessThreshold < stressIntensity 10 6 := by
  decide

/-- No crack, no intensity: a zero crack factor gives zero
stress intensity at any applied stress. -/
theorem stressIntensity_zero_crack (stressMPa : Nat) :
    stressIntensity stressMPa 0 = 0 := by
  unfold stressIntensity
  simp

/-- Raising the applied stress never lowers the intensity,
so a crack safe at one stress can only move toward the
threshold as the stress grows. -/
theorem stressIntensity_mono_stress {s1 s2 crackFactor : Nat}
    (h : s1 ≤ s2) :
    stressIntensity s1 crackFactor ≤ stressIntensity s2 crackFactor :=
  Nat.mul_le_mul_right crackFactor h

/-- A longer crack (larger crack factor) never lowers the
intensity at a fixed stress. -/
theorem stressIntensity_mono_crack {stress c1 c2 : Nat} (h : c1 ≤ c2) :
    stressIntensity stress c1 ≤ stressIntensity stress c2 :=
  Nat.mul_le_mul_left stress h

/-! ## Problem 19: Fatigue life in cycles

Rule: under repeated loading a part fails after a number of
cycles that falls steeply as the stress range grows: the S-N
curve. In this recorded step model a low load lasts a million
cycles, a medium load a hundred thousand, and a high load ten
thousand. Damage adds by the Miner rule: cycling for half of a
load level's life uses up 500 thousandths of the total life.
-/

inductive FatigueLoad where
  | low | medium | high
  deriving DecidableEq, Repr

/-- Cycles to failure at each load level, the S-N step values. -/
def fatigueLifeCycles : FatigueLoad -> Nat
  | .low => 1000000
  | .medium => 100000
  | .high => 10000

/-- Miner damage in thousandths: cycles run times 1000, divided
by the life at that load level. -/
def minerDamagePerMille (cycles life : Nat) : Nat :=
  cycles * 1000 / life

theorem low_fatigue_life : fatigueLifeCycles .low = 1000000 := rfl

theorem medium_fatigue_life : fatigueLifeCycles .medium = 100000 := rfl

theorem high_fatigue_life : fatigueLifeCycles .high = 10000 := rfl

/-- The S-N order: a higher load always means a shorter life. -/
theorem fatigueLife_order :
    fatigueLifeCycles .high < fatigueLifeCycles .medium ∧
    fatigueLifeCycles .medium < fatigueLifeCycles .low := by
  decide

/-- Every load level has a positive life: no level fails on
the first cycle in this model. -/
theorem fatigueLife_pos (load : FatigueLoad) :
    0 < fatigueLifeCycles load := by
  cases load <;> decide

/-- No load level outlasts the low load level. -/
theorem fatigueLife_at_most_low (load : FatigueLoad) :
    fatigueLifeCycles load ≤ fatigueLifeCycles .low := by
  cases load <;> decide

/-- Miner rule worked values: no cycles do no damage, half of
the medium life uses 500 thousandths, and the full medium life
uses the whole 1000 thousandths. -/
theorem minerDamage_examples :
    minerDamagePerMille 0 (fatigueLifeCycles .medium) = 0 ∧
    minerDamagePerMille 50000 (fatigueLifeCycles .medium) = 500 ∧
    minerDamagePerMille 100000 (fatigueLifeCycles .medium) = 1000 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Problem 20: Creep rate with temperature

Rule: at constant load a metal held hot deforms slowly with
time: creep. In the steady (secondary) stage the creep rate
rises steeply with temperature and with stress: hotter or more
heavily loaded material creeps faster, and at low temperature
the rate is negligible. In this recorded step model the rate,
in microstrain per hour, is the stress in megapascals times
the square of the temperature step above a threshold step, so
each extra temperature step adds more rate than the last.
-/

/-- Steady creep rate in microstrain per hour, recorded step
model: stress times the square of the temperature step. -/
def creepRateMicro (stressMPa tempStep : Nat) : Nat :=
  stressMPa * (tempStep * tempStep)

/-- At the threshold step (step 0) there is no recorded creep. -/
theorem creepRate_zero_temp (stressMPa : Nat) :
    creepRateMicro stressMPa 0 = 0 := by
  unfold creepRateMicro
  simp

/-- No stress, no creep, at any temperature step. -/
theorem creepRate_zero_stress (tempStep : Nat) :
    creepRateMicro 0 tempStep = 0 := by
  unfold creepRateMicro
  simp

/-- Worked values at stress 100: step 1 gives 100, step 2 gives
400, and step 3 gives 900 microstrain per hour. -/
theorem creepRate_examples :
    creepRateMicro 100 1 = 100 ∧ creepRateMicro 100 2 = 400 ∧
    creepRateMicro 100 3 = 900 := ⟨rfl, rfl, rfl⟩

/-- Hotter never creeps slower: a larger temperature step never
gives a smaller rate at the same stress. -/
theorem creepRate_mono_temp {stress t1 t2 : Nat} (h : t1 ≤ t2) :
    creepRateMicro stress t1 ≤ creepRateMicro stress t2 := by
  unfold creepRateMicro
  exact Nat.mul_le_mul_left stress (Nat.mul_le_mul h h)

/-- More stress never means less creep at the same temperature. -/
theorem creepRate_mono_stress {s1 s2 tempStep : Nat} (h : s1 ≤ s2) :
    creepRateMicro s1 tempStep ≤ creepRateMicro s2 tempStep :=
  Nat.mul_le_mul_right _ h

/-- Positive stress at a positive temperature step creeps at a
positive rate. -/
theorem creepRate_pos {stress tempStep : Nat}
    (hs : 0 < stress) (ht : 0 < tempStep) :
    0 < creepRateMicro stress tempStep :=
  Nat.mul_pos hs (Nat.mul_pos ht ht)

/-- The temperature effect accelerates: the gain from step 1 to
step 2 (300 at stress 100) exceeds the gain from step 0 to
step 1 (100 at stress 100). -/
theorem creepRate_accelerates :
    creepRateMicro 100 1 - creepRateMicro 100 0 <
      creepRateMicro 100 2 - creepRateMicro 100 1 := by
  decide

/-! ## Problem 21: Hardness scale conversion limits

Rule: hardness scales (Vickers, Brinell, Rockwell) measure the
same resistance to indentation, and conversion tables between
them are only approximate and only valid inside a stated range.
For steel the Vickers to Brinell table used here is valid for
Vickers values from 1 up to 650: inside the range the Brinell
value is about 95 percent of the Vickers value, and outside
the range no conversion is recorded at all, because the
indenters and the material response change character there.
-/

/-- Highest Vickers value covered by the conversion table. -/
def hardnessConversionLimitHV : Nat := 650

/-- A Vickers value can be converted exactly when it is
positive and at most the table limit. -/
def hardnessConvertible (hv : Nat) : Prop :=
  0 < hv ∧ hv ≤ hardnessConversionLimitHV

/-- Approximate Brinell value from a Vickers value, in the
table range: 95 percent of the Vickers value, rounded down
by whole number division. -/
def brinellFromVickers (hv : Nat) : Nat := hv * 95 / 100

theorem hardnessConversionLimit_value :
    hardnessConversionLimitHV = 650 := rfl

/-- Worked conversions: 200 Vickers gives 190 Brinell, and
400 Vickers gives 380 Brinell. -/
theorem brinellFromVickers_examples :
    brinellFromVickers 200 = 190 ∧ brinellFromVickers 400 = 380 :=
  ⟨rfl, rfl⟩

/-- The top of the table is convertible, and one step past it
is not: the limit is a real limit, not a guide. -/
theorem hardness_limit_boundary :
    hardnessConvertible hardnessConversionLimitHV ∧
    ¬ hardnessConvertible (hardnessConversionLimitHV + 1) := by
  constructor
  · unfold hardnessConvertible hardnessConversionLimitHV
    decide
  · unfold hardnessConvertible hardnessConversionLimitHV
    decide

/-- Zero hardness is not convertible either: the table starts
at positive values. -/
theorem hardness_zero_not_convertible :
    ¬ hardnessConvertible 0 := by
  unfold hardnessConvertible
  omega

/-- Conversion never raises the value in this range pair: the
recorded Brinell value at 200 is below the Vickers value. -/
theorem brinellFromVickers_below_example :
    brinellFromVickers 200 < 200 := by decide

/-- Inside the table a larger Vickers value never converts to
a smaller Brinell value at the recorded worked points, and
the conversion is monotone in general. -/
theorem brinellFromVickers_mono {a b : Nat} (h : a ≤ b) :
    brinellFromVickers a ≤ brinellFromVickers b := by
  unfold brinellFromVickers
  exact Nat.div_le_div_right (Nat.mul_le_mul_right 95 h)

/-! ## Problem 22: Composite rule of mixtures

Rule: for a fibre composite loaded along the fibres, the
stiffness is the volume weighted mean of the fibre and matrix
stiffnesses, the rule of mixtures: `E = Ef * Vf + Em * Vm`
with `Vf + Vm = 1`. So the composite stiffness lies between
the matrix and fibre values, equals the matrix value with no
fibre, equals the fibre value when all fibre, and rises with
the fibre share when the fibre is stiffer than the matrix.
Fibre share is in thousandths, stiffness in gigapascals, and
the weighted sum is recorded times 1000 to stay whole.
-/

/-- Rule of mixtures stiffness times 1000: fibre stiffness
times fibre thousandths plus matrix stiffness times the
remaining thousandths. -/
def compositeModulusTimesThousand
    (fibreGPa matrixGPa fibrePerMille : Nat) : Nat :=
  fibreGPa * fibrePerMille + matrixGPa * (1000 - fibrePerMille)

/-- Rule of mixtures stiffness in gigapascals. -/
def compositeModulusGPa
    (fibreGPa matrixGPa fibrePerMille : Nat) : Nat :=
  compositeModulusTimesThousand fibreGPa matrixGPa fibrePerMille / 1000

/-- With no fibre the composite is just the matrix. -/
theorem composite_no_fibre (fibreGPa matrixGPa : Nat) :
    compositeModulusGPa fibreGPa matrixGPa 0 = matrixGPa := by
  unfold compositeModulusGPa compositeModulusTimesThousand
  simp

/-- All fibre gives the fibre stiffness. -/
theorem composite_all_fibre (fibreGPa matrixGPa : Nat) :
    compositeModulusGPa fibreGPa matrixGPa 1000 = fibreGPa := by
  unfold compositeModulusGPa compositeModulusTimesThousand
  simp [Nat.mul_div_cancel _ (by decide : 0 < 1000)]

/-- Worked example: fibre 200, matrix 10, half fibre by volume
gives 105 gigapascals, the plain mean of the two values. -/
theorem composite_half_example :
    compositeModulusGPa 200 10 500 = 105 := rfl

/-- The two shares add back to the whole: fibre thousandths
plus matrix thousandths is 1000 whenever the fibre share is
at most the whole. -/
theorem composite_shares_sum {fibrePerMille : Nat}
    (h : fibrePerMille ≤ 1000) :
    fibrePerMille + (1000 - fibrePerMille) = 1000 := by omega

/-- Bounds: with fibre at least as stiff as the matrix and a
fibre share of at most the whole, the weighted sum times 1000
lies between the matrix and fibre values times 1000. -/
theorem composite_bounds {fibreGPa matrixGPa fibrePerMille : Nat}
    (hfm : matrixGPa ≤ fibreGPa) (hv : fibrePerMille ≤ 1000) :
    matrixGPa * 1000 ≤
      compositeModulusTimesThousand fibreGPa matrixGPa fibrePerMille ∧
    compositeModulusTimesThousand fibreGPa matrixGPa fibrePerMille ≤
      fibreGPa * 1000 := by
  unfold compositeModulusTimesThousand
  have hsum : fibrePerMille + (1000 - fibrePerMille) = 1000 := by omega
  constructor
  · calc matrixGPa * 1000
        = matrixGPa * fibrePerMille + matrixGPa * (1000 - fibrePerMille) := by
          rw [← Nat.mul_add, hsum]
    _ ≤ fibreGPa * fibrePerMille + matrixGPa * (1000 - fibrePerMille) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right fibrePerMille hfm) _
  · calc fibreGPa * fibrePerMille + matrixGPa * (1000 - fibrePerMille)
        ≤ fibreGPa * fibrePerMille + fibreGPa * (1000 - fibrePerMille) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hfm) _
    _ = fibreGPa * 1000 := by rw [← Nat.mul_add, hsum]

/-- More fibre never softens the composite when the fibre is
at least as stiff as the matrix, on the times 1000 scale. -/
theorem composite_mono_fibre {fibreGPa matrixGPa v1 v2 : Nat}
    (hfm : matrixGPa ≤ fibreGPa) (hv : v1 ≤ v2) (hv2 : v2 ≤ 1000) :
    compositeModulusTimesThousand fibreGPa matrixGPa v1 ≤
      compositeModulusTimesThousand fibreGPa matrixGPa v2 := by
  unfold compositeModulusTimesThousand
  have hr : 1000 - v1 = (1000 - v2) + (v2 - v1) := by omega
  calc fibreGPa * v1 + matrixGPa * (1000 - v1)
      = fibreGPa * v1 + matrixGPa * (1000 - v2) + matrixGPa * (v2 - v1) := by
        rw [hr, Nat.mul_add]; omega
  _ ≤ fibreGPa * v1 + matrixGPa * (1000 - v2) + fibreGPa * (v2 - v1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hfm) _
  _ = fibreGPa * v2 + matrixGPa * (1000 - v2) := by
      have hF : fibreGPa * v2
          = fibreGPa * v1 + fibreGPa * (v2 - v1) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hv]
      rw [hF]; omega

/-! ## Problem 26: Semiconductor carrier count

Rule: the carriers available for conduction in a semiconductor
come from thermal generation across the band gap plus any
dopant atoms added on purpose. The thermally generated
(intrinsic) count rises steeply with temperature, doubling at
each recorded temperature step in this model, while doping
adds a fixed count at every temperature. The total carrier
count is the sum, so it never falls as temperature or doping
rises. Counts are in recorded units of 10^10 per cubic
centimetre, with a base intrinsic count of 1 unit at step 0.
-/

/-- Intrinsic (thermal) carrier count at a temperature step:
1 unit at step 0, doubling at each step. -/
def intrinsicCarriers (tempStep : Nat) : Nat := 2 ^ tempStep

/-- Total carrier count: dopant carriers plus intrinsic. -/
def totalCarriers (dopant tempStep : Nat) : Nat :=
  dopant + intrinsicCarriers tempStep

/-- At step 0 the intrinsic count is exactly 1 unit. -/
theorem intrinsicCarriers_zero : intrinsicCarriers 0 = 1 := rfl

/-- Worked intrinsic values: 2 at step 1, 8 at step 3, and
32 at step 5, doubling at every step. -/
theorem intrinsicCarriers_examples :
    intrinsicCarriers 1 = 2 ∧ intrinsicCarriers 3 = 8 ∧
    intrinsicCarriers 5 = 32 := ⟨rfl, rfl, rfl⟩

/-- Each step exactly doubles the intrinsic count. -/
theorem intrinsicCarriers_step (tempStep : Nat) :
    intrinsicCarriers (tempStep + 1) = 2 * intrinsicCarriers tempStep := by
  unfold intrinsicCarriers
  rw [Nat.pow_succ]
  exact Nat.mul_comm _ _

/-- Hotter never means fewer intrinsic carriers. -/
theorem intrinsicCarriers_mono {t1 t2 : Nat} (h : t1 ≤ t2) :
    intrinsicCarriers t1 ≤ intrinsicCarriers t2 :=
  Nat.pow_le_pow_right (by decide) h

/-- The intrinsic count is always positive. -/
theorem intrinsicCarriers_pos (tempStep : Nat) :
    0 < intrinsicCarriers tempStep :=
  Nat.pow_pos (by decide)

/-- With no doping the total is the intrinsic count, and any
doping raises the total at the same temperature. -/
theorem totalCarriers_no_doping (tempStep : Nat) :
    totalCarriers 0 tempStep = intrinsicCarriers tempStep := by
  unfold totalCarriers
  simp

theorem totalCarriers_mono_dopant {d1 d2 tempStep : Nat}
    (h : d1 ≤ d2) :
    totalCarriers d1 tempStep ≤ totalCarriers d2 tempStep :=
  Nat.add_le_add_right h _

/-- Hotter never lowers the total count at fixed doping. -/
theorem totalCarriers_mono_temp {dopant t1 t2 : Nat} (h : t1 ≤ t2) :
    totalCarriers dopant t1 ≤ totalCarriers dopant t2 :=
  Nat.add_le_add_left (intrinsicCarriers_mono h) dopant

/-! ## Problem 27: Hall effect sign

Rule: a current in a magnetic field pushes the charge carriers
to one side, and the Hall voltage across the sample has the sign
of the carrier charge: positive for holes, negative for electrons.
The size of the Hall voltage grows with the current and the field
and falls with the carrier count and the sample thickness, but
its sign is fixed by the carrier kind alone. In recorded units
the drive is the positive size factor `current * field`, and the
signed Hall voltage is the carrier charge sign times that drive.
-/

inductive HallCarrier where
  | electron | hole
  deriving DecidableEq, Repr

/-- Charge sign of the carrier: electrons are negative, holes
are positive. -/
def carrierChargeSign : HallCarrier -> Int
  | .electron => -1
  | .hole => 1

/-- Signed Hall voltage in recorded units: the carrier charge
sign times the positive drive `current * field`. -/
def hallVoltage (carrier : HallCarrier) (current field : Nat) : Int :=
  carrierChargeSign carrier * (current * field : Int)

theorem electron_charge_sign : carrierChargeSign .electron = -1 := rfl

theorem hole_charge_sign : carrierChargeSign .hole = 1 := rfl

/-- Worked examples: drive 6 gives Hall voltage -6 for electrons
and 6 for holes, opposite signs at the same drive. -/
theorem hallVoltage_examples :
    hallVoltage .electron 2 3 = -6 ∧ hallVoltage .hole 2 3 = 6 :=
  ⟨rfl, rfl⟩

/-- With no current or no field there is no Hall voltage for
either carrier kind. -/
theorem hallVoltage_zero_drive (carrier : HallCarrier) :
    hallVoltage carrier 0 5 = 0 ∧ hallVoltage carrier 5 0 = 0 := by
  cases carrier <;> decide

/-- The sign rule for electrons: any positive drive gives a
negative Hall voltage. -/
theorem hallVoltage_electron_neg {current field : Nat}
    (hc : 0 < current) (hf : 0 < field) :
    hallVoltage .electron current field < 0 := by
  have h : (0 : Int) < (current * field : Int) := by
    exact_mod_cast Nat.mul_pos hc hf
  have heq : hallVoltage .electron current field =
      -((current * field : Nat) : Int) := by
    simp [hallVoltage, carrierChargeSign]
  rw [heq]
  omega

/-- The sign rule for holes: any positive drive gives a positive
Hall voltage. -/
theorem hallVoltage_hole_pos {current field : Nat}
    (hc : 0 < current) (hf : 0 < field) :
    0 < hallVoltage .hole current field := by
  have h : (0 : Int) < (current * field : Int) := by
    exact_mod_cast Nat.mul_pos hc hf
  have heq : hallVoltage .hole current field =
      ((current * field : Nat) : Int) := by
    simp [hallVoltage, carrierChargeSign]
  rw [heq]
  omega

/-- The two carrier kinds always give opposite Hall voltages at
the same drive: the electron value is the negative of the hole
value. -/
theorem hallVoltage_opposite (current field : Nat) :
    hallVoltage .electron current field =
      -hallVoltage .hole current field := by
  unfold hallVoltage carrierChargeSign
  simp

/-! ## Problem 28: Thermal conductivity from carriers

Rule: charge carriers also carry heat, so the carrier part of
the thermal conductivity rises with the carrier count: each
carrier carries heat in proportion to the temperature step, and
the total is the carrier count times the per carrier step rate.
No carriers means no carrier heat conduction, and more carriers
or a larger temperature step never lowers the carrier thermal
conductivity. Values are in recorded units.
-/

/-- Carrier thermal conductivity in recorded units: carrier
count times the temperature step. -/
def carrierThermalConductivity (carriers tempStep : Nat) : Nat :=
  carriers * tempStep

/-- No carriers, no carrier heat conduction, at any step. -/
theorem carrierThermal_zero_carriers (tempStep : Nat) :
    carrierThermalConductivity 0 tempStep = 0 := by
  unfold carrierThermalConductivity
  simp

/-- At step zero there is no carrier heat conduction either. -/
theorem carrierThermal_zero_step (carriers : Nat) :
    carrierThermalConductivity carriers 0 = 0 := by
  unfold carrierThermalConductivity
  simp

/-- Worked values: 10 carriers give 10 at step 1, 30 at step 3,
and 5 carriers give 15 at step 3. -/
theorem carrierThermal_examples :
    carrierThermalConductivity 10 1 = 10 ∧
    carrierThermalConductivity 10 3 = 30 ∧
    carrierThermalConductivity 5 3 = 15 := ⟨rfl, rfl, rfl⟩

/-- More carriers never lowers the carrier thermal conductivity
at the same temperature step. -/
theorem carrierThermal_mono_carriers {c1 c2 tempStep : Nat}
    (h : c1 ≤ c2) :
    carrierThermalConductivity c1 tempStep ≤
      carrierThermalConductivity c2 tempStep :=
  Nat.mul_le_mul_right tempStep h

/-- A larger temperature step never lowers the carrier thermal
conductivity at the same carrier count. -/
theorem carrierThermal_mono_step {carriers t1 t2 : Nat} (h : t1 ≤ t2) :
    carrierThermalConductivity carriers t1 ≤
      carrierThermalConductivity carriers t2 :=
  Nat.mul_le_mul_left carriers h

/-- Positive carriers at a positive step conduct heat at a
positive rate. -/
theorem carrierThermal_pos {carriers tempStep : Nat}
    (hc : 0 < carriers) (ht : 0 < tempStep) :
    0 < carrierThermalConductivity carriers tempStep :=
  Nat.mul_pos hc ht

/-- Doubling the carrier count doubles the carrier thermal
conductivity: the carrier part is linear in the count. -/
theorem carrierThermal_double_carriers (carriers tempStep : Nat) :
    carrierThermalConductivity (carriers + carriers) tempStep =
      carrierThermalConductivity carriers tempStep +
        carrierThermalConductivity carriers tempStep := by
  unfold carrierThermalConductivity
  rw [Nat.add_mul]

/-! ## Problem 29: Superconductor zero resistance state

Rule: below its critical temperature a superconductor carries
current with exactly zero resistance: the superconducting state.
At or above the critical temperature it is in the normal state
and has its normal resistance. So a current through the
superconducting state has no voltage drop and loses no power,
while the same current in the normal state does. Temperatures
and resistances are in recorded units.
-/

/-- Resistance in recorded units: zero below the critical
temperature, the normal resistance at or above it. -/
def superconductorResistance (normalResistance temp critical : Nat) : Nat :=
  if temp < critical then 0 else normalResistance

/-- The sample is in the superconducting state exactly when its
temperature is below the critical temperature. -/
def isSuperconducting (temp critical : Nat) : Prop :=
  temp < critical

/-- Voltage drop in recorded units: current times resistance. -/
def superconductorVoltageDrop (current normalResistance temp critical : Nat) :
    Nat :=
  current * superconductorResistance normalResistance temp critical

theorem isSuperconducting_example : isSuperconducting 3 5 := by
  unfold isSuperconducting
  decide

theorem not_superconducting_at_critical : ¬ isSuperconducting 5 5 := by
  unfold isSuperconducting
  decide

/-- Worked values: normal resistance 10 is 0 at temperature 3
with critical temperature 5, and 10 at temperature 5 and 7. -/
theorem superconductorResistance_examples :
    superconductorResistance 10 3 5 = 0 ∧
    superconductorResistance 10 5 5 = 10 ∧
    superconductorResistance 10 7 5 = 10 := ⟨rfl, rfl, rfl⟩

/-- The zero resistance rule: in the superconducting state the
resistance is zero, whatever the normal resistance is. -/
theorem superconductorResistance_zero_below {normalResistance temp critical : Nat}
    (h : temp < critical) :
    superconductorResistance normalResistance temp critical = 0 := by
  unfold superconductorResistance
  simp [h]

/-- At or above the critical temperature the resistance is the
normal resistance. -/
theorem superconductorResistance_normal_above
    {normalResistance temp critical : Nat} (h : critical ≤ temp) :
    superconductorResistance normalResistance temp critical =
      normalResistance := by
  have h2 : ¬ temp < critical := by omega
  unfold superconductorResistance
  simp [h2]

/-- In the superconducting state any current has zero voltage
drop: no resistance means nothing is lost along the sample. -/
theorem superconductorVoltageDrop_zero_below
    {current normalResistance temp critical : Nat} (h : temp < critical) :
    superconductorVoltageDrop current normalResistance temp critical = 0 := by
  unfold superconductorVoltageDrop
  rw [superconductorResistance_zero_below h, Nat.mul_zero]

/-- The resistance never exceeds the normal resistance: the
superconducting state only removes resistance, it never adds. -/
theorem superconductorResistance_le_normal
    (normalResistance temp critical : Nat) :
    superconductorResistance normalResistance temp critical ≤
      normalResistance := by
  unfold superconductorResistance
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

/-! ## Problem 30: Magnetoresistance change

Rule: the resistance of a sample changes when a magnetic field
is applied: magnetoresistance. In the recorded step model for
ordinary magnetoresistance the change grows with the square of
the field step and in proportion to the zero field resistance,
so there is no change with no field, the change never lowers
the resistance, and each extra field step adds more change
than the last. Resistances are in recorded units.
-/

/-- Resistance change in recorded units: the zero field
resistance times the square of the field step. -/
def magnetoresistanceChange (zeroFieldResistance fieldStep : Nat) : Nat :=
  zeroFieldResistance * (fieldStep * fieldStep)

/-- Total resistance in the field: the zero field resistance
plus the magnetoresistance change. -/
def resistanceInField (zeroFieldResistance fieldStep : Nat) : Nat :=
  zeroFieldResistance + magnetoresistanceChange zeroFieldResistance fieldStep

/-- No field, no change, whatever the zero field resistance. -/
theorem magnetoresistanceChange_zero_field (zeroFieldResistance : Nat) :
    magnetoresistanceChange zeroFieldResistance 0 = 0 := by
  unfold magnetoresistanceChange
  simp

/-- No zero field resistance, no change, at any field step. -/
theorem magnetoresistanceChange_zero_resistance (fieldStep : Nat) :
    magnetoresistanceChange 0 fieldStep = 0 := by
  unfold magnetoresistanceChange
  simp

/-- Worked values at zero field resistance 10: the change is
10 at field step 1, 40 at step 2, and 90 at step 3, so the
total resistance at step 2 is 50. -/
theorem magnetoresistance_examples :
    magnetoresistanceChange 10 1 = 10 ∧
    magnetoresistanceChange 10 2 = 40 ∧
    magnetoresistanceChange 10 3 = 90 ∧
    resistanceInField 10 2 = 50 := ⟨rfl, rfl, rfl, rfl⟩

/-- A larger field step never gives a smaller change at the
same zero field resistance. -/
theorem magnetoresistanceChange_mono_field
    {zeroFieldResistance f1 f2 : Nat} (h : f1 ≤ f2) :
    magnetoresistanceChange zeroFieldResistance f1 ≤
      magnetoresistanceChange zeroFieldResistance f2 := by
  unfold magnetoresistanceChange
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)

/-- A larger zero field resistance never gives a smaller change
at the same field step. -/
theorem magnetoresistanceChange_mono_resistance {r1 r2 fieldStep : Nat}
    (h : r1 ≤ r2) :
    magnetoresistanceChange r1 fieldStep ≤
      magnetoresistanceChange r2 fieldStep :=
  Nat.mul_le_mul_right _ h

/-- The field never lowers the resistance: the total in the
field is at least the zero field resistance. -/
theorem resistanceInField_ge_zeroField (zeroFieldResistance fieldStep : Nat) :
    zeroFieldResistance ≤
      resistanceInField zeroFieldResistance fieldStep :=
  Nat.le_add_right _ _

/-- Positive zero field resistance at a positive field step
gives a positive change. -/
theorem magnetoresistanceChange_pos {zeroFieldResistance fieldStep : Nat}
    (hr : 0 < zeroFieldResistance) (hf : 0 < fieldStep) :
    0 < magnetoresistanceChange zeroFieldResistance fieldStep :=
  Nat.mul_pos hr (Nat.mul_pos hf hf)

/-- The field effect accelerates: the gain from step 1 to step 2
(30 at resistance 10) exceeds the gain from step 0 to step 1
(10 at resistance 10). -/
theorem magnetoresistanceChange_accelerates :
    magnetoresistanceChange 10 1 - magnetoresistanceChange 10 0 <
      magnetoresistanceChange 10 2 - magnetoresistanceChange 10 1 := by
  decide

/-! ## Problem 31: Hysteresis loop area meaning

Rule: cycling a magnet around its hysteresis loop costs energy.
The area enclosed by the loop is exactly the energy dissipated
as heat per cycle, per unit volume of material. In the recorded
rectangular loop model the area is the field width of the loop
times its magnetisation height, so a wider or taller loop wastes
more energy each cycle, a loop of zero width wastes nothing,
and the loss over many cycles is the per cycle area times the
number of cycles. Values are in recorded units.
-/

/-- Loop area in recorded units: field width times magnetisation
height of the recorded rectangular loop. -/
def hysteresisLoopArea (fieldWidth magHeight : Nat) : Nat :=
  fieldWidth * magHeight

/-- Energy dissipated per cycle, per unit volume: by the area
meaning of the loop, this is the loop area itself. -/
def hysteresisEnergyPerCycle (fieldWidth magHeight : Nat) : Nat :=
  hysteresisLoopArea fieldWidth magHeight

/-- Total energy dissipated over a number of cycles. -/
def hysteresisTotalLoss (cycles fieldWidth magHeight : Nat) : Nat :=
  cycles * hysteresisLoopArea fieldWidth magHeight

/-- Worked example: a loop of width 4 and height 3 encloses an
area of 12, so each cycle dissipates 12 units of energy. -/
theorem hysteresisLoopArea_example :
    hysteresisLoopArea 4 3 = 12 ∧ hysteresisEnergyPerCycle 4 3 = 12 :=
  ⟨rfl, rfl⟩

/-- A loop of zero width encloses no area and wastes no energy,
whatever its height. -/
theorem hysteresisLoopArea_zero_width (magHeight : Nat) :
    hysteresisLoopArea 0 magHeight = 0 := by
  unfold hysteresisLoopArea
  simp

/-- A loop of zero height encloses no area either. -/
theorem hysteresisLoopArea_zero_height (fieldWidth : Nat) :
    hysteresisLoopArea fieldWidth 0 = 0 := by
  unfold hysteresisLoopArea
  simp

/-- A wider loop never encloses a smaller area at the same
height: soft magnets use narrow loops to cut the loss. -/
theorem hysteresisLoopArea_mono_width {w1 w2 magHeight : Nat}
    (h : w1 ≤ w2) :
    hysteresisLoopArea w1 magHeight ≤ hysteresisLoopArea w2 magHeight :=
  Nat.mul_le_mul_right magHeight h

/-- A taller loop never encloses a smaller area at the same
width. -/
theorem hysteresisLoopArea_mono_height {fieldWidth h1 h2 : Nat}
    (h : h1 ≤ h2) :
    hysteresisLoopArea fieldWidth h1 ≤ hysteresisLoopArea fieldWidth h2 :=
  Nat.mul_le_mul_left fieldWidth h

/-- A loop with positive width and height dissipates a positive
energy every cycle. -/
theorem hysteresisEnergyPerCycle_pos {fieldWidth magHeight : Nat}
    (hw : 0 < fieldWidth) (hh : 0 < magHeight) :
    0 < hysteresisEnergyPerCycle fieldWidth magHeight :=
  Nat.mul_pos hw hh

/-- The loss adds up by cycles: 5 cycles of the worked loop
dissipate 60, and no cycles dissipate nothing. -/
theorem hysteresisTotalLoss_examples :
    hysteresisTotalLoss 5 4 3 = 60 ∧ hysteresisTotalLoss 0 4 3 = 0 :=
  ⟨rfl, rfl⟩

/-- Doubling the loop width doubles the per cycle loss: the
area, and so the wasted energy, is linear in the width. -/
theorem hysteresisLoopArea_double_width (fieldWidth magHeight : Nat) :
    hysteresisLoopArea (fieldWidth + fieldWidth) magHeight =
      hysteresisLoopArea fieldWidth magHeight +
        hysteresisLoopArea fieldWidth magHeight := by
  unfold hysteresisLoopArea
  rw [Nat.add_mul]

/-! ## Problem 32: Curie temperature order

Rule: a ferromagnet keeps its spontaneous magnetisation only
below its Curie temperature. Above that temperature thermal
motion destroys the order and the material is paramagnetic.
Each material has its own Curie temperature, in kelvin here:
gadolinium 294, nickel 627, iron 1043, and cobalt 1388, the
highest of the four. So at one fixed temperature some of these
materials are still ferromagnetic while others are not.
-/

inductive MagneticMaterial where
  | iron | cobalt | nickel | gadolinium
  deriving DecidableEq, Repr

/-- Curie temperature of each material, in kelvin. -/
def curieTempK : MagneticMaterial -> Nat
  | .iron => 1043
  | .cobalt => 1388
  | .nickel => 627
  | .gadolinium => 294

/-- The material is ferromagnetic exactly when its temperature
is below its Curie temperature. -/
def isFerromagnetic (m : MagneticMaterial) (tempK : Nat) : Prop :=
  tempK < curieTempK m

theorem iron_curie : curieTempK .iron = 1043 := rfl

theorem cobalt_curie : curieTempK .cobalt = 1388 := rfl

theorem nickel_curie : curieTempK .nickel = 627 := rfl

theorem gadolinium_curie : curieTempK .gadolinium = 294 := rfl

/-- The Curie order: cobalt highest, then iron, then nickel,
then gadolinium lowest. -/
theorem curieTemp_order :
    curieTempK .gadolinium < curieTempK .nickel ∧
    curieTempK .nickel < curieTempK .iron ∧
    curieTempK .iron < curieTempK .cobalt := by
  decide

/-- Cobalt has the highest Curie temperature of the four: no
listed material orders magnetically above it. -/
theorem curieTemp_at_most_cobalt (m : MagneticMaterial) :
    curieTempK m ≤ curieTempK .cobalt := by
  cases m <;> decide

/-- At 200 kelvin all four materials are below their Curie
temperatures, so all four are ferromagnetic. -/
theorem all_ferromagnetic_at_200 (m : MagneticMaterial) :
    isFerromagnetic m 200 := by
  cases m <;> unfold isFerromagnetic curieTempK <;> decide

/-- At 1000 kelvin iron is still ferromagnetic but nickel is
not: the same temperature falls on different sides of the two
Curie points. -/
theorem curie_split_at_1000 :
    isFerromagnetic .iron 1000 ∧ ¬ isFerromagnetic .nickel 1000 := by
  constructor <;> unfold isFerromagnetic curieTempK <;> decide

/-- At its own Curie temperature a material is no longer
ferromagnetic: the order is lost at the point itself. -/
theorem not_ferromagnetic_at_curie (m : MagneticMaterial) :
    ¬ isFerromagnetic m (curieTempK m) := by
  unfold isFerromagnetic
  exact Nat.lt_irrefl _

/-- Below the Curie point stays below it when the temperature
falls further: cooling never destroys the magnetic order. -/
theorem ferromagnetic_of_cooler {m : MagneticMaterial} {t1 t2 : Nat}
    (h : isFerromagnetic m t2) (hle : t1 ≤ t2) :
    isFerromagnetic m t1 :=
  Nat.lt_of_le_of_lt hle h

/-! ## Problem 33: Domain wall motion

Rule: a magnetic field pushes a domain wall, moving the boundary
between domains so the domain aligned with the field grows. The
wall does not move until the field passes the pinning threshold
set by defects in the material. Past the threshold the wall
displacement grows with the excess field and with time: in this
recorded step model the displacement is the excess of the field
over the pinning field, times the number of time steps. The
pinning field here is 5 recorded units.
-/

/-- Pinning field, in recorded units: fields at or below this
value cannot move the wall. -/
def wallPinningField : Nat := 5

/-- Wall displacement in recorded units after `steps` time
steps under a field: the excess field times the steps, with
natural subtraction giving zero at or below the pinning field. -/
def wallDisplacement (field steps : Nat) : Nat :=
  (field - wallPinningField) * steps

/-- Wall position after the motion: the start position plus the
displacement. -/
def wallPosition (start field steps : Nat) : Nat :=
  start + wallDisplacement field steps

theorem wallPinningField_value : wallPinningField = 5 := rfl

/-- At the pinning field the wall does not move, however long
the field is applied. -/
theorem wallDisplacement_at_pinning (steps : Nat) :
    wallDisplacement wallPinningField steps = 0 := by
  unfold wallDisplacement wallPinningField
  simp

/-- Below the pinning field the wall does not move either:
defects hold it in place. -/
theorem wallDisplacement_below_pinning {field steps : Nat}
    (h : field ≤ wallPinningField) :
    wallDisplacement field steps = 0 := by
  unfold wallDisplacement
  have h2 : field - wallPinningField = 0 := by omega
  rw [h2, Nat.zero_mul]

/-- Worked values: field 8 for 4 steps moves the wall 12, and
field 15 for 2 steps moves it 20. -/
theorem wallDisplacement_examples :
    wallDisplacement 8 4 = 12 ∧ wallDisplacement 15 2 = 20 :=
  ⟨rfl, rfl⟩

/-- A stronger field never moves the wall less in the same
time. -/
theorem wallDisplacement_mono_field {f1 f2 steps : Nat} (h : f1 ≤ f2) :
    wallDisplacement f1 steps ≤ wallDisplacement f2 steps :=
  Nat.mul_le_mul_right steps (Nat.sub_le_sub_right h _)

/-- More time under the same field never moves the wall less. -/
theorem wallDisplacement_mono_steps {field s1 s2 : Nat} (h : s1 ≤ s2) :
    wallDisplacement field s1 ≤ wallDisplacement field s2 :=
  Nat.mul_le_mul_left _ h

/-- Past the pinning field, a positive time gives a positive
displacement: the favoured domain really grows. -/
theorem wallDisplacement_pos {field steps : Nat}
    (hf : wallPinningField < field) (hs : 0 < steps) :
    0 < wallDisplacement field steps := by
  unfold wallDisplacement wallPinningField at *
  exact Nat.mul_pos (by omega) hs

/-- The wall only moves forward from its start: its position
never falls behind the start position. -/
theorem wallPosition_ge_start (start field steps : Nat) :
    start ≤ wallPosition start field steps :=
  Nat.le_add_right start _

/-! ## Problem 34: Polymer chain length averages

Rule: a polymer sample holds chains of many lengths, so its
chain length is stated as an average, and there are two standard
averages. The number average counts every chain equally. The
weight average weights each chain by its own length, so long
chains count more and the weight average is never below the
number average. Their ratio, the polydispersity, is 1 exactly
for a uniform sample and above 1 for a mixed sample. This
recorded model uses two chain lengths in equal numbers: the
number average is the plain mean of the two lengths, and the
weight average is the sum of their squares over their sum.
Lengths are in recorded units.
-/

/-- Number average chain length for two lengths in equal
numbers: the plain mean, every chain counted equally. -/
def numberAverageLength (x y : Nat) : Nat := (x + y) / 2

/-- Weight average chain length for two lengths in equal
numbers: each length weighted by itself, so the sum of the
squares over the sum of the lengths. -/
def weightAverageLength (x y : Nat) : Nat := (x * x + y * y) / (x + y)

/-- Polydispersity in thousandths: the weight average times
1000, divided by the number average. -/
def polydispersityPerMille (x y : Nat) : Nat :=
  weightAverageLength x y * 1000 / numberAverageLength x y

/-- Worked values for lengths 10 and 30: the number average is
20, and the weight average is 25, pulled up by the long chain. -/
theorem polymerAverages_example :
    numberAverageLength 10 30 = 20 ∧ weightAverageLength 10 30 = 25 :=
  ⟨rfl, rfl⟩

/-- The weight average sits above the number average in the
worked mixed sample: long chains count more by weight. -/
theorem weight_ge_number_example :
    numberAverageLength 10 30 ≤ weightAverageLength 10 30 := by
  decide

/-- For a uniform sample both averages equal the common length:
lengths 10 and 10 average to 10 either way. -/
theorem polymerAverages_uniform_example :
    numberAverageLength 10 10 = 10 ∧ weightAverageLength 10 10 = 10 :=
  ⟨rfl, rfl⟩

/-- The number average is symmetric: the order the two lengths
are listed in does not change it. -/
theorem numberAverageLength_symm (x y : Nat) :
    numberAverageLength x y = numberAverageLength y x := by
  unfold numberAverageLength
  rw [Nat.add_comm x y]

/-- The weight average is symmetric too. -/
theorem weightAverageLength_symm (x y : Nat) :
    weightAverageLength x y = weightAverageLength y x := by
  unfold weightAverageLength
  rw [Nat.add_comm x y, Nat.add_comm (x * x) (y * y)]

/-- A uniform sample of any length has that length as its
number average. -/
theorem numberAverageLength_uniform (x : Nat) :
    numberAverageLength x x = x := by
  unfold numberAverageLength
  omega

/-- The number average lies between the two lengths: it never
goes below the shorter length. -/
theorem numberAverageLength_ge_min {x y : Nat} (h : x ≤ y) :
    x ≤ numberAverageLength x y := by
  unfold numberAverageLength
  omega

/-- And it never goes above the longer length. -/
theorem numberAverageLength_le_max {x y : Nat} (h : x ≤ y) :
    numberAverageLength x y ≤ y := by
  unfold numberAverageLength
  omega

/-- Polydispersity of the worked mixed sample is 1250
thousandths, above 1, while the uniform sample gives exactly
1000 thousandths, the value 1. -/
theorem polydispersity_examples :
    polydispersityPerMille 10 30 = 1250 ∧
    polydispersityPerMille 10 10 = 1000 := ⟨rfl, rfl⟩

/-! ## Problem 35: Glass transition step

Rule: an amorphous polymer is glassy and stiff below its glass
transition temperature `Tg` and rubbery above it. At `Tg` the
heat capacity steps up, because past the transition whole chain
segments can move and take up heat, while below it only the
atoms vibrate. There is no latent heat and no sharp melting:
the step is in the heat capacity, not in the volume. In this
recorded model `Tg` is 100 degrees C (the polystyrene value),
the glassy heat capacity is 30 recorded units, and the rubbery
heat capacity is 50 recorded units.
-/

/-- Glass transition temperature, in degrees C. -/
def glassTransitionTempC : Nat := 100

/-- The polymer is glassy exactly when its temperature is
below the glass transition temperature. -/
def isGlassy (tempC : Nat) : Prop :=
  tempC < glassTransitionTempC

/-- Heat capacity in recorded units: 30 below the transition
and 50 at or above it, a step up at `Tg`. -/
def heatCapacityStep (tempC : Nat) : Nat :=
  if tempC < glassTransitionTempC then 30 else 50

theorem glassTransition_value : glassTransitionTempC = 100 := rfl

theorem glassy_example : isGlassy 50 := by
  unfold isGlassy glassTransitionTempC
  decide

/-- At the transition temperature itself the polymer is no
longer glassy: the rubbery side starts at `Tg`. -/
theorem not_glassy_at_transition : ¬ isGlassy glassTransitionTempC := by
  unfold isGlassy
  exact Nat.lt_irrefl _

/-- Worked values: the heat capacity is 30 at 50 degrees and
50 at 150 degrees. -/
theorem heatCapacityStep_examples :
    heatCapacityStep 50 = 30 ∧ heatCapacityStep 150 = 50 := ⟨rfl, rfl⟩

/-- Below the transition the heat capacity is the glassy
value, whatever the exact temperature. -/
theorem heatCapacityStep_below {tempC : Nat}
    (h : tempC < glassTransitionTempC) :
    heatCapacityStep tempC = 30 := by
  unfold heatCapacityStep
  simp [h]

/-- At or above the transition the heat capacity is the
rubbery value. -/
theorem heatCapacityStep_above {tempC : Nat}
    (h : glassTransitionTempC ≤ tempC) :
    heatCapacityStep tempC = 50 := by
  have h2 : ¬ tempC < glassTransitionTempC := by omega
  unfold heatCapacityStep
  simp [h2]

/-- The step is up, not down: the rubbery heat capacity is
strictly above the glassy one. -/
theorem heatCapacityStep_up :
    heatCapacityStep 50 < heatCapacityStep 150 := by
  decide

/-- The heat capacity never exceeds the rubbery value and
never falls below the glassy value: it takes only the two
step values. -/
theorem heatCapacityStep_bounds (tempC : Nat) :
    30 ≤ heatCapacityStep tempC ∧ heatCapacityStep tempC ≤ 50 := by
  unfold heatCapacityStep
  split <;> decide

/-- Heating through the transition never lowers the heat
capacity in the worked step across `Tg`. -/
theorem heatCapacityStep_step_gain :
    heatCapacityStep (glassTransitionTempC + 1) -
      heatCapacityStep (glassTransitionTempC - 1) = 20 := by
  decide

/-! ## Problem 36: Rubber elasticity from entropy

Rule: rubber resists stretching for an entropy reason, not an
energy reason. A stretched chain has fewer shapes it can take,
so stretching lowers its entropy, and the retractive force is
the push back toward the high entropy coiled state. The force
therefore rises with temperature (hotter chains push back
harder, the opposite of a metal spring) and with the stretch.
In this recorded model the entropy drop is 10 recorded units
per unit of stretch, and the retractive force is the
temperature step times the stretch.
-/

/-- Entropy drop in recorded units for a stretch: 10 units
per unit of stretch, since each unit rules out more shapes. -/
def rubberEntropyDrop (stretch : Nat) : Nat := 10 * stretch

/-- Retractive force in recorded units: temperature step
times stretch, the entropic force law. -/
def rubberRetractiveForce (tempStep stretch : Nat) : Nat :=
  tempStep * stretch

/-- No stretch, no entropy drop and no force. -/
theorem rubber_zero_stretch (tempStep : Nat) :
    rubberEntropyDrop 0 = 0 ∧ rubberRetractiveForce tempStep 0 = 0 := by
  constructor
  · unfold rubberEntropyDrop
    simp
  · unfold rubberRetractiveForce
    simp

/-- At temperature step 0 there is no force either: with no
thermal motion there is no push back to the coiled state. -/
theorem rubber_zero_temp (stretch : Nat) :
    rubberRetractiveForce 0 stretch = 0 := by
  unfold rubberRetractiveForce
  simp

/-- Worked values: a stretch of 3 drops the entropy by 30,
and at temperature step 3 a stretch of 4 gives a force of 12. -/
theorem rubber_examples :
    rubberEntropyDrop 3 = 30 ∧ rubberRetractiveForce 3 4 = 12 :=
  ⟨rfl, rfl⟩

/-- More stretch never drops the entropy less. -/
theorem rubberEntropyDrop_mono {s1 s2 : Nat} (h : s1 ≤ s2) :
    rubberEntropyDrop s1 ≤ rubberEntropyDrop s2 :=
  Nat.mul_le_mul_left 10 h

/-- Hotter never weakens the force at the same stretch: the
sign of the temperature effect is the entropic signature. -/
theorem rubberForce_mono_temp {t1 t2 stretch : Nat} (h : t1 ≤ t2) :
    rubberRetractiveForce t1 stretch ≤ rubberRetractiveForce t2 stretch :=
  Nat.mul_le_mul_right stretch h

/-- More stretch never weakens the force at the same
temperature step. -/
theorem rubberForce_mono_stretch {tempStep s1 s2 : Nat} (h : s1 ≤ s2) :
    rubberRetractiveForce tempStep s1 ≤
      rubberRetractiveForce tempStep s2 :=
  Nat.mul_le_mul_left tempStep h

/-- A positive stretch at a positive temperature step gives
a positive retractive force and a positive entropy drop. -/
theorem rubber_pos {tempStep stretch : Nat}
    (ht : 0 < tempStep) (hs : 0 < stretch) :
    0 < rubberRetractiveForce tempStep stretch ∧
    0 < rubberEntropyDrop stretch :=
  ⟨Nat.mul_pos ht hs, Nat.mul_pos (by decide) hs⟩

/-- Doubling the stretch doubles the force at a fixed
temperature step. -/
theorem rubberForce_double_stretch (tempStep stretch : Nat) :
    rubberRetractiveForce tempStep (stretch + stretch) =
      rubberRetractiveForce tempStep stretch +
        rubberRetractiveForce tempStep stretch := by
  unfold rubberRetractiveForce
  rw [Nat.mul_add]

/-! ## Problem 37: Crosslink density and stiffness

Rule: crosslinks tie the polymer chains into one network, and
the network stiffness is set by how many crosslinks there are.
Rubber elasticity theory gives the shear modulus as the
crosslink density times the thermal factor, `G = nu * R * T`
in textbook form: double the crosslink density and the rubber
is twice as stiff, with no crosslinks there is no network and
no rubber stiffness at all, only a flowing liquid. In this
recorded model the modulus is the crosslink density times the
temperature step, in recorded units.
-/

/-- Shear modulus in recorded units: crosslink density times
the temperature step, the `G = nu * R * T` form. -/
def crosslinkModulus (density tempStep : Nat) : Nat :=
  density * tempStep

/-- Total stiffness of a piece in recorded units: the modulus
times the number of recorded volume units. -/
def crosslinkStiffness (density tempStep volume : Nat) : Nat :=
  crosslinkModulus density tempStep * volume

/-- No crosslinks, no network modulus, at any temperature
step: the uncrosslinked polymer flows. -/
theorem crosslinkModulus_zero_density (tempStep : Nat) :
    crosslinkModulus 0 tempStep = 0 := by
  unfold crosslinkModulus
  simp

/-- Worked values: density 2 at step 3 gives a modulus of 6,
and density 4 at step 3 gives 12, exactly double. -/
theorem crosslinkModulus_examples :
    crosslinkModulus 2 3 = 6 ∧ crosslinkModulus 4 3 = 12 := ⟨rfl, rfl⟩

/-- More crosslinks never soften the network at the same
temperature step. -/
theorem crosslinkModulus_mono_density {d1 d2 tempStep : Nat}
    (h : d1 ≤ d2) :
    crosslinkModulus d1 tempStep ≤ crosslinkModulus d2 tempStep :=
  Nat.mul_le_mul_right tempStep h

/-- A larger temperature step never lowers the modulus at
the same crosslink density. -/
theorem crosslinkModulus_mono_temp {density t1 t2 : Nat} (h : t1 ≤ t2) :
    crosslinkModulus density t1 ≤ crosslinkModulus density t2 :=
  Nat.mul_le_mul_left density h

/-- Positive density at a positive temperature step gives a
positive modulus: the network really resists. -/
theorem crosslinkModulus_pos {density tempStep : Nat}
    (hd : 0 < density) (ht : 0 < tempStep) :
    0 < crosslinkModulus density tempStep :=
  Nat.mul_pos hd ht

/-- Doubling the crosslink density doubles the modulus at a
fixed temperature step: stiffness is linear in density. -/
theorem crosslinkModulus_double_density (density tempStep : Nat) :
    crosslinkModulus (density + density) tempStep =
      crosslinkModulus density tempStep +
        crosslinkModulus density tempStep := by
  unfold crosslinkModulus
  rw [Nat.add_mul]

/-- The stiffness scales with the piece as well: two volume
units of the worked network give a stiffness of 12. -/
theorem crosslinkStiffness_example :
    crosslinkStiffness 2 3 2 = 12 := rfl

/-! ## Problem 38: Alloy strengthening routes

Rule: a pure metal is soft because dislocations move easily,
and each strengthening route works by putting obstacles in
their way. Solid solution atoms strain the lattice, fine
precipitates block the slip planes, small grains stop
dislocations at the boundaries (the Hall Petch route), and
prior cold work tangles dislocations against each other. Each
route adds its own increment to the yield strength on top of
the base metal, so a strengthened alloy is never weaker than
its base, and in this recorded table precipitation is the
strongest single route. Increments are in megapascals.
-/

inductive StrengtheningRoute where
  | solidSolution | precipitation | grainRefinement | workHardening
  deriving DecidableEq, Repr

/-- Yield strength increment of each route, in megapascals. -/
def strengtheningIncrementMPa : StrengtheningRoute -> Nat
  | .solidSolution => 50
  | .precipitation => 150
  | .grainRefinement => 80
  | .workHardening => 100

/-- Yield strength of the alloy after one route: the base
yield strength plus that route's increment. -/
def strengthenedYieldMPa (baseMPa : Nat) (route : StrengtheningRoute) :
    Nat :=
  baseMPa + strengtheningIncrementMPa route

theorem solidSolution_increment :
    strengtheningIncrementMPa .solidSolution = 50 := rfl

theorem precipitation_increment :
    strengtheningIncrementMPa .precipitation = 150 := rfl

theorem grainRefinement_increment :
    strengtheningIncrementMPa .grainRefinement = 80 := rfl

theorem workHardening_increment :
    strengtheningIncrementMPa .workHardening = 100 := rfl

/-- The route order in this table: precipitation strongest,
then work hardening, then grain refinement, then solid
solution. -/
theorem strengtheningIncrement_order :
    strengtheningIncrementMPa .solidSolution <
      strengtheningIncrementMPa .grainRefinement ∧
    strengtheningIncrementMPa .grainRefinement <
      strengtheningIncrementMPa .workHardening ∧
    strengtheningIncrementMPa .workHardening <
      strengtheningIncrementMPa .precipitation := by
  decide

/-- Precipitation is the strongest single route here: no
route's increment exceeds it. -/
theorem strengtheningIncrement_at_most_precipitation
    (route : StrengtheningRoute) :
    strengtheningIncrementMPa route ≤
      strengtheningIncrementMPa .precipitation := by
  cases route <;> decide

/-- Every route has a positive increment: each one really
does put obstacles in the way of dislocations. -/
theorem strengtheningIncrement_pos (route : StrengtheningRoute) :
    0 < strengtheningIncrementMPa route := by
  cases route <;> decide

/-- Worked example: a base of 200 megapascals strengthened by
precipitation yields at 350 megapascals. -/
theorem strengthenedYield_example :
    strengthenedYieldMPa 200 .precipitation = 350 := rfl

/-- Strengthening never weakens: the strengthened yield is
at least the base yield, for every route. -/
theorem strengthenedYield_ge_base (baseMPa : Nat)
    (route : StrengtheningRoute) :
    baseMPa ≤ strengthenedYieldMPa baseMPa route :=
  Nat.le_add_right baseMPa _

/-- A stronger base gives a stronger alloy under the same
route: the increment adds on top, it does not replace. -/
theorem strengthenedYield_mono_base {b1 b2 : Nat}
    (h : b1 ≤ b2) (route : StrengtheningRoute) :
    strengthenedYieldMPa b1 route ≤ strengthenedYieldMPa b2 route :=
  Nat.add_le_add_right h _

/-- At the same base, precipitation beats every other route:
its strengthened yield is at least any other route's. -/
theorem strengthenedYield_precipitation_max (baseMPa : Nat)
    (route : StrengtheningRoute) :
    strengthenedYieldMPa baseMPa route ≤
      strengthenedYieldMPa baseMPa .precipitation :=
  Nat.add_le_add_left
    (strengtheningIncrement_at_most_precipitation route) baseMPa

/-! ## Problem 39: Corrosion cell potential

Rule: when two metals touch in an electrolyte they form a
corrosion cell. Each metal has a standard electrode potential,
and the cell potential is the cathode potential minus the anode
potential: `E_cell = E_cathode - E_anode`. The metal with the
lower potential is the anode and corrodes. Zinc at -760
millivolts coupled to copper at 340 millivolts gives a cell of
1100 millivolts, and zinc is the part that is lost. Potentials
are signed whole numbers in millivolts.
-/

/-- Standard potential of zinc, in millivolts: the anode of
the textbook zinc copper cell. -/
def zincPotentialMilliV : Int := -760

/-- Standard potential of iron, in millivolts. -/
def ironPotentialMilliV : Int := -440

/-- Standard potential of copper, in millivolts: the cathode
of the textbook zinc copper cell. -/
def copperPotentialMilliV : Int := 340

/-- Cell potential in millivolts: cathode potential minus
anode potential. -/
def cellPotentialMilliV (cathode anode : Int) : Int :=
  cathode - anode

/-- The anode check: a metal is the anode against a partner
exactly when its potential is the lower of the two. -/
def isAnodeAgainst (metal partner : Int) : Prop :=
  metal < partner

theorem zinc_potential : zincPotentialMilliV = -760 := rfl

theorem copper_potential : copperPotentialMilliV = 340 := rfl

/-- Worked example: the zinc copper cell gives 1100
millivolts, 340 minus -760. -/
theorem zinc_copper_cell :
    cellPotentialMilliV copperPotentialMilliV zincPotentialMilliV
      = 1100 := rfl

/-- Worked example: the iron copper cell gives 780 millivolts,
smaller than the zinc copper cell. -/
theorem iron_copper_cell :
    cellPotentialMilliV copperPotentialMilliV ironPotentialMilliV
      = 780 := rfl

/-- Potential order: zinc sits below iron, and iron below
copper, so zinc is the anode against both. -/
theorem potential_order :
    zincPotentialMilliV < ironPotentialMilliV ∧
    ironPotentialMilliV < copperPotentialMilliV := by
  decide

/-- Zinc is the anode against copper: its potential is lower. -/
theorem zinc_is_anode_against_copper :
    isAnodeAgainst zincPotentialMilliV copperPotentialMilliV := by
  unfold isAnodeAgainst zincPotentialMilliV copperPotentialMilliV
  decide

/-- A cell of a metal against itself has no potential and no
corrosion drive: the difference is zero. -/
theorem cell_self_zero (potential : Int) :
    cellPotentialMilliV potential potential = 0 := by
  unfold cellPotentialMilliV
  omega

/-- The sign rule: the cell potential is positive exactly
when the cathode potential is above the anode potential. -/
theorem cellPotential_pos {cathode anode : Int}
    (h : anode < cathode) :
    0 < cellPotentialMilliV cathode anode := by
  unfold cellPotentialMilliV
  omega

/-- Swapping the two metals reverses the sign of the cell
potential: the old cathode becomes the anode. -/
theorem cellPotential_swap (cathode anode : Int) :
    cellPotentialMilliV anode cathode =
      -cellPotentialMilliV cathode anode := by
  unfold cellPotentialMilliV
  omega

/-- A higher cathode potential never lowers the cell
potential at a fixed anode. -/
theorem cellPotential_mono_cathode {a c1 c2 : Int} (h : c1 ≤ c2) :
    cellPotentialMilliV c1 a ≤ cellPotentialMilliV c2 a := by
  unfold cellPotentialMilliV
  omega

/-! ## Problem 40: Ceramic brittleness origin

Rule: a metal bends before it breaks because its atoms can
slip past each other on many slip systems, while a ceramic
cannot. The strong directional bonds in a ceramic lock the
atoms in place, only a few slip systems can move at all, and
a crack tip cannot blunt itself by slip, so the part breaks
with almost no plastic strain. In this recorded table a
typical metal has 12 usable slip systems and 300 thousandths
of plastic strain before fracture, while a typical ceramic
has 2 usable slip systems and 1 thousandth.
-/

inductive SlipMaterial where
  | ceramic | metal
  deriving DecidableEq, Repr

/-- Usable slip systems at room temperature: the count of
directions along which atoms can slip past each other. -/
def usableSlipSystems : SlipMaterial -> Nat
  | .ceramic => 2
  | .metal => 12

/-- Plastic strain before fracture, in thousandths: how far
the material can deform for good before it breaks. -/
def fracturePlasticStrainPerMille : SlipMaterial -> Nat
  | .ceramic => 1
  | .metal => 300

theorem ceramic_slip_systems : usableSlipSystems .ceramic = 2 := rfl

theorem metal_slip_systems : usableSlipSystems .metal = 12 := rfl

/-- The origin in one line: the ceramic has strictly fewer
usable slip systems than the metal. -/
theorem ceramic_fewer_slip_systems :
    usableSlipSystems .ceramic < usableSlipSystems .metal := by
  decide

/-- Worked values: the ceramic breaks after 1 thousandth of
plastic strain, the metal after 300 thousandths. -/
theorem plasticStrain_examples :
    fracturePlasticStrainPerMille .ceramic = 1 ∧
    fracturePlasticStrainPerMille .metal = 300 := ⟨rfl, rfl⟩

/-- The brittleness order: the ceramic takes strictly less
plastic strain before fracture than the metal. -/
theorem ceramic_more_brittle :
    fracturePlasticStrainPerMille .ceramic < fracturePlasticStrainPerMille .metal := by
  decide

/-- Both materials have some slip and some plastic strain:
the ceramic is limited, not at a zero that would make the
comparison empty. -/
theorem slip_systems_pos (m : SlipMaterial) :
    0 < usableSlipSystems m := by
  cases m <;> decide

theorem plasticStrain_pos (m : SlipMaterial) :
    0 < fracturePlasticStrainPerMille m := by
  cases m <;> decide

/-- No material in the table outlasts the metal in plastic
strain, and none has more slip systems than the metal. -/
theorem plasticStrain_at_most_metal (m : SlipMaterial) :
    fracturePlasticStrainPerMille m ≤ fracturePlasticStrainPerMille .metal := by
  cases m <;> decide

theorem slipSystems_at_most_metal (m : SlipMaterial) :
    usableSlipSystems m ≤ usableSlipSystems .metal := by
  cases m <;> decide

/-- The gap is large on both counts at once: 10 fewer slip
systems and 299 fewer thousandths of plastic strain. -/
theorem brittleness_gaps :
    usableSlipSystems .metal - usableSlipSystems .ceramic = 10 ∧
    fracturePlasticStrainPerMille .metal - fracturePlasticStrainPerMille .ceramic
      = 299 := ⟨rfl, rfl⟩

/-! ## Problem 41: Glass fracture mirror pattern

Rule: a broken glass surface shows three zones around the
break origin: a smooth mirror zone first, then a misty zone,
then a rough hackle zone where the crack splits. The mirror
zone is small when the break stress was high and large when
it was low, because a faster crack leaves the smooth zone
sooner: the mirror radius falls as the fracture stress
rises. In this recorded step table the mirror radius is 30
recorded units at low stress, 15 at medium stress, and 5 at
high stress, and the mist zone ends at twice the mirror
radius on each level.
-/

inductive FractureStress where
  | low | medium | high
  deriving DecidableEq, Repr

/-- Mirror radius in recorded units at each stress level:
the smooth zone around the break origin. -/
def mirrorRadius : FractureStress -> Nat
  | .low => 30
  | .medium => 15
  | .high => 5

/-- Mist radius in recorded units: where the misty zone
ends, twice the mirror radius at the same stress level. -/
def mistRadius (s : FractureStress) : Nat :=
  2 * mirrorRadius s

theorem low_mirror_radius : mirrorRadius .low = 30 := rfl

theorem medium_mirror_radius : mirrorRadius .medium = 15 := rfl

theorem high_mirror_radius : mirrorRadius .high = 5 := rfl

/-- The pattern rule: a higher break stress gives a strictly
smaller mirror zone. -/
theorem mirrorRadius_order :
    mirrorRadius .high < mirrorRadius .medium ∧
    mirrorRadius .medium < mirrorRadius .low := by
  decide

/-- Worked mist values: 60 at low stress, 30 at medium, and
10 at high, each twice its mirror radius. -/
theorem mistRadius_examples :
    mistRadius .low = 60 ∧ mistRadius .medium = 30 ∧
    mistRadius .high = 10 := ⟨rfl, rfl, rfl⟩

/-- The mist zone always extends past the mirror zone: its
radius is strictly larger at every stress level. -/
theorem mirror_lt_mist (s : FractureStress) :
    mirrorRadius s < mistRadius s := by
  cases s <;> decide

/-- The mirror radius is positive at every level: there is
always a smooth zone, however small. -/
theorem mirrorRadius_pos (s : FractureStress) :
    0 < mirrorRadius s := by
  cases s <;> decide

/-- No stress level has a mirror radius above the low stress
value: 30 is the largest mirror in the table. -/
theorem mirrorRadius_at_most_low (s : FractureStress) :
    mirrorRadius s ≤ mirrorRadius .low := by
  cases s <;> decide

/-- The mist radius keeps the same falling order as the
mirror radius, since it is a fixed multiple of it. -/
theorem mistRadius_order :
    mistRadius .high < mistRadius .medium ∧
    mistRadius .medium < mistRadius .low := by
  decide

/-- The mirror zone shrinks by a recorded step of 15 from
low to medium stress, and by 10 from medium to high. -/
theorem mirrorRadius_steps :
    mirrorRadius .low - mirrorRadius .medium = 15 ∧
    mirrorRadius .medium - mirrorRadius .high = 10 := ⟨rfl, rfl⟩

/-! ## Problem 42: Fibre composite load share

Rule: in a fibre composite loaded along the fibres, fibre and
matrix stretch together, so the stiffer part carries more of
the load per unit of volume: the load in each part is its
stiffness times its volume share. The fibre load share is
therefore `Ef * Vf / (Ef * Vf + Em * Vm)`, far above the
fibre volume share when the fibre is much stiffer than the
matrix. Shares are in thousandths, stiffness in gigapascals,
and the worked case is fibre 200 and matrix 10 at half fibre
by volume, where the fibre carries 952 thousandths of the
load on 500 thousandths of the volume.
-/

/-- Load carried by the fibre part, in recorded units:
fibre stiffness times fibre thousandths. -/
def fibreLoadPart (fibreGPa fibrePerMille : Nat) : Nat :=
  fibreGPa * fibrePerMille

/-- Load carried by the matrix part, in recorded units:
matrix stiffness times the remaining thousandths. -/
def matrixLoadPart (matrixGPa fibrePerMille : Nat) : Nat :=
  matrixGPa * (1000 - fibrePerMille)

/-- Total load in recorded units: the two parts together. -/
def totalLoadPart (fibreGPa matrixGPa fibrePerMille : Nat) : Nat :=
  fibreLoadPart fibreGPa fibrePerMille +
    matrixLoadPart matrixGPa fibrePerMille

/-- Fibre share of the load, in thousandths of the total. -/
def fibreLoadSharePerMille
    (fibreGPa matrixGPa fibrePerMille : Nat) : Nat :=
  fibreLoadPart fibreGPa fibrePerMille * 1000 /
    totalLoadPart fibreGPa matrixGPa fibrePerMille

/-- The two load parts add back to the total load, by the
way the total is built. -/
theorem loadParts_sum (fibreGPa matrixGPa fibrePerMille : Nat) :
    fibreLoadPart fibreGPa fibrePerMille +
      matrixLoadPart matrixGPa fibrePerMille =
    totalLoadPart fibreGPa matrixGPa fibrePerMille := rfl

/-- Worked load parts: fibre 200 at half volume carries a
part of 100000, the matrix part is 5000, total 105000. -/
theorem loadParts_example :
    fibreLoadPart 200 500 = 100000 ∧
    matrixLoadPart 10 500 = 5000 ∧
    totalLoadPart 200 10 500 = 105000 := ⟨rfl, rfl, rfl⟩

/-- Worked share: the fibre carries 952 thousandths of the
load on half the volume, well above its volume share. -/
theorem fibreLoadShare_example :
    fibreLoadSharePerMille 200 10 500 = 952 := rfl

/-- The worked share beats the volume share: 952 thousandths
of load on 500 thousandths of volume. -/
theorem fibreLoadShare_above_volume :
    500 < fibreLoadSharePerMille 200 10 500 := by decide

/-- With no fibre the fibre carries no load at all. -/
theorem fibreLoadShare_no_fibre (fibreGPa matrixGPa : Nat) :
    fibreLoadSharePerMille fibreGPa matrixGPa 0 = 0 := by
  unfold fibreLoadSharePerMille fibreLoadPart
  simp

/-- All fibre means the fibre carries the whole load: its
share is the full 1000 thousandths. -/
theorem fibreLoadShare_all_fibre (fibreGPa : Nat)
    (hf : 0 < fibreGPa) :
    fibreLoadSharePerMille fibreGPa 10 1000 = 1000 := by
  have hb : 0 < fibreGPa * 1000 := Nat.mul_pos hf (by decide)
  have htot : totalLoadPart fibreGPa 10 1000 = fibreGPa * 1000 := by
    unfold totalLoadPart fibreLoadPart matrixLoadPart
    omega
  unfold fibreLoadSharePerMille fibreLoadPart
  rw [htot]
  exact Nat.mul_div_cancel_left 1000 hb

/-- Each load part is at most the total load: neither part
can carry more than the whole. -/
theorem loadParts_le_total (fibreGPa matrixGPa fibrePerMille : Nat) :
    fibreLoadPart fibreGPa fibrePerMille ≤
      totalLoadPart fibreGPa matrixGPa fibrePerMille ∧
    matrixLoadPart matrixGPa fibrePerMille ≤
      totalLoadPart fibreGPa matrixGPa fibrePerMille :=
  ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

/-- More fibre volume never lowers the fibre load part at a
fixed fibre stiffness. -/
theorem fibreLoadPart_mono {fibreGPa v1 v2 : Nat} (h : v1 ≤ v2) :
    fibreLoadPart fibreGPa v1 ≤ fibreLoadPart fibreGPa v2 :=
  Nat.mul_le_mul_left fibreGPa h

/-- A stiffer fibre never lowers the fibre load part at a
fixed fibre volume. -/
theorem fibreLoadPart_mono_stiffness {f1 f2 fibrePerMille : Nat}
    (h : f1 ≤ f2) :
    fibreLoadPart f1 fibrePerMille ≤ fibreLoadPart f2 fibrePerMille :=
  Nat.mul_le_mul_right fibrePerMille h

/-- In the worked case the fibre load part is twenty times
the matrix load part: stiffness, not volume, sets the share. -/
theorem fibreLoadPart_ratio_example :
    fibreLoadPart 200 500 = 20 * matrixLoadPart 10 500 := rfl

/-! ## Problem 43: Interface bond strength test

Rule: the strength of a bonded interface is tested by pulling
or shearing the joint until it fails: the bond strength is the
failure load divided by the bonded area. A joint in service
holds exactly when the applied load is at most the bond
strength times the bonded area, so a larger area or a stronger
bond carries more load, and the same load gives a lower
strength on a larger test area. In recorded units the typical
epoxy to metal bond strength here is 20 megapascals, that is
20 newtons per square millimetre, so a 50 square millimetre
joint fails at 1000 newtons.
-/

/-- Typical interface bond strength, in newtons per square
millimetre (megapascals). -/
def typicalBondStrengthMPa : Nat := 20

/-- Largest load a joint can carry, in newtons: bond strength
times bonded area. -/
def interfaceMaxLoadN (strengthMPa areaMm2 : Nat) : Nat :=
  strengthMPa * areaMm2

/-- Measured bond strength in megapascals: failure load in
newtons divided by bonded area in square millimetres. -/
def interfaceBondStrengthMPa (loadN areaMm2 : Nat) : Nat :=
  loadN / areaMm2

/-- A joint holds under a load exactly when the load is at
most the strength times the area. -/
def interfaceHolds (loadN strengthMPa areaMm2 : Nat) : Prop :=
  loadN ≤ interfaceMaxLoadN strengthMPa areaMm2

theorem typicalBondStrength_value : typicalBondStrengthMPa = 20 := rfl

/-- Worked max load: strength 20 on an area of 50 carries
1000 newtons, and strength 20 on an area of 10 carries 200. -/
theorem interfaceMaxLoad_examples :
    interfaceMaxLoadN 20 50 = 1000 ∧ interfaceMaxLoadN 20 10 = 200 :=
  ⟨rfl, rfl⟩

/-- Worked strengths: 1000 newtons on 50 square millimetres
is 20 megapascals, and 500 newtons on the same area is 10. -/
theorem interfaceBondStrength_examples :
    interfaceBondStrengthMPa 1000 50 = 20 ∧
    interfaceBondStrengthMPa 500 50 = 10 := ⟨rfl, rfl⟩

/-- The holds test is exactly the load bound, by definition. -/
theorem interfaceHolds_iff (loadN strengthMPa areaMm2 : Nat) :
    interfaceHolds loadN strengthMPa areaMm2 ↔
      loadN ≤ strengthMPa * areaMm2 := Iff.rfl

/-- At the max load the joint holds, and one newton past it
the joint fails the test. -/
theorem interfaceHolds_at_max (strengthMPa areaMm2 : Nat) :
    interfaceHolds (interfaceMaxLoadN strengthMPa areaMm2)
      strengthMPa areaMm2 ∧
    ¬ interfaceHolds (interfaceMaxLoadN strengthMPa areaMm2 + 1)
      strengthMPa areaMm2 := by
  constructor
  · exact Nat.le_refl _
  · unfold interfaceHolds
    omega

/-- No bonded area carries no load, whatever the strength. -/
theorem interfaceMaxLoad_zero_area (strengthMPa : Nat) :
    interfaceMaxLoadN strengthMPa 0 = 0 := by
  unfold interfaceMaxLoadN
  simp

/-- A larger bonded area never carries less load at the same
strength. -/
theorem interfaceMaxLoad_mono_area {strength a1 a2 : Nat}
    (h : a1 ≤ a2) :
    interfaceMaxLoadN strength a1 ≤ interfaceMaxLoadN strength a2 :=
  Nat.mul_le_mul_left strength h

/-- A stronger bond never carries less load on the same area. -/
theorem interfaceMaxLoad_mono_strength {s1 s2 area : Nat}
    (h : s1 ≤ s2) :
    interfaceMaxLoadN s1 area ≤ interfaceMaxLoadN s2 area :=
  Nat.mul_le_mul_right area h

/-- A positive strength on a positive area carries a positive
load. -/
theorem interfaceMaxLoad_pos {strengthMPa areaMm2 : Nat}
    (hs : 0 < strengthMPa) (ha : 0 < areaMm2) :
    0 < interfaceMaxLoadN strengthMPa areaMm2 :=
  Nat.mul_pos hs ha

/-! ## Problem 44: Coating wear rate

Rule: a coating wears away as a loaded contact slides over
it. By the Archard wear law the wear volume is proportional
to the applied load and to the sliding distance, and falls
as the coating hardness rises: double the load or double the
distance and the wear doubles, with no load or no sliding
there is no wear at all. In this recorded model the hardness
and the wear coefficient are fixed for the coating, so the
wear volume in recorded units is the load in newtons times
the sliding distance in metres.
-/

/-- Wear volume in recorded units for the fixed coating:
load in newtons times sliding distance in metres. -/
def coatingWearVolume (loadN slidingM : Nat) : Nat :=
  loadN * slidingM

/-- Wear rate per metre of sliding, in recorded units: the
wear from one metre at the given load. -/
def coatingWearRatePerMetre (loadN : Nat) : Nat :=
  coatingWearVolume loadN 1

/-- No load means no wear, at any sliding distance. -/
theorem coatingWear_zero_load (slidingM : Nat) :
    coatingWearVolume 0 slidingM = 0 := by
  unfold coatingWearVolume
  simp

/-- No sliding means no wear, at any load. -/
theorem coatingWear_zero_sliding (loadN : Nat) :
    coatingWearVolume loadN 0 = 0 := by
  unfold coatingWearVolume
  simp

/-- Worked values: load 10 over 100 metres wears 1000 units,
and load 20 over the same distance wears 2000 units. -/
theorem coatingWear_examples :
    coatingWearVolume 10 100 = 1000 ∧
    coatingWearVolume 20 100 = 2000 ∧
    coatingWearVolume 10 50 = 500 := ⟨rfl, rfl, rfl⟩

/-- The rate per metre at load 10 is 10 recorded units. -/
theorem coatingWearRate_example :
    coatingWearRatePerMetre 10 = 10 := rfl

/-- More load never means less wear at the same distance. -/
theorem coatingWear_mono_load {l1 l2 slidingM : Nat} (h : l1 ≤ l2) :
    coatingWearVolume l1 slidingM ≤ coatingWearVolume l2 slidingM :=
  Nat.mul_le_mul_right slidingM h

/-- More sliding never means less wear at the same load. -/
theorem coatingWear_mono_sliding {loadN d1 d2 : Nat} (h : d1 ≤ d2) :
    coatingWearVolume loadN d1 ≤ coatingWearVolume loadN d2 :=
  Nat.mul_le_mul_left loadN h

/-- Doubling the sliding distance doubles the wear. -/
theorem coatingWear_double_sliding (loadN slidingM : Nat) :
    coatingWearVolume loadN (slidingM + slidingM) =
      coatingWearVolume loadN slidingM +
        coatingWearVolume loadN slidingM := by
  unfold coatingWearVolume
  rw [Nat.mul_add]

/-- Positive load over a positive distance wears a positive
volume. -/
theorem coatingWear_pos {loadN slidingM : Nat}
    (hl : 0 < loadN) (hd : 0 < slidingM) :
    0 < coatingWearVolume loadN slidingM :=
  Nat.mul_pos hl hd

/-- Wear adds over consecutive sliding distances: sliding
`d1` then `d2` wears the sum of the two separate wears. -/
theorem coatingWear_add_sliding (loadN d1 d2 : Nat) :
    coatingWearVolume loadN (d1 + d2) =
      coatingWearVolume loadN d1 + coatingWearVolume loadN d2 := by
  unfold coatingWearVolume
  rw [Nat.mul_add]

/-! ## Problem 45: Thin film growth modes

Rule: a thin film grows in one of three modes, set by the
surface energies. If the substrate surface energy covers the
film surface energy plus the interface energy, the film wets
the substrate and grows layer by layer (Frank van der Merwe).
If the film surface energy alone overwhelms the substrate
plus the interface, the film beads up into islands at once
(Volmer Weber). Between those cases the film starts in
layers and then switches to islands (Stranski Krastanov).
Energies are in recorded units.
-/

inductive GrowthMode where
  | layerByLayer | island | layerPlusIsland
  deriving DecidableEq, Repr

/-- Wetting balance in recorded units: substrate energy minus
film energy minus interface energy, signed. -/
def wettingBalance (substrate film interface : Int) : Int :=
  substrate - film - interface

/-- Growth mode from the three energies, by the two tests in
the rule above, in order. -/
def thinFilmGrowthMode (substrate film interface : Nat) : GrowthMode :=
  if film + interface ≤ substrate then GrowthMode.layerByLayer
  else if substrate + interface ≤ film then GrowthMode.island
  else GrowthMode.layerPlusIsland

/-- Worked layer case: energies 100, 30, 20 wet, since 30
plus 20 is at most 100, and the balance is 50. -/
theorem thinFilm_layer_example :
    thinFilmGrowthMode 100 30 20 = GrowthMode.layerByLayer ∧
    wettingBalance 100 30 20 = 50 := ⟨rfl, rfl⟩

/-- Worked island case: energies 20, 100, 30 bead up, since
20 plus 30 is at most 100, and the balance is negative. -/
theorem thinFilm_island_example :
    thinFilmGrowthMode 20 100 30 = GrowthMode.island ∧
    wettingBalance 20 100 30 = -110 := ⟨rfl, rfl⟩

/-- Worked mixed case: energies 50, 40, 30 pass neither test,
so the growth is layer plus island. -/
theorem thinFilm_mixed_example :
    thinFilmGrowthMode 50 40 30 = GrowthMode.layerPlusIsland := rfl

/-- The three worked cases are three different modes. -/
theorem thinFilm_modes_distinct :
    thinFilmGrowthMode 100 30 20 ≠ thinFilmGrowthMode 20 100 30 ∧
    thinFilmGrowthMode 20 100 30 ≠ thinFilmGrowthMode 50 40 30 ∧
    thinFilmGrowthMode 100 30 20 ≠ thinFilmGrowthMode 50 40 30 := by
  decide

/-- Layer growth holds exactly under the wetting test, in
the worked layer and island cases recorded as a check on
the balance sign. -/
theorem wettingBalance_pos_of_layer_example :
    0 < wettingBalance 100 30 20 ∧
    wettingBalance 20 100 30 < 0 := by decide

/-- A larger substrate energy never lowers the wetting
balance at fixed film and interface energies. -/
theorem wettingBalance_mono_substrate {f i s1 s2 : Int}
    (h : s1 ≤ s2) :
    wettingBalance s1 f i ≤ wettingBalance s2 f i := by
  unfold wettingBalance
  omega

/-- A larger film energy never raises the wetting balance
at fixed substrate and interface energies. -/
theorem wettingBalance_mono_film {s i f1 f2 : Int}
    (h : f1 ≤ f2) :
    wettingBalance s f2 i ≤ wettingBalance s f1 i := by
  unfold wettingBalance
  omega

/-- At the exact wetting boundary, film plus interface equal
to the substrate, the balance is zero and the growth is
still layer by layer. -/
theorem thinFilm_boundary_layer (film interface : Nat) :
    thinFilmGrowthMode (film + interface) film interface =
      GrowthMode.layerByLayer := by
  unfold thinFilmGrowthMode
  simp

/-! ## Problem 46: Nanoparticle surface share

Rule: in a nanoparticle a large share of the atoms sit on
the surface, and that share grows fast as the particle gets
smaller, which is why nanoparticles are so reactive. In
this recorded cube model a particle `n` atoms across holds
`n^3` atoms in total, the inner `(n - 2)^3` atoms are bulk
atoms, and the rest are surface atoms. The surface share in
thousandths therefore falls from 962 at 3 atoms across, to
784 at 5 across, to 488 at 10 across.
-/

/-- Total atoms in a cube particle `n` atoms across. -/
def particleTotalAtoms (n : Nat) : Nat := n * n * n

/-- Bulk (interior) atoms: the inner cube `(n - 2)` atoms
across, in the same cube count. -/
def particleBulkAtoms (n : Nat) : Nat :=
  (n - 2) * (n - 2) * (n - 2)

/-- Surface atoms: total atoms minus bulk atoms. -/
def particleSurfaceAtoms (n : Nat) : Nat :=
  particleTotalAtoms n - particleBulkAtoms n

/-- Surface share in thousandths of all atoms. -/
def particleSurfaceSharePerMille (n : Nat) : Nat :=
  particleSurfaceAtoms n * 1000 / particleTotalAtoms n

/-- Worked totals: 27 atoms at 3 across, 125 at 5 across,
and 1000 at 10 across. -/
theorem particleTotal_examples :
    particleTotalAtoms 3 = 27 ∧ particleTotalAtoms 5 = 125 ∧
    particleTotalAtoms 10 = 1000 := ⟨rfl, rfl, rfl⟩

/-- Worked surface counts: 26 of 27 atoms are on the surface
at 3 across, 98 of 125 at 5 across, and 488 of 1000 at 10. -/
theorem particleSurface_examples :
    particleSurfaceAtoms 3 = 26 ∧ particleSurfaceAtoms 5 = 98 ∧
    particleSurfaceAtoms 10 = 488 := ⟨rfl, rfl, rfl⟩

/-- Worked shares in thousandths: 962, 784, and 488, in
that order as the particle grows. -/
theorem particleSurfaceShare_examples :
    particleSurfaceSharePerMille 3 = 962 ∧
    particleSurfaceSharePerMille 5 = 784 ∧
    particleSurfaceSharePerMille 10 = 488 := ⟨rfl, rfl, rfl⟩

/-- The surface share order: smaller particles have a
strictly larger surface share at the worked sizes. -/
theorem particleSurfaceShare_order :
    particleSurfaceSharePerMille 10 <
      particleSurfaceSharePerMille 5 ∧
    particleSurfaceSharePerMille 5 <
      particleSurfaceSharePerMille 3 := by
  decide

/-- Surface atoms never exceed the total atoms, at any size. -/
theorem particleSurface_le_total (n : Nat) :
    particleSurfaceAtoms n ≤ particleTotalAtoms n :=
  Nat.sub_le _ _

/-- Bulk atoms never exceed the total atoms either, since
the inner cube is no wider than the whole particle. -/
theorem particleBulk_le_total (n : Nat) :
    particleBulkAtoms n ≤ particleTotalAtoms n := by
  unfold particleBulkAtoms particleTotalAtoms
  have h : n - 2 ≤ n := Nat.sub_le n 2
  exact Nat.mul_le_mul (Nat.mul_le_mul h h) h

/-- The surface share never exceeds the whole 1000
thousandths, at the worked sizes and in the 3 across case
it is already below the whole while still above 900. -/
theorem particleSurfaceShare_bounds :
    particleSurfaceSharePerMille 3 ≤ 1000 ∧
    900 < particleSurfaceSharePerMille 3 := by
  decide

/-- A one atom particle is all surface: its single atom is
a surface atom and its share is the full 1000 thousandths. -/
theorem particle_one_all_surface :
    particleSurfaceAtoms 1 = 1 ∧
    particleSurfaceSharePerMille 1 = 1000 := ⟨rfl, rfl⟩


/-! ## Problem 47: Catalyst surface site count

Rule: a catalyst works at active sites on its surface. The
site count is the surface area times the site density, the
number of active sites per unit of surface area. No surface
means no sites, and a larger surface or a denser surface
never means fewer sites. A nanoparticle carries its sites
on its surface atoms, so its site count is the surface atom
count times the sites held by each surface atom.
Areas are in recorded units and densities in sites per unit.
-/

/-- Active site count: surface area times site density. -/
def catalystSurfaceSites (surfaceArea siteDensity : Nat) : Nat :=
  surfaceArea * siteDensity

/-- Total site count for a batch of particles: the number of
particles times the sites on each particle. -/
def catalystTotalSites (particles sitesPerParticle : Nat) : Nat :=
  particles * sitesPerParticle

/-- Sites on one cube particle `n` atoms across: its surface
atom count times the sites held by each surface atom. -/
def catalystSitesForParticle (n sitesPerSurfaceAtom : Nat) : Nat :=
  particleSurfaceAtoms n * sitesPerSurfaceAtom

/-- No surface, no sites, whatever the site density. -/
theorem catalystSurfaceSites_zero_area (siteDensity : Nat) :
    catalystSurfaceSites 0 siteDensity = 0 := by
  unfold catalystSurfaceSites
  simp

/-- No site density, no sites, whatever the surface area. -/
theorem catalystSurfaceSites_zero_density (surfaceArea : Nat) :
    catalystSurfaceSites surfaceArea 0 = 0 := by
  unfold catalystSurfaceSites
  simp

/-- Worked values: area 100 at density 5 holds 500 sites,
and area 20 at the same density holds 100 sites. -/
theorem catalystSurfaceSites_examples :
    catalystSurfaceSites 100 5 = 500 ∧
    catalystSurfaceSites 20 5 = 100 := ⟨rfl, rfl⟩

/-- A larger surface never means fewer sites at the same
density. -/
theorem catalystSurfaceSites_mono_area {d a1 a2 : Nat}
    (h : a1 ≤ a2) :
    catalystSurfaceSites a1 d ≤ catalystSurfaceSites a2 d :=
  Nat.mul_le_mul_right d h

/-- A denser surface never means fewer sites on the same
area. -/
theorem catalystSurfaceSites_mono_density {a d1 d2 : Nat}
    (h : d1 ≤ d2) :
    catalystSurfaceSites a d1 ≤ catalystSurfaceSites a d2 :=
  Nat.mul_le_mul_left a h

/-- A positive surface with a positive density holds a
positive number of sites. -/
theorem catalystSurfaceSites_pos {surfaceArea siteDensity : Nat}
    (ha : 0 < surfaceArea) (hd : 0 < siteDensity) :
    0 < catalystSurfaceSites surfaceArea siteDensity :=
  Nat.mul_pos ha hd

/-- Worked particle values: a particle 3 atoms across has 26
surface atoms, so at 2 sites per surface atom it holds 52
sites, and a particle 10 atoms across at 1 site per surface
atom holds its 488 surface atoms as 488 sites. -/
theorem catalystSitesForParticle_examples :
    catalystSitesForParticle 3 2 = 52 ∧
    catalystSitesForParticle 10 1 = 488 := ⟨rfl, rfl⟩

/-- Worked batch value: 10 particles at 500 sites each hold
5000 sites in total, and no particles hold no sites. -/
theorem catalystTotalSites_examples :
    catalystTotalSites 10 500 = 5000 ∧
    catalystTotalSites 0 500 = 0 := ⟨rfl, rfl⟩

/-! ## Problem 48: Material selection index, Ashby rule

Rule: the Ashby rule picks a material by an index that sets
a wanted property against the cost of carrying it, here the
stiffness against the density for a light stiff part. The
index used is the specific stiffness, the modulus divided
by the density: at the same stiffness a lighter material
wins, and at the same density a stiffer material wins.
Recorded values: steel has modulus 200 gigapascals at
density 78 units, aluminium has modulus 70 at density 27,
and a carbon composite has modulus 150 at density 16, where
one density unit is 100 kilograms per cubic metre. The
specific stiffness is recorded times 100 to stay whole.
-/

inductive SelectionMaterial where
  | steel | aluminium | carbonComposite
  deriving DecidableEq, Repr

/-- Modulus in gigapascals for each candidate material. -/
def selectionModulusGPa : SelectionMaterial -> Nat
  | .steel => 200
  | .aluminium => 70
  | .carbonComposite => 150

/-- Density in units of 100 kilograms per cubic metre. -/
def selectionDensityUnits : SelectionMaterial -> Nat
  | .steel => 78
  | .aluminium => 27
  | .carbonComposite => 16

/-- Ashby index for a light stiff part, times 100: modulus
times 100 divided by density, in recorded units. -/
def specificStiffnessTimesHundred (m : SelectionMaterial) : Nat :=
  selectionModulusGPa m * 100 / selectionDensityUnits m

/-- The Ashby index as a plain ratio for given values:
modulus times 1000 divided by density. -/
def ashbyIndexTimesThousand (modulusGPa densityUnits : Nat) : Nat :=
  modulusGPa * 1000 / densityUnits

theorem selectionModulus_examples :
    selectionModulusGPa .steel = 200 ∧
    selectionModulusGPa .aluminium = 70 ∧
    selectionModulusGPa .carbonComposite = 150 := ⟨rfl, rfl, rfl⟩

theorem selectionDensity_examples :
    selectionDensityUnits .steel = 78 ∧
    selectionDensityUnits .aluminium = 27 ∧
    selectionDensityUnits .carbonComposite = 16 := ⟨rfl, rfl, rfl⟩

/-- Worked index values, times 100: steel 256, aluminium
259, and carbon composite 937. -/
theorem specificStiffness_examples :
    specificStiffnessTimesHundred .steel = 256 ∧
    specificStiffnessTimesHundred .aluminium = 259 ∧
    specificStiffnessTimesHundred .carbonComposite = 937 :=
  ⟨rfl, rfl, rfl⟩

/-- The selection order: the composite index is the highest,
then aluminium, then steel, so a light stiff part is picked
from the composite first by this rule. -/
theorem specificStiffness_order :
    specificStiffnessTimesHundred .steel <
      specificStiffnessTimesHundred .aluminium ∧
    specificStiffnessTimesHundred .aluminium <
      specificStiffnessTimesHundred .carbonComposite := by
  decide

/-- No candidate beats the carbon composite on this index:
every recorded value is at most the composite value. -/
theorem specificStiffness_at_most_composite (m : SelectionMaterial) :
    specificStiffnessTimesHundred m ≤
      specificStiffnessTimesHundred .carbonComposite := by
  cases m <;> decide

/-- Worked plain ratio values: modulus 200 at density 100
gives an index times 1000 of 2000, and modulus 150 at
density 50 gives 3000, so the second material wins. -/
theorem ashbyIndexTimesThousand_examples :
    ashbyIndexTimesThousand 200 100 = 2000 ∧
    ashbyIndexTimesThousand 150 50 = 3000 ∧
    ashbyIndexTimesThousand 200 100 <
      ashbyIndexTimesThousand 150 50 := ⟨rfl, rfl, by decide⟩

/-- No stiffness, no index, at any density. -/
theorem ashbyIndexTimesThousand_zero_modulus (densityUnits : Nat) :
    ashbyIndexTimesThousand 0 densityUnits = 0 := by
  unfold ashbyIndexTimesThousand
  simp

/-- At a fixed density a stiffer material never has a
smaller Ashby index. -/
theorem ashbyIndexTimesThousand_mono_modulus {d e1 e2 : Nat}
    (h : e1 ≤ e2) :
    ashbyIndexTimesThousand e1 d ≤ ashbyIndexTimesThousand e2 d :=
  Nat.div_le_div_right (Nat.mul_le_mul_right 1000 h)

/-! ## Problem 49: Life cycle carbon per part

Rule: the carbon cost of one part over its whole life is
the sum of the carbon from making it, moving it, using it,
and ending its life: production plus transport plus use
phase plus end of life. Every stage adds its own share, no
stage can lower the total, and a batch of parts costs the
per part total times the number of parts. Values are in
grams of carbon dioxide equivalent per part.
-/

/-- Life cycle carbon per part in grams: the sum of the
production, transport, use phase, and end of life stages. -/
def lifeCycleCarbonGrams
    (production transport usePhase endOfLife : Nat) : Nat :=
  production + transport + usePhase + endOfLife

/-- Carbon for a batch: the per part carbon times the
number of parts in the batch. -/
def batchCarbonGrams (perPart parts : Nat) : Nat :=
  perPart * parts

/-- Carbon saved per part against a baseline design, in
grams: baseline minus the new per part total, recorded
with natural subtraction. -/
def carbonSavingGrams (baseline actual : Nat) : Nat :=
  baseline - actual

/-- A part with no carbon in any stage has no life cycle
carbon at all. -/
theorem lifeCycleCarbon_zero :
    lifeCycleCarbonGrams 0 0 0 0 = 0 := rfl

/-- Worked example: production 500, transport 100, use 300,
and end of life 50 give 950 grams per part in total. -/
theorem lifeCycleCarbon_example :
    lifeCycleCarbonGrams 500 100 300 50 = 950 := rfl

/-- Each stage is part of the total: the production share
alone never exceeds the whole life cycle carbon. -/
theorem lifeCycleCarbon_ge_production
    (production transport usePhase endOfLife : Nat) :
    production ≤
      lifeCycleCarbonGrams production transport usePhase endOfLife := by
  unfold lifeCycleCarbonGrams
  omega

/-- More production carbon never lowers the total, with
the other stages held fixed. -/
theorem lifeCycleCarbon_mono_production
    {p1 p2 transport usePhase endOfLife : Nat} (h : p1 ≤ p2) :
    lifeCycleCarbonGrams p1 transport usePhase endOfLife ≤
      lifeCycleCarbonGrams p2 transport usePhase endOfLife := by
  unfold lifeCycleCarbonGrams
  omega

/-- More use phase carbon never lowers the total either,
with the other stages held fixed. -/
theorem lifeCycleCarbon_mono_use
    {production transport u1 u2 endOfLife : Nat} (h : u1 ≤ u2) :
    lifeCycleCarbonGrams production transport u1 endOfLife ≤
      lifeCycleCarbonGrams production transport u2 endOfLife := by
  unfold lifeCycleCarbonGrams
  omega

/-- Worked batch values: 10 parts at 950 grams cost 9500
grams in total, and an empty batch costs nothing. -/
theorem batchCarbon_examples :
    batchCarbonGrams 950 10 = 9500 ∧
    batchCarbonGrams 950 0 = 0 := ⟨rfl, rfl⟩

/-- A larger batch never costs less carbon at the same per
part value. -/
theorem batchCarbon_mono_parts {perPart n1 n2 : Nat}
    (h : n1 ≤ n2) :
    batchCarbonGrams perPart n1 ≤ batchCarbonGrams perPart n2 :=
  Nat.mul_le_mul_left perPart h

/-- Worked saving: a design at 950 grams against a baseline
of 1200 grams saves 250 grams per part, and a design at the
baseline saves nothing. -/
theorem carbonSaving_examples :
    carbonSavingGrams 1200 950 = 250 ∧
    carbonSavingGrams 1200 1200 = 0 := ⟨rfl, rfl⟩

/-! ## Problem 50: Recycling loss per loop

Rule: each recycling loop loses some of the material: it
is downcycled, contaminated, or lost in sorting and
remelting. In this recorded model each loop loses a fixed
amount, so after `n` loops the total loss is the loss per
loop times `n`, and the mass left is the starting mass
minus that total loss. No loops means no loss, more loops
never means less loss, and the mass left never grows.
Masses and losses are in grams.
-/

/-- Total loss after a number of loops: the loss per loop
times the number of loops. -/
def recyclingLossGrams (lossPerLoop loops : Nat) : Nat :=
  lossPerLoop * loops

/-- Mass left after a number of loops: the starting mass
minus the total loss over those loops. -/
def recycledMassGrams (startMass lossPerLoop loops : Nat) : Nat :=
  startMass - lossPerLoop * loops

/-- No loops, no loss, whatever the loss per loop. -/
theorem recyclingLoss_zero_loops (lossPerLoop : Nat) :
    recyclingLossGrams lossPerLoop 0 = 0 := by
  unfold recyclingLossGrams
  simp

/-- Worked losses at 50 grams per loop: 50 grams after one
loop, 150 after three loops, and 500 after ten loops. -/
theorem recyclingLoss_examples :
    recyclingLossGrams 50 1 = 50 ∧
    recyclingLossGrams 50 3 = 150 ∧
    recyclingLossGrams 50 10 = 500 := ⟨rfl, rfl, rfl⟩

/-- After no loops the whole starting mass is still there. -/
theorem recycledMass_zero_loops (startMass lossPerLoop : Nat) :
    recycledMassGrams startMass lossPerLoop 0 = startMass := by
  unfold recycledMassGrams
  simp

/-- Worked masses from 1000 grams at 50 grams lost per
loop: 950 grams after one loop and 850 after three. -/
theorem recycledMass_examples :
    recycledMassGrams 1000 50 1 = 950 ∧
    recycledMassGrams 1000 50 3 = 850 := ⟨rfl, rfl⟩

/-- Mass left and total loss add back to the starting mass
whenever the total loss fits inside the starting mass. -/
theorem recycledMass_add_loss {startMass lossPerLoop loops : Nat}
    (h : lossPerLoop * loops ≤ startMass) :
    recycledMassGrams startMass lossPerLoop loops +
      recyclingLossGrams lossPerLoop loops = startMass := by
  unfold recycledMassGrams recyclingLossGrams
  omega

/-- More loops never means less total loss at the same loss
per loop. -/
theorem recyclingLoss_mono_loops {lossPerLoop l1 l2 : Nat}
    (h : l1 ≤ l2) :
    recyclingLossGrams lossPerLoop l1 ≤
      recyclingLossGrams lossPerLoop l2 :=
  Nat.mul_le_mul_left lossPerLoop h

/-- More loops never leave more mass: the mass left after
more loops is at most the mass left after fewer loops. -/
theorem recycledMass_mono_loops {startMass lossPerLoop l1 l2 : Nat}
    (h : l1 ≤ l2) :
    recycledMassGrams startMass lossPerLoop l2 ≤
      recycledMassGrams startMass lossPerLoop l1 :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left lossPerLoop h) startMass

/-- The mass left never exceeds the starting mass, at any
loop count. -/
theorem recycledMass_le_start (startMass lossPerLoop loops : Nat) :
    recycledMassGrams startMass lossPerLoop loops ≤ startMass :=
  Nat.sub_le _ _

/-- A positive loss per loop over a positive number of loops
loses a positive amount in total. -/
theorem recyclingLoss_pos {lossPerLoop loops : Nat}
    (hl : 0 < lossPerLoop) (hn : 0 < loops) :
    0 < recyclingLossGrams lossPerLoop loops :=
  Nat.mul_pos hl hn

end MaterialsScience.Core

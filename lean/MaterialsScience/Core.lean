import Init

/-!
# Materials science, core

Textbook results for the first gap problems in the coverage map:
unit cell atom counts, packing fractions, Miller index plane families,
and the sign of grain boundary energy.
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

end MaterialsScience.Core

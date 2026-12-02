import Init

/-!
# Materials science, floor

This file states the first definitions for this field.
A claim in this field can be stated in Lean only after these definitions exist.
This file uses Lean core only. Every proof in this file is complete.
-/

namespace MaterialsScience.Floor

inductive DefectType where
  | vacancy | dislocation | grainBoundary
  deriving DecidableEq, Repr

/-- True for a vacancy, the defect with one missing atom. -/
def DefectType.isVacancy : DefectType -> Bool
  | .vacancy => true
  | .dislocation => false
  | .grainBoundary => false

/-- A composition share, stored as a whole number of parts. -/
structure CompositionShare where
  parts : Nat
  deriving DecidableEq, Repr

theorem vacancy_isVacancy : DefectType.isVacancy .vacancy = true := rfl

theorem dislocation_not_vacancy : DefectType.isVacancy .dislocation = false := rfl

end MaterialsScience.Floor

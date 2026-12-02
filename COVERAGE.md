# Coverage, Materials science, to Mathlib Standard
Date: 2 Dec 2026.
Repo proposed: richardsondx/lean-materials-science.
Rule: a claim needs a definition before Lean can check it.
Rule: phases run in order: floor, core, then advanced.

## Boundary owner decisions for this field
- Owns: crystal defects, material properties, failure, selection. Watches: condensed matter theory in Physics in Lean.
- Physics in Lean owns condensed matter theory and mechanics laws. Chemistry owns bonding, reactions, and corrosion chemistry. Earth science owns natural minerals.
- PROGRAM.md holds the full map. This file follows that map.

## What exists today, honest note
- Mathlib holds algebra, geometry, and analysis that this field needs. Physics in Lean holds condensed matter and mechanics starters, per its audit. Chemistry in this program owns bonding and phase chemistry below this level. No checked broad materials library was verified in this run.
- Items marked unverified need a live check before any claim.
- This run did no web check and no Lean build.

## Floor: definitions that must exist first
- Crystal lattice types from Mathlib geometry.
- Defect types: vacancy, dislocation, boundary.
- Stress and strain tensors and units.
- Phase and phase fraction definitions.
- Band gap and carrier concentration terms.
- Elastic modulus definitions and links.
- Failure criterion statement forms.
- Composition and microstructure state types.

## Coverage tree, in dependency order
- Part 1: Atomic bonding in solids, owned with chemistry.
- Part 2: Crystal structures and defects.
- Part 3: Phase diagrams and phase changes.
- Part 4: Mechanical properties: stress, strain, failure.
- Part 5: Thermal and electrical conduction in solids.
- Part 6: Semiconductors and band structure.
- Part 7: Magnetic materials.
- Part 8: Polymers: structure and properties.
- Part 9: Metals and alloys.
- Part 10: Ceramics and glasses.
- Part 11: Composites and interfaces.
- Part 12: Surfaces, thin films, and nanomaterials.
- Part 13: Corrosion and degradation.
- Part 14: Materials selection and life cycle accounting.

## Phases
- Floor phase: the floor list above, plus units and basic lemmas.
- Floor phase ends when sample claims state and check in Lean.
- Core phase: parts 1 to 8 of the tree, with textbook level theorems.
- Core phase ends when each part holds definitions and main results.
- Advanced phase: parts 9 to 14, plus research level results.
- Advanced phase ends at no fixed date. Health bounds govern it.
- Each phase needs CI green, sorry 0, and the axiom check green.

## Dependency note
- This library depends on: lean-chemistry, Physics in Lean condensed matter and mechanics.
- A floor file may not import a later phase file.
- A shared topic imports from its owning repo only, after that repo exists.

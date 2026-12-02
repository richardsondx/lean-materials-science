# Steward Charter, Materials science, Draft
Date: 2 Dec 2026.
Status: Stage 1 draft for the owner to approve or edit.
Repo proposed: richardsondx/lean-materials-science. The repo does not exist yet.
Base: PROGRAM.md in this folder, same date.
Rule: this Charter is a health contract. It names no finish line.

## What maintained means here
- The repo builds in CI on every push, with the Mathlib cache.
- No Lean file holds sorry or admit.
- Axioms stay inside propext, Classical.choice, and Quot.sound.
- Every README claim matches the repo at each weekly check.
- Every gap sits in one list, with an owner and a next step.
- Coverage grows in dependency order: floor, core, then advanced.
- The hub table and this repo agree at each weekly check.

## Proposed health bounds
- CI: green on the main branch at each weekly check.
- Sorry count: 0 in every Lean file at each weekly check.
- Axioms: the axiom check step stays in CI and stays green.
- Toolchain: v4.36.0, the shared program baseline, in the first lease.
- Badges: CI, Lean, and licence badges point at real targets.
- Build time: at or below the baseline set in week one.
- Push freshness: Steward flags 30 days with no push or note.
- Critical gaps: no critical gap stays open over 7 days.

## What Steward will touch
- Floor and core Lean files, on a review branch only.
- README text, badges, and docs, on a review branch only.
- Gap lists, audit files, and a weekly digest, on a review branch.
- Small build fixes that keep CI green, with the CI log as proof.
- Dependency pins inside an approved Charter update only.

## What Steward will not touch
- No repo creation in Stage 1. Creation waits for owner approval.
- No merges to main. The owner merges every pull request.
- No public API change: no name, statement, or signature change.
- No proof strategy change without a red item approval.
- No work that another repo owns. Steward records the owner and watches.
- No token, permission, or settings change on any repo.
- No medical, safety, or policy advice in code or docs.
- No push to Mathlib or to Physics in Lean.

## Boundary for this repo
- Owns: crystal defects, material properties, failure, selection. Watches: condensed matter theory in Physics in Lean.
- Physics in Lean owns condensed matter theory and mechanics laws. Chemistry owns bonding, reactions, and corrosion chemistry. Earth science owns natural minerals.
- Full map: PROGRAM.md holds the single ownership table.

## Cadence
- One weekly run checks the bounds and updates the gap list.
- One CI break alert fires the same day, with the failed log line.
- One digest per week asks at most one owner decision.
- The digest lists bounds, gaps opened, gaps closed, and next three items.

## Escalation tiers
- Green: docs, badges, gap lists, and proven small fixes on a branch.
- Amber: toolchain, lakefile, or workflow changes batch into the digest.
- Red: statement changes, strategy changes, security, or goal conflicts stop.
- Silence on an amber item means the item expires unapplied.

## First lease proposal, 30 days
- Lease length: 30 days from Charter approval.
- Scope: richardsondx/lean-materials-science only, after the owner approves creation.
- Mode: review branches and pull requests only. Owner merges.
- First fix: the first floor file from COVERAGE-materials-science.md, with CI proof.
- Weeks 2 to 4: weekly runs, CI alerts, and floor growth in order.
- Cost cap: the owner sets the cap at approval. Blank in this draft.
- Depends on: lean-chemistry, Physics in Lean condensed matter and mechanics.

## Success bars for the first lease
- Merge rate: at least 70 percent merge without a rewrite.
- Revert rate: 0 reverts of Steward work in the lease.
- Owner time: at most 30 minutes per week, digest and merges counted.
- Bounds: sorry stays 0 and CI never drops at a weekly check.
- Drift: 0 README claim errors survive a weekly check unfiled.
- A missed bar for two weeks shrinks the lease at renewal.

## Renewal
- The lease ends with a renewal report, not a done claim.
- Renewal needs a drift check and a fresh Charter approval.
- Approval from a past lease never carries over.

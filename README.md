# OEIS statements trial

A trial, not a goal. It asks one question before any open conjecture is offered through
[Proving Ground](https://github.com/colpg/proving-ground-goal-template): **can the OEIS statements
of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) be used as they
are, under the Lean release that the judge can run?**

## Why the question needs asking

- The OEIS Open benchmark ([arXiv 2608.11941](https://arxiv.org/abs/2608.11941)) takes its
  statements from the `FormalConjectures/OEIS` folder of Formal Conjectures.
- On 2026-11-27 that repository was at commit `f606af1` on Lean 4.33.1, with Mathlib for the same
  release.
- Proving Ground's judge is `lake comparator`, which ships with Lean from 4.35. The checker pins
  4.36.0.

So their files cannot go through this judge on their own toolchain. Either they build unchanged
under a newer Lean and Mathlib, or a goal made from them has to wait for their next upgrade, or it
has to carry its own adjusted copies, which would put the fidelity of every statement in question.

## What the trial does

`statements.txt` lists the 145 files in that folder that hold at least one statement tagged
`research solved` at that commit. Settled statements first: nothing is at stake if one of them
turns out not to build.

The workflow, on a GitHub-hosted machine that is thrown away afterwards:

1. installs Lean 4.36.0, checked against its published hash;
2. fetches Formal Conjectures at the pinned commit and Mathlib `v4.36.0`, with Mathlib's build
   cache. The root package asks for Mathlib first, so its release wins over the older one that
   Formal Conjectures asks for;
3. builds their shared library, then each listed file by itself, and records what built, how long
   it took and the first error.

Nothing of theirs is copied into this repository. It judges nothing and proves nothing.

**Do not run this on a machine you care about.** Building a dependency runs that dependency's
code, with the network.

## Result

Not yet run. This section will say what the first run found.

## Licence and credit

The files here are Apache-2.0, copyright 2026 The Colony. The statements are the work of The
Formal Conjectures Authors, under Apache-2.0, and stay in their repository.

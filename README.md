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
   cache. The root package asks for Mathlib last, so its release wins over the older one that
   Formal Conjectures asks for;
3. builds their shared library, then each listed file by itself, and records what built, how long
   it took and the first error.

Nothing of theirs is copied into this repository. It judges nothing and proves nothing.

**Do not run this on a machine you care about.** Building a dependency runs that dependency's
code, with the network.

## Result for the settled statements (2026-11-28)

Run [46159805902](https://github.com/colpg/proving-ground-oeis-trial/actions/runs/46159805902), at
commit `af7cf14` of this repository, Lean 4.36.0, Mathlib `v4.36.0`, Formal Conjectures `f606af1`.

**As they stand, none of the files can be used.** Every statement file imports the repository's
shared library, `FormalConjecturesUtil`, which imports all 266 files of its staging area for
Mathlib. Under Mathlib `v4.36.0` that library does not build: 34 error lines in at least 17 files
before the build stopped. 14 of them are lemmas that Mathlib has since taken in itself ("has
already been declared"); the rest are changes in Mathlib's own names and proofs.

**Copied on to Mathlib alone, 135 of the 145 build.** When the library fails, the script copies
each file on the machine and makes four mechanical changes: the import of the shared library
becomes an import of Mathlib; an import of another OEIS file becomes an import of its copy; the
attribute entries the library defines (`category`, `AMS`, `formal_proof`, `question`) are dropped;
and the line that switches off one of the library's linters is dropped. Every line that begins a
theorem or a definition is the same in the copy as in the original.

| | Files |
| --- | --- |
| Hold a settled statement | 145 |
| Not copied: names the staging area directly | 1 |
| Copies that built | 135 |
| Copies that did not build | 9 |

A copy that built took 8.3 seconds at the median and 12.9 at the most. The nine that did not:

| OEIS | First error |
| --- | --- |
| 2897 | Unknown constant MvPolynomial.coeff |
| 34693 | unsolved goals |
| 38552 | Unknown identifier IsFundamentalDiscr |
| 63880 | Invalid field IsPrimitive: The environment does not contain Set.IsPrimitive, so it is not possible t |
| 103662 | Unknown constant Membership.mem.symm |
| 185895 | Unknown identifier coeff |
| 226163 | Unknown constant Nat.nth_prime_five_eq_thirteen |
| 358684 | No goals to be solved |
| 381355 | Application type mismatch: The argument |

Some of these need a definition from the staging area that the file does not name
(`IsFundamentalDiscr`, `Set.IsPrimitive`); others meet a name that Mathlib has changed.

### What this does and does not show

- It shows that most of the statements need nothing from Formal Conjectures but its bookkeeping,
  and that under the judge's Lean they still elaborate.
- It does not show that a copy means what the original means. The text of each statement is
  unchanged, but it is read against a newer Mathlib, and a definition there could have changed
  between the two releases. A goal made from copies would have to say so, and mark each
  statement's fidelity `unreviewed` until someone has compared.
- Nothing was judged. The settled statements are stated here without their proofs.

Two of the earlier runs failed for reasons that were this trial's own and say nothing about the
statements: one named modules in a form Lake does not read, one set an option Lake did not know.

## Result for the open statements (2026-11-28)

Run [46162023062](https://github.com/colpg/proving-ground-oeis-trial/actions/runs/46162023062), the
same trial on `open.txt`: the 232 files of the folder that hold at least one statement tagged
`research open` at that commit. 23 of them are in the settled list too.

| | Files | Open statements in them |
| --- | --- | --- |
| Hold an open statement | 232 | 392 |
| Not copied: names the staging area directly | 2 | 2 |
| Copies that built | 198 | 326 |
| Copies that did not build | 32 | 64 |

A copy that built took 7.0 seconds at the median and 21.8 at the most. Of the 32 that did not,
26 stop at a name that only the staging area defines (`Nat.triangular`, `Nat.IsPractical`,
`Nat.kthPrimorial`, the polygonal numbers, small facts about the n-th prime, `Set.HasDensity`),
and 6 at a proof or a type that the newer Mathlib reads differently.

| OEIS | First error |
| --- | --- |
| 2 | Invalid field HasDensity: The environment does not contain Set.HasDensity, so it is not possible to  |
| 5153 | Unknown constant Nat.IsPractical |
| 17666 | Unknown constant Nat.IsPractical |
| 34693 | unsolved goals |
| 38552 | Unknown identifier IsFundamentalDiscr |
| 63880 | Invalid field IsPrimitive: The environment does not contain Set.IsPrimitive, so it is not possible t |
| 103662 | Unknown constant Membership.mem.symm |
| 108129 | Type mismatch: After simplification, term |
| 110475 | unsolved goals |
| 189409 | Unknown constant Nat.kthPrimorial |
| 197630 | Unknown constant Nat.nth_prime_five_eq_thirteen |
| 210186 | Unknown constant Nat.kthPrimorial |
| 217317 | No goals to be solved |
| 228425 | Unknown constant Nat.polygonalNumber |
| 234694 | Unknown constant Nat.nth_prime_five_eq_thirteen |
| 236097 | Unknown constant Nat.nth_prime_five_eq_thirteen |
| 236566 | Unknown constant Nat.nth_prime_six_eq_seventeen |
| 237413 | Unknown constant Nat.nth_prime_six_eq_seventeen |
| 238585 | Unknown constant Nat.nth_prime_six_eq_seventeen |
| 238902 | Invalid field IsTriangular: The environment does not contain Nat.IsTriangular, so it is not possible |
| 240088 | Unknown constant Nat.triangular |
| 242775 | Unknown constant Nat.nth_prime_five_eq_thirteen |
| 251758 | Unknown constant Nat.kthPrimorial |
| 253187 | Unknown constant Nat.polygonalNumber |
| 255916 | Unknown constant Nat.generalizedPolygonalNumber |
| 256544 | Unknown constant Nat.triangular |
| 262403 | Unknown constant Nat.triangular |
| 262446 | Unknown constant Nat.triangular |
| 262813 | Unknown constant Nat.triangular |
| 262880 | Unknown constant Nat.triangular |
| 331631 | No goals to be solved |
| 401006 | Application type mismatch: The argument |

So a goal made from copies could offer 315 open statements today, not 326. **Correction, found when the
first batch was laid out as a goal:** 11 of the 326, in 9 files (A053067, A070518, A071532, A086766,
A102847, A107247, A113257, A113271, A116150), name a value that their file defines as `sorry` for the
solver to supply. Their copies build, which is all this trial tested, but no answer to them can be
judged: any proof rests on that `sorry`. Building is not the same as answerable, and the trial's
tables above count only the first. The 26 files that need a
definition from the staging area could follow if those few definitions were copied with them,
which is a larger change than the four above and would have to be shown just as plainly.

## Licence and credit

The files here are Apache-2.0, copyright 2026 The Colony. The statements are the work of The
Formal Conjectures Authors, under Apache-2.0, and stay in their repository.

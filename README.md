# A build trial: the open graph conjectures of Written on the Wall II

This branch is a trial, not a goal. It asks one question: do the seven files of Formal Conjectures
that hold an open conjecture of the program Graffiti, and the nine files of its own library that
define the graph invariants those conjectures use, build under the Lean release that Proving
Ground's judge runs (4.36.0, with Mathlib `v4.36.0`), when they are copied with the mechanical
changes that `tools/import_wow.py` lists? The workflow's result is the answer.

The copies are of Lean code under Apache-2.0, each with its header and a notice of the changes.
Their comments are dropped.

/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
This file is a copy of FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean from
https://github.com/google-deepmind/formal-conjectures
at commit f606af160664c5a10952e9a957b100a1cd45bbeb, changed by tools/import_wow.py of this
repository, and in no other way: imports of their shared library and of parts of Mathlib are imports of
Mathlib and of this goal's copies, the attribute entries category, AMS, formal_proof and question are
dropped, and every comment and docstring after the licence header is dropped. No statement and no
definition is changed.
-/

module

public import Mathlib
public import Wow.Lib.Connectivity
public import Wow.Lib.Degrees
public import Wow.Lib.Domination
public import Wow.Lib.Eccentricity
public import Wow.Lib.Independence
public import Wow.Lib.Induced
public import Wow.Lib.LargestInducedTree
public import Wow.Lib.PathCover
public import Wow.Lib.VertexDistance

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture199

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem conjecture199 (G : SimpleGraph α) (h : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

example (G : SimpleGraph (Fin 3)) : 0 ≤ largestInducedTreeSize G := Nat.zero_le _

theorem vertexConnectivity_empty : vertexConnectivity (⊥ : SimpleGraph (Fin 0)) = 0 := by
  simp

theorem vertexConnectivity_singleton : vertexConnectivity (⊤ : SimpleGraph (Fin 1)) = 0 := by
  simp

theorem vertexConnectivity_disconnected : vertexConnectivity (⊥ : SimpleGraph (Fin 2)) = 0 := by
  exact vertexConnectivity_eq_zero_of_not_connected _ not_connected_bot

theorem vertexConnectivity_complete_three : vertexConnectivity (⊤ : SimpleGraph (Fin 3)) = 2 := by
  classical
  rw [vertexConnectivity, if_neg (by decide)]
  apply le_antisymm
  · exact csInf_le' ⟨{0, 1}, by decide, Or.inr (by decide)⟩
  · refine le_csInf ?_ ?_
    · exact ⟨2, {0, 1}, by decide, Or.inr (by decide)⟩
    · rintro k ⟨S, rfl, hS⟩
      exact (by decide +kernel : ∀ S : Finset (Fin 3),
        (¬((⊤ : SimpleGraph (Fin 3)).induce ((S : Set (Fin 3))ᶜ)).Connected ∨
          S.card = Fintype.card (Fin 3) - 1) → 2 ≤ S.card) S hS

end WrittenOnTheWallII.GraphConjecture199

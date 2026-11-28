/-
Copyright 2026 The Formal Conjectures Authors.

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
This file is a copy of FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean from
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

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def distToSet (G : SimpleGraph α) (v : α) (S : Set α) : ℕ :=
  open scoped Classical in
  if h : S.toFinset.Nonempty then
    (S.toFinset.image (fun s => G.dist v s)).min' (Finset.Nonempty.image h _)
  else 0

noncomputable def averageDistance (G : SimpleGraph α) : ℝ :=
  if Fintype.card α > 1 then
    (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) /
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))
  else
    0

def isInducedPath (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length, G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

noncomputable def path (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

theorem length_le_path_of_isInducedPath (G : SimpleGraph α) (l : List α)
    (hl : G.isInducedPath l) : l.length ≤ path G := by
  classical
  unfold path
  let inducedPaths := Finset.univ.filter (fun s : Finset α ↦
    ∃ vertices : List α, vertices.toFinset = s ∧ G.isInducedPath vertices)
  have hmem : l.toFinset ∈ inducedPaths := by
    simp [inducedPaths]
    exact ⟨l, rfl, hl⟩
  have hcard : l.toFinset.card ∈ inducedPaths.image Finset.card :=
    Finset.mem_image.mpr ⟨l.toFinset, hmem, rfl⟩
  change l.length ≤ (inducedPaths.image Finset.card).max.getD 0
  rw [← List.toFinset_card_of_nodup hl.1]
  have hle := Finset.le_max hcard
  cases hmaximum : (inducedPaths.image Finset.card).max with
  | bot => simp [hmaximum] at hle
  | coe maximum =>
      rw [hmaximum] at hle
      have hleNat : l.toFinset.card ≤ maximum := WithBot.coe_le_coe.mp hle
      simpa [hmaximum, Option.getD] using hleNat

theorem path_le_of_isInducedPath_length_le (G : SimpleGraph α) (k : ℕ)
    (h : ∀ l : List α, G.isInducedPath l → l.length ≤ k) : path G ≤ k := by
  classical
  unfold path
  let inducedPaths := Finset.univ.filter (fun s : Finset α ↦
    ∃ vertices : List α, vertices.toFinset = s ∧ G.isInducedPath vertices)
  change (inducedPaths.image Finset.card).max.getD 0 ≤ k
  have hmax : (inducedPaths.image Finset.card).max ≤ (k : WithBot ℕ) := by
    apply Finset.max_le
    intro cardinality hcardinality
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hcardinality
    obtain ⟨_, vertices, rfl, hvertices⟩ := Finset.mem_filter.mp hs
    rw [List.toFinset_card_of_nodup hvertices.1]
    exact WithBot.coe_le_coe.mpr (h vertices hvertices)
  cases hmaximum : (inducedPaths.image Finset.card).max with
  | bot => exact Nat.zero_le k
  | coe maximum =>
      have : maximum ≤ k := by
        rw [hmaximum] at hmax
        exact WithBot.coe_le_coe.mp hmax
      simpa [hmaximum, Option.getD] using this

theorem path_le_of_not_exists_inducedPath_succ (G : SimpleGraph α) (k : ℕ)
    (h : ¬ ∃ e : Fin (k + 1) → α, Function.Injective e ∧
      ∀ i j : Fin (k + 1), G.Adj (e i) (e j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) : path G ≤ k := by
  classical
  apply path_le_of_isInducedPath_length_le G k
  intro l hl
  by_contra hlength
  have hprefix : k + 1 ≤ l.length := by omega
  apply h
  let e : Fin (k + 1) → α := fun i ↦ l.get ⟨i.val, lt_of_lt_of_le i.isLt hprefix⟩
  refine ⟨e, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact congrArg (fun n : Fin l.length ↦ n.val) (hl.1.injective_get hij)
  · intro i j
    simpa only [e] using
      hl.2 ⟨i.val, lt_of_lt_of_le i.isLt hprefix⟩ ⟨j.val, lt_of_lt_of_le j.isLt hprefix⟩

noncomputable def ecc (G : SimpleGraph α) (S : Set α) : ℕ :=
  open scoped Classical in
  let s_comp := Finset.univ.filter (fun v => v ∉ S)
  if h : s_comp.Nonempty then
    (s_comp.image (fun v => distToSet G v S)).max' (Finset.Nonempty.image h _)
  else 0

noncomputable def distMin (G : SimpleGraph α) (S : Set α) : ℕ :=
  open scoped Classical in
  let pairs := (S.toFinset ×ˢ S.toFinset).filter (fun p => p.1 ≠ p.2)
  if h : pairs.Nonempty then
    (pairs.image (fun p => G.dist p.1 p.2)).min' (Finset.Nonempty.image h _)
  else 0

noncomputable def eccSet (G : SimpleGraph α) (S : Set α) : ℕ :=
  let dists := Finset.univ.image (fun v => distToSet G v S)
  if h : dists.Nonempty then dists.max' h else 0

noncomputable def distMaxSet (G : SimpleGraph α) (S : Set α) : ℕ :=
  open scoped Classical in
  let members := Finset.univ.filter (fun v : α => v ∈ S)
  (members ×ˢ members).sup (fun p => G.dist p.1 p.2)

noncomputable def distAvgSet (G : SimpleGraph α) (S : Set α) : ℝ :=
  open scoped Classical in
  let pairs := (S.toFinset ×ˢ S.toFinset).filter (fun p => p.1 ≠ p.2)
  if pairs.Nonempty then
    (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / (pairs.card : ℝ)
  else 0

noncomputable def distavg (G : SimpleGraph α) (S : Set α) : ℝ :=
  if Fintype.card α > 0 then
    (∑ v ∈ Finset.univ, (distToSet G v S : ℝ)) / (Fintype.card α : ℝ)
  else
    0

def graphSquare (G : SimpleGraph α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ G.edist u v ≤ 2
  symm.symm _ _ := fun ⟨hne, hd⟩ => ⟨hne.symm, by rwa [edist_comm]⟩
  loopless.irrefl v := by simp

noncomputable def isInducedC4 (G : SimpleGraph α) [DecidableRel G.Adj]
    (a b c d : α) : Bool :=

  let check (p q r s : α) : Bool :=
    G.Adj p q && G.Adj q r && G.Adj r s && G.Adj s p &&
    !G.Adj p r && !G.Adj q s
  check a b c d || check a b d c || check a c b d

noncomputable def countInducedC4 (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α,
    if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
       isInducedC4 G a b c d = true then 1 else 0) / 24

def bfs_dist_aux (G : SimpleGraph α) [DecidableRel G.Adj] (target : α) : ℕ → ℕ → Finset α → ℕ
  | 0, _, _ => 0
  | fuel + 1, depth, reached =>
    if target ∈ reached then depth
    else bfs_dist_aux G target fuel (depth + 1) (G.bfsStep reached)

def computable_dist (G : SimpleGraph α) [DecidableRel G.Adj] (u v : α) : ℕ :=
  if u = v then 0
  else bfs_dist_aux G v (Fintype.card α) 1 (G.bfsStep {u})

def computableDistMin (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : ℕ :=
  let pairs := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  if h : pairs.Nonempty then
    (pairs.image (fun p => computable_dist G p.1 p.2)).min' (Finset.Nonempty.image h _)
  else 0

def computable_avg_dist (G : SimpleGraph α) [DecidableRel G.Adj] : ℚ :=
  if Fintype.card α > 1 then
    (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (computable_dist G u v : ℚ)) /
      ((Fintype.card α : ℚ) * ((Fintype.card α : ℚ) - 1))
  else 0

private lemma mem_iterate_bfsStep_dist_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (u w : α) (n : ℕ) (hw : w ∈ G.bfsStep^[n] {u}) : G.dist u w ≤ n := by
  induction n generalizing w with
  | zero => simp at hw; subst hw; simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp] at hw
    simp only [mem_bfsStep] at hw
    rcases hw with hw | ⟨a, ha_mem, hadj⟩
    · exact Nat.le_succ_of_le (ih w hw)
    · by_cases ha : a = u
      · subst ha
        exact le_trans (dist_le (.cons hadj .nil))
          (by simp [Walk.length_cons])
      · by_cases hd : G.dist u a = 0
        · rw [dist_eq_zero_iff_eq_or_not_reachable] at hd
          rcases hd with rfl | hd
          · exact absurd rfl ha
          · have : ¬G.Reachable u w := fun hr =>
              hd (hr.elim (fun p => (p.append (.cons hadj.symm .nil)).reachable))
            rw [dist_eq_zero_of_not_reachable this]; omega
        · obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero hd
          have ha_dist := ih a ha_mem
          exact le_trans (dist_le (p.append (.cons hadj .nil)))
            (by simp [Walk.length_append, Walk.length_cons, Walk.length_nil, hp]; omega)

private lemma dist_le_mem_iterate_bfsStep (G : SimpleGraph α) [DecidableRel G.Adj]
    (u w : α) (n : ℕ) (hdist : G.dist u w ≤ n) (hreach : w = u ∨ G.Reachable u w) :
    w ∈ G.bfsStep^[n] {u} := by
  induction n generalizing w with
  | zero =>
    rcases hreach with rfl | hr
    · exact Finset.mem_singleton_self _
    · have h0 := Nat.le_zero.mp hdist
      rw [dist_eq_zero_iff_eq_or_not_reachable] at h0
      rcases h0 with h0 | h0
      · subst h0; exact Finset.mem_singleton_self _
      · exact absurd hr h0
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp]
    simp only [mem_bfsStep]
    by_cases hle : G.dist u w ≤ n
    · left; exact ih w hle hreach
    · right
      have hdist_eq : G.dist u w = n + 1 := by omega
      obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero (by omega : G.dist u w ≠ 0)
      have hlen : p.length = n + 1 := by omega
      refine ⟨p.getVert n, ?_, ?_⟩
      · exact ih _ (le_trans (dist_le (p.take n))
          (by rw [Walk.take_length]; omega)) (Or.inr (p.take n).reachable)
      · have := p.adj_getVert_succ (show n < p.length from by omega)
        rwa [show n + 1 = p.length from by omega, p.getVert_length] at this

theorem dist_eq_computable (G : SimpleGraph α) [DecidableRel G.Adj] (u v : α) :
    G.dist u v = computable_dist G u v := by
  unfold computable_dist
  split_ifs with h
  · subst h; simp [dist_self]
  · symm
    suffices hsuff : ∀ (fuel depth : ℕ) (reached : Finset α),
        (∀ w, w ∈ reached ↔ w ∈ G.bfsStep^[depth] {u}) →
        (∀ d, d < depth → v ∉ G.bfsStep^[d] {u}) →
        fuel + depth ≥ Fintype.card α + 1 →
        G.bfs_dist_aux v fuel depth reached = G.dist u v by
      exact hsuff (Fintype.card α) 1 (G.bfsStep {u})
        (fun w => by simp)
        (fun d hd => by
          have := Nat.lt_of_lt_of_le hd (Nat.le_refl 1)
          interval_cases d; simp [Finset.mem_singleton]; exact Ne.symm h)
        (by omega)
    intro fuel
    induction fuel with
    | zero =>
      intro depth reached h_inv h_not_found h_fuel
      simp [bfs_dist_aux]
      symm; rw [dist_eq_zero_iff_eq_or_not_reachable]
      right; intro hr
      have hpos := hr.pos_dist_of_ne h
      obtain ⟨p, hp_path, hp_len⟩ := hr.exists_path_of_dist
      have : G.dist u v < depth := by
        calc G.dist u v = p.length := hp_len.symm
          _ < Fintype.card α := hp_path.length_lt
          _ < depth := by omega
      exact h_not_found (G.dist u v) this
        (dist_le_mem_iterate_bfsStep G u v _ (le_refl _) (Or.inr hr))
    | succ fuel ih =>
      intro depth reached h_inv h_not_found h_fuel
      simp only [bfs_dist_aux]
      split_ifs with hv
      ·
        have hle := mem_iterate_bfsStep_dist_le G u v depth ((h_inv v).mp hv)

        by_contra hne
        have hlt : G.dist u v < depth := by omega
        have hreach : G.Reachable u v := G.reachable_of_mem_iterate_bfsStep ((h_inv v).mp hv)
        exact h_not_found (G.dist u v) hlt
          (dist_le_mem_iterate_bfsStep G u v _ le_rfl (Or.inr hreach))
      ·
        have h_inv' : ∀ w, w ∈ G.bfsStep reached ↔
            w ∈ G.bfsStep^[depth + 1] {u} := by
          intro w
          have heq : G.bfsStep reached = G.bfsStep (G.bfsStep^[depth] {u}) := by
            ext x; simp only [mem_bfsStep, h_inv]
          rw [heq, Function.iterate_succ', Function.comp]
        exact ih (depth + 1) (G.bfsStep reached) h_inv'
          (fun d hd => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | hd
            · exact h_not_found d (by omega)
            · subst hd; rwa [h_inv] at hv)
          (by omega)

theorem distMin_eq_computableDistMin (G : SimpleGraph α) [DecidableRel G.Adj]
    (S : Finset α) : distMin G (S : Set α) = computableDistMin G S := by
  unfold distMin computableDistMin
  simp only [Finset.toFinset_coe]
  split_ifs
  · congr 1
    ext n
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (dist_eq_computable G p.1 p.2).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, dist_eq_computable G p.1 p.2⟩
  · rfl

theorem avg_dist_eq_computable (G : SimpleGraph α) [DecidableRel G.Adj] :
    averageDistance G = (computable_avg_dist G : ℝ) := by
  unfold averageDistance computable_avg_dist
  split_ifs with h
  ·
    have hnum : (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) =
        ↑(∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (computable_dist G u v : ℚ)) := by
      push_cast
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      simp [dist_eq_computable]
    rw [hnum]
    push_cast
    ring
  · simp

noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

noncomputable def evenDistancePairs (G : SimpleGraph α) : Finset (α × α) :=
  Finset.univ.filter (fun p => G.dist p.1 p.2 % 2 = 0 ∧ G.dist p.1 p.2 > 0)

noncomputable def minEvenDistance (G : SimpleGraph α) : ℕ :=
  letI pairs := G.evenDistancePairs
  if h : pairs.Nonempty then
    letI dists := pairs.image (fun p => G.dist p.1 p.2)
    (dists.min' (Finset.Nonempty.image h _))
  else 0

noncomputable def maxEvenDistance (G : SimpleGraph α) : ℕ :=
  letI pairs := G.evenDistancePairs
  if h : pairs.Nonempty then
    letI dists := pairs.image (fun p => G.dist p.1 p.2)
    (dists.max' (Finset.Nonempty.image h _))
  else 0

noncomputable def averageEvenDistance (G : SimpleGraph α) : ℚ :=
  letI pairs := G.evenDistancePairs
  if pairs.card > 0 then
    (∑ p ∈ pairs, (G.dist p.1 p.2 : ℚ)) / (pairs.card : ℚ)
  else 0

end SimpleGraph

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

open Filter

namespace Erdos642

def CyclesHaveMoreVerticesThanChords {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → {e : Sym2 V | c.IsChord e}.ncard < c.length

open scoped Classical in
noncomputable def maxEdges (n : ℕ) : ℕ :=
  (Finset.univ.filter fun G : SimpleGraph (Fin n) => CyclesHaveMoreVerticesThanChords G).sup
    fun G => G.edgeSet.ncard

theorem cyclesHaveMoreVerticesThanChords_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) : CyclesHaveMoreVerticesThanChords G := by
  sorry

theorem cyclesHaveMoreVerticesThanChords_comap {V W : Type*} {G : SimpleGraph V}
    (hG : CyclesHaveMoreVerticesThanChords G) {f : W → V} (hf : Function.Injective f) :
    CyclesHaveMoreVerticesThanChords (G.comap f) := by
  sorry

open scoped Classical in
theorem le_maxEdges {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : CyclesHaveMoreVerticesThanChords G) : G.edgeSet.ncard ≤ maxEdges n := by
  sorry

theorem exists_maxEdges (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), CyclesHaveMoreVerticesThanChords G ∧
      G.edgeSet.ncard = maxEdges n := by
  sorry

theorem maxEdges_le_choose_two (n : ℕ) : maxEdges n ≤ n.choose 2 := by
  sorry

theorem maxEdges_zero : maxEdges 0 = 0 := by
  sorry

theorem isBigO_iff_uniform_edge_bound :
    ((fun n : ℕ => (maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ))) ↔
      ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        CyclesHaveMoreVerticesThanChords G → (G.edgeSet.ncard : ℝ) ≤ C * n := by
  sorry

open scoped Classical in
theorem three_mul_sub_seven_le_maxEdges (n : ℕ) (hn : 6 ≤ n) : 3 * n - 7 ≤ maxEdges n := by
  sorry

theorem maxEdges_one : maxEdges 1 = 0 := by
  sorry

theorem maxEdges_two : maxEdges 2 = 1 := by
  sorry

theorem maxEdges_three : maxEdges 3 = 3 := by
  sorry

theorem maxEdges_four : maxEdges 4 = 6 := by
  sorry

open scoped Classical in
theorem maxEdges_five : maxEdges 5 = 9 := by
  sorry

open scoped Classical in
theorem maxEdges_six : maxEdges 6 = 11 := by
  sorry

open scoped Classical in
theorem exists_degree_le_seven_of_doubling {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (side : V → Bool) (hbip : ∀ u v : V, G.Adj u v → side u ≠ side v)
    (hG : CyclesHaveMoreVerticesThanChords G)
    (hexp : ∀ (b : Bool) (X : Finset V), X.Nonempty → (∀ x ∈ X, side x = b) →
      4 * X.card ≤ Fintype.card V →
      2 * X.card ≤ (X.biUnion fun x => G.neighborFinset x).card) :
    ∃ v : V, G.degree v ≤ 7 := by
  sorry

open scoped Classical in
theorem maxEdges_le_subexp (n : ℕ) (hn : 3 ≤ n) :
    (maxEdges n : ℝ) ≤
      12 * (n : ℝ) * Real.exp (Real.sqrt (2 * Real.log 3 * Real.log (n : ℝ))) := by
  sorry

open scoped Classical in
theorem exists_bipartite_chordLight_highGirth
    (r R g₀ M_min : ℕ) (hr : 3 ≤ r) (hR : 2 ≤ R) :
    ∃ (nA M : ℕ) (G : SimpleGraph (Fin nA ⊕ Fin M)),
      M_min ≤ M ∧
      (∀ a₁ a₂ : Fin nA, ¬ G.Adj (Sum.inl a₁) (Sum.inl a₂)) ∧
      (∀ b₁ b₂ : Fin M, ¬ G.Adj (Sum.inr b₁) (Sum.inr b₂)) ∧
      1 ≤ nA ∧
      R * nA ≤ M ∧
      (∀ b : Fin M, G.degree (Sum.inr b) = r) ∧
      (∀ b₁ b₂ : Fin M, b₁ ≠ b₂ →
        G.neighborFinset (Sum.inr b₁) ≠ G.neighborFinset (Sum.inr b₂)) ∧
      (∀ (v : Fin nA ⊕ Fin M) (c : G.Walk v v), c.IsCycle → g₀ < c.length) ∧
      CyclesHaveMoreVerticesThanChords G := by
  sorry

open scoped Classical in
theorem exists_bipartite_chordLight_minDegree_highGirth (d g₀ : ℕ) (hd : 1 ≤ d) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      d + 1 ≤ n ∧
      G.IsBipartite ∧
      (∀ v : Fin n, d ≤ G.degree v) ∧
      (∀ (v : Fin n) (c : G.Walk v v), c.IsCycle → g₀ < c.length) ∧
      CyclesHaveMoreVerticesThanChords G := by
  sorry

theorem tendsto_maxEdges_div_atTop :
    Tendsto (fun n : ℕ => (maxEdges n : ℝ) / (n : ℝ)) atTop atTop := by
  sorry

theorem not_uniform_edge_bound :
    ¬ ∃ C : ℝ, ∀ n : ℕ, (maxEdges n : ℝ) ≤ C * (n : ℝ) := by
  sorry

theorem not_erdos_642 :
    ¬ ((fun n : ℕ => (maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ))) := by
  sorry

end Erdos642

end

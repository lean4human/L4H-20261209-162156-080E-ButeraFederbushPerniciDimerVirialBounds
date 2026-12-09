import Mathlib

/-- An unordered matching of size k on Fin n is a set of k non-loop edges
whose vertex sets are pairwise disjoint. -/
def dimerVirialMatching (n k : ℕ) :=
  { M : Finset (Sym2 (Fin n)) // M.card = k ∧
    (∀ e ∈ M, ¬ e.IsDiag) ∧
    (M : Set (Sym2 (Fin n))).Pairwise (fun e f => Disjoint e.toFinset f.toFinset) }

/-- The number of i-edge matchings all of whose edges belong to G. -/
noncomputable def dimerVirialMatchingCount {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) : ℕ :=
  Nat.card {M : dimerVirialMatching n i // ∀ e ∈ M.val, e ∈ G.edgeSet}

/-- The maximum size of a matching of G. -/
noncomputable def dimerVirialMatchingNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sSup {i | 0 < dimerVirialMatchingCount G i}

/-- The graph is connected and stays connected when any vertex is deleted. -/
def dimerVirialBiconnected {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v, (G.induce {v}ᶜ).Connected

/-- Butera, Federbush and Pernici, arXiv:1502.06734v2, § IV.B, Eq. (1) for k ≤ 4. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∃ d, G.IsRegularOfDegree d) → dimerVirialBiconnected G →
      ∀ k i : ℕ, 2 ≤ k → k ≤ 4 → i + k ≤ dimerVirialMatchingNumber G →
        (fwdDiff 1)^[k]
          (fun j : ℕ => Real.log ((j.factorial * dimerVirialMatchingCount G j : ℕ) : ℝ)) i ≤ 0

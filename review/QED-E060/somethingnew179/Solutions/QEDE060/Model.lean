import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The Prove2Me target for QED-E060

The three definitions below are from floration/QED, problem QED-E060.
The uniform probability is defined on labelled simple graphs.
-/

namespace OpenProblems.QEDE060

open Filter Topology

/-- Every vertex has degree five. -/
def IsFiveRegular {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v : Fin n, (G.neighborSet v).ncard = 5

/-- The fraction of labelled 5-regular graphs admitting a proper 3-colouring. -/
noncomputable def col3Prob (n : ℕ) : ℝ :=
  ({G : SimpleGraph (Fin n) | IsFiveRegular G ∧ G.Colorable 3}.ncard : ℝ) /
    ({G : SimpleGraph (Fin n) | IsFiveRegular G}.ncard : ℝ)

def Claim : Prop :=
  Tendsto (fun m : ℕ => col3Prob (2 * m)) atTop (𝓝 1)

theorem col3Prob_nonneg (n : ℕ) : 0 ≤ col3Prob n := by
  unfold col3Prob
  positivity

theorem col3Prob_le_one (n : ℕ) : col3Prob n ≤ 1 := by
  let all : Set (SimpleGraph (Fin n)) := {G | IsFiveRegular G}
  let good : Set (SimpleGraph (Fin n)) := {G | IsFiveRegular G ∧ G.Colorable 3}
  have hcard : good.ncard ≤ all.ncard := Set.ncard_le_ncard (fun _ h => h.1)
  change (good.ncard : ℝ) / (all.ncard : ℝ) ≤ 1
  by_cases h : all.ncard = 0
  · simp [h]
  · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).2 (by exact_mod_cast hcard)

/-- The three limits treated in Sections 2 and 6 of Díaz et al. imply the target limit. -/
theorem claim_of_residue_limits
    (h₀ : Tendsto (fun m : ℕ => col3Prob (6 * m)) atTop (𝓝 1))
    (h₂ : Tendsto (fun m : ℕ => col3Prob (6 * m + 2)) atTop (𝓝 1))
    (h₄ : Tendsto (fun m : ℕ => col3Prob (6 * m + 4)) atTop (𝓝 1)) :
    Claim := by
  unfold Claim
  rw [Metric.tendsto_atTop] at h₀ h₂ h₄ ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h₀ ε hε
  obtain ⟨N₂, hN₂⟩ := h₂ ε hε
  obtain ⟨N₄, hN₄⟩ := h₄ ε hε
  refine ⟨3 * (N₀ + N₂ + N₄), fun m hm => ?_⟩
  have hrange : m % 3 < 3 := Nat.mod_lt _ (by decide)
  have hres : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hres with h | h | h
  · have hm₀ : 2 * m = 6 * (m / 3) := by omega
    rw [hm₀]
    exact hN₀ (m / 3) (by omega)
  · have hm₂ : 2 * m = 6 * (m / 3) + 2 := by omega
    rw [hm₂]
    exact hN₂ (m / 3) (by omega)
  · have hm₄ : 2 * m = 6 * (m / 3) + 4 := by omega
    rw [hm₄]
    exact hN₄ (m / 3) (by omega)

end OpenProblems.QEDE060

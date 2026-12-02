/-
  Exact minimum densities of forward sampling schemes for small parameters.

  THIS FILE IS GENERATED (scripts/genlean.py). The circular strings, their
  weights and the optimal schemes were found by linear and integer
  programming outside Lean. Lean checks everything from scratch, so nothing
  here depends on trusting those programs.

  Each section proves, for one (σ, w, k):
  * `charged_ge`: every scheme has at least B charged contexts, by the
    closed-walk packing bound of `MinimizerWalks.lean`;
  * `min_density` (when present): a forward scheme with exactly B charged
    contexts exists, so the minimum density is exactly B / σ^(w+k).

  In each case the best published general lower bound (Kille et al., g′) is
  strictly smaller than B.
-/
import MinimizerDensity.Walks

open Finset

namespace Example242

open Minimizer

/-- 13 circular strings (found by linear programming outside Lean). -/
def walkList : Fin 13 → List (Fin 2) :=
  ![[0],
    [1],
    [0, 1],
    [0, 1, 1],
    [0, 0, 0, 1, 1],
    [0, 0, 1, 1, 1],
    [0, 1, 1, 1, 1],
    [0, 0, 0, 1, 0, 1],
    [0, 0, 1, 0, 1, 1],
    [0, 0, 1, 1, 0, 1],
    [0, 1, 0, 1, 1, 1],
    [0, 0, 0, 0, 0, 1, 0, 0, 1],
    [0, 0, 0, 0, 1, 1, 1, 1, 1]]

def walkLen (i : Fin 13) : ℕ := (walkList i).length

def walkStr (i : Fin 13) (n : ℕ) : Fin 2 := (walkList i).getD n 0

/-- **Lower bound:** every scheme for (σ, w, k) = (2, 4, 2) has at least 24 charged
contexts (of 64). -/
theorem charged_ge (f : Scheme (Fin 2) 4 1) : 24 ≤ chargedCount f := by
  have h := walk_packing_bound (w := 4) (m := 1) (by norm_num) f walkLen walkStr
    (by decide) (by decide +kernel)
  have hsum : ∑ i : Fin 13, (walkLen i + 4 - 1) / 4 = 24 := by decide +kernel
  omega

/-- An optimal forward scheme (found by integer programming outside Lean): the position
kept in each window, indexed by the window read as a number in base 2. -/
def bestTable : List (Fin 4) := [2, 3, 2, 2, 1, 1, 1, 1, 0, 0, 0, 2, 0, 0, 0, 0, 3, 3, 2, 2, 1, 1, 1, 1, 0, 3, 2, 2, 1, 3, 2, 3]

def bestScheme : Scheme (Fin 2) 4 1 := fun W =>
  bestTable.getD (16 * (W 0).val + 8 * (W 1).val + 4 * (W 2).val + 2 * (W 3).val + (W 4).val) 0

theorem bestScheme_forward : Forward bestScheme := by
  unfold Forward
  decide +kernel

theorem bestScheme_charged : chargedCount bestScheme = 24 := by
  unfold chargedCount
  decide +kernel

/-- **The minimum is exactly 24 of 64.** -/
theorem min_density :
    (∀ f : Scheme (Fin 2) 4 1, 24 ≤ chargedCount f) ∧
      ∃ f : Scheme (Fin 2) 4 1, Forward f ∧ chargedCount f = 24 :=
  ⟨charged_ge, bestScheme, bestScheme_forward, bestScheme_charged⟩

end Example242

namespace Example252

open Minimizer

/-- 20 circular strings (found by linear programming outside Lean). -/
def walkList : Fin 20 → List (Fin 2) :=
  ![[0],
    [1],
    [0, 0, 1],
    [0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 1, 1],
    [0, 0, 0, 1, 1, 1],
    [0, 0, 1, 1, 1, 1],
    [0, 0, 0, 0, 1, 0, 1],
    [0, 0, 0, 1, 0, 1, 1],
    [0, 0, 0, 1, 1, 0, 1],
    [0, 0, 1, 0, 1, 0, 1],
    [0, 0, 1, 0, 1, 1, 1],
    [0, 0, 1, 1, 0, 1, 1],
    [0, 0, 1, 1, 1, 0, 1],
    [0, 1, 0, 1, 0, 1, 1],
    [0, 1, 0, 1, 1, 1, 1],
    [0, 1, 1, 0, 1, 1, 1],
    [0, 1, 1, 1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
    [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1]]

def walkLen (i : Fin 20) : ℕ := (walkList i).length

def walkStr (i : Fin 20) (n : ℕ) : Fin 2 := (walkList i).getD n 0

/-- **Lower bound:** every scheme for (σ, w, k) = (2, 5, 2) has at least 39 charged
contexts (of 128). -/
theorem charged_ge (f : Scheme (Fin 2) 5 1) : 39 ≤ chargedCount f := by
  have h := walk_packing_bound (w := 5) (m := 1) (by norm_num) f walkLen walkStr
    (by decide) (by decide +kernel)
  have hsum : ∑ i : Fin 20, (walkLen i + 5 - 1) / 5 = 39 := by decide +kernel
  omega

/-- An optimal forward scheme (found by integer programming outside Lean): the position
kept in each window, indexed by the window read as a number in base 2. -/
def bestTable : List (Fin 5) := [3, 2, 4, 1, 3, 3, 4, 0, 2, 2, 4, 2, 3, 3, 4, 4, 1, 1, 1, 1, 3, 3, 1, 1, 2, 2, 4, 2, 3, 3, 4, 3, 0, 0, 4, 0, 3, 0, 4, 0, 2, 2, 4, 2, 0, 0, 4, 0, 1, 1, 1, 1, 3, 3, 1, 1, 2, 2, 4, 2, 3, 3, 4, 2]

def bestScheme : Scheme (Fin 2) 5 1 := fun W =>
  bestTable.getD (32 * (W 0).val + 16 * (W 1).val + 8 * (W 2).val + 4 * (W 3).val + 2 * (W 4).val + (W 5).val) 0

theorem bestScheme_forward : Forward bestScheme := by
  unfold Forward
  decide +kernel

theorem bestScheme_charged : chargedCount bestScheme = 39 := by
  unfold chargedCount
  decide +kernel

/-- **The minimum is exactly 39 of 128.** -/
theorem min_density :
    (∀ f : Scheme (Fin 2) 5 1, 39 ≤ chargedCount f) ∧
      ∃ f : Scheme (Fin 2) 5 1, Forward f ∧ chargedCount f = 39 :=
  ⟨charged_ge, bestScheme, bestScheme_forward, bestScheme_charged⟩

end Example252

namespace Example243

open Minimizer

/-- 55 circular strings (found by linear programming outside Lean). -/
def walkList : Fin 55 → List (Fin 2) :=
  ![[0],
    [1],
    [0, 1],
    [0, 0, 1, 0, 1],
    [0, 1, 0, 1, 1],
    [0, 1, 1, 1, 1],
    [0, 0, 0, 0, 1, 1],
    [0, 0, 1, 1, 1, 1],
    [0, 1, 1, 0, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 1, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, 1, 1],
    [0, 0, 0, 0, 0, 1, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 0, 1, 1],
    [0, 0, 0, 0, 0, 1, 1, 0, 1],
    [0, 0, 0, 0, 0, 1, 1, 1, 1],
    [0, 0, 0, 0, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 1, 0, 0, 1, 1],
    [0, 0, 0, 0, 1, 0, 1, 1, 1],
    [0, 0, 0, 0, 1, 1, 0, 0, 1],
    [0, 0, 0, 0, 1, 1, 1, 0, 1],
    [0, 0, 0, 0, 1, 1, 1, 1, 1],
    [0, 0, 0, 1, 0, 0, 0, 1, 1],
    [0, 0, 0, 1, 0, 0, 1, 1, 1],
    [0, 0, 0, 1, 0, 1, 0, 1, 1],
    [0, 0, 0, 1, 0, 1, 1, 0, 1],
    [0, 0, 0, 1, 0, 1, 1, 1, 1],
    [0, 0, 0, 1, 1, 0, 1, 0, 1],
    [0, 0, 0, 1, 1, 0, 1, 1, 1],
    [0, 0, 0, 1, 1, 1, 0, 0, 1],
    [0, 0, 0, 1, 1, 1, 0, 1, 1],
    [0, 0, 0, 1, 1, 1, 1, 0, 1],
    [0, 0, 0, 1, 1, 1, 1, 1, 1],
    [0, 0, 1, 0, 0, 1, 0, 1, 1],
    [0, 0, 1, 0, 0, 1, 1, 0, 1],
    [0, 0, 1, 0, 0, 1, 1, 1, 1],
    [0, 0, 1, 0, 1, 0, 1, 1, 1],
    [0, 0, 1, 0, 1, 1, 0, 1, 1],
    [0, 0, 1, 0, 1, 1, 1, 0, 1],
    [0, 0, 1, 0, 1, 1, 1, 1, 1],
    [0, 0, 1, 1, 0, 0, 1, 1, 1],
    [0, 0, 1, 1, 0, 1, 1, 0, 1],
    [0, 0, 1, 1, 0, 1, 1, 1, 1],
    [0, 0, 1, 1, 1, 0, 1, 0, 1],
    [0, 0, 1, 1, 1, 0, 1, 1, 1],
    [0, 0, 1, 1, 1, 1, 0, 1, 1],
    [0, 0, 1, 1, 1, 1, 1, 0, 1],
    [0, 1, 0, 1, 1, 1, 1, 1, 1],
    [0, 0, 0, 1, 0, 0, 1, 0, 0, 1],
    [0, 0, 0, 1, 0, 1, 0, 1, 1, 1],
    [0, 0, 0, 1, 1, 1, 0, 1, 0, 1],
    [0, 0, 1, 0, 0, 1, 1, 0, 1, 1],
    [0, 0, 1, 1, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 0, 1, 1, 1, 1, 1],
    [0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    [0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1]]

def walkLen (i : Fin 55) : ℕ := (walkList i).length

def walkStr (i : Fin 55) (n : ℕ) : Fin 2 := (walkList i).getD n 0

/-- Weights of the circular strings, in units of 1/432. -/
def walkWt : Fin 55 → ℕ :=
  ![432, 432, 432, 210, 228, 282, 111, 168, 246, 222, 210, 84, 126, 126, 96, 153, 195, 84, 195, 84, 42, 126, 30, 204, 156, 66, 204, 102, 30, 102, 66, 228, 102, 102, 18, 222, 48, 120, 162, 162, 48, 84, 222, 18, 84, 162, 204, 123, 6, 6, 53, 138, 66, 34, 7]

/-- **Lower bound:** every scheme for (σ, w, k) = (2, 4, 3) has at least 45 charged
contexts (of 128). The weighted packing gives 19152/432, which rounds up to 45. -/
theorem charged_ge (f : Scheme (Fin 2) 4 2) : 45 ≤ chargedCount f := by
  have h := walk_packing_bound_weighted (w := 4) (m := 2) (by norm_num) f walkLen walkStr
    (by decide) walkWt 432 (by decide +kernel)
  have hsum : ∑ i : Fin 55, walkWt i * ((walkLen i + 4 - 1) / 4) = 19152 := by decide +kernel
  omega

/-- An optimal forward scheme (found by integer programming outside Lean): the position
kept in each window, indexed by the window read as a number in base 2. -/
def bestTable : List (Fin 4) := [0, 3, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 2, 2, 1, 3, 1, 1, 3, 3, 2, 2, 1, 3, 2, 3, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, 2, 2, 0, 0, 0, 0, 2, 3, 2, 2, 1, 1, 1, 1, 0, 3, 2, 2, 1, 1, 2, 2]

def bestScheme : Scheme (Fin 2) 4 2 := fun W =>
  bestTable.getD (32 * (W 0).val + 16 * (W 1).val + 8 * (W 2).val + 4 * (W 3).val + 2 * (W 4).val + (W 5).val) 0

theorem bestScheme_forward : Forward bestScheme := by
  unfold Forward
  decide +kernel

theorem bestScheme_charged : chargedCount bestScheme = 45 := by
  unfold chargedCount
  decide +kernel

/-- **The minimum is exactly 45 of 128.** -/
theorem min_density :
    (∀ f : Scheme (Fin 2) 4 2, 45 ≤ chargedCount f) ∧
      ∃ f : Scheme (Fin 2) 4 2, Forward f ∧ chargedCount f = 45 :=
  ⟨charged_ge, bestScheme, bestScheme_forward, bestScheme_charged⟩

end Example243

#print axioms Example242.min_density
#print axioms Example252.min_density
#print axioms Example243.min_density

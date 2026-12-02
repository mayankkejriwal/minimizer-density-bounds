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

namespace Example262

open Minimizer

/-- 36 circular strings (found by linear programming outside Lean). -/
def walkList : Fin 36 → List (Fin 2) :=
  ![[0],
    [1],
    [0, 1],
    [0, 0, 1],
    [0, 1, 1],
    [0, 0, 0, 1],
    [0, 0, 1, 1],
    [0, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 1, 1, 1],
    [0, 0, 0, 1, 1, 1, 1],
    [0, 0, 1, 1, 1, 1, 1],
    [0, 1, 1, 1, 1, 1, 1],
    [0, 0, 0, 0, 0, 1, 0, 1],
    [0, 0, 0, 0, 1, 0, 1, 1],
    [0, 0, 0, 0, 1, 1, 0, 1],
    [0, 0, 0, 1, 0, 0, 1, 1],
    [0, 0, 0, 1, 0, 1, 0, 1],
    [0, 0, 0, 1, 0, 1, 1, 1],
    [0, 0, 0, 1, 1, 0, 0, 1],
    [0, 0, 0, 1, 1, 0, 1, 1],
    [0, 0, 0, 1, 1, 1, 0, 1],
    [0, 0, 1, 0, 0, 1, 1, 1],
    [0, 0, 1, 0, 1, 0, 1, 1],
    [0, 0, 1, 0, 1, 1, 0, 1],
    [0, 0, 1, 0, 1, 1, 1, 1],
    [0, 0, 1, 1, 0, 1, 0, 1],
    [0, 0, 1, 1, 0, 1, 1, 1],
    [0, 0, 1, 1, 1, 0, 1, 1],
    [0, 0, 1, 1, 1, 1, 0, 1],
    [0, 1, 0, 1, 0, 1, 1, 1],
    [0, 1, 0, 1, 1, 1, 1, 1],
    [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1],
    [0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1]]

def walkLen (i : Fin 36) : ℕ := (walkList i).length

def walkStr (i : Fin 36) (n : ℕ) : Fin 2 := (walkList i).getD n 0

/-- **Lower bound:** every scheme for (σ, w, k) = (2, 6, 2) has at least 67 charged
contexts (of 256). -/
theorem charged_ge (f : Scheme (Fin 2) 6 1) : 67 ≤ chargedCount f := by
  have h := walk_packing_bound (w := 6) (m := 1) (by norm_num) f walkLen walkStr
    (by decide) (by decide +kernel)
  have hsum : ∑ i : Fin 36, (walkLen i + 6 - 1) / 6 = 67 := by decide +kernel
  omega

end Example262


#print axioms Example262.charged_ge

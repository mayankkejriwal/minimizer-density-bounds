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

namespace Example422

open Minimizer

/-- 91 circular strings (found by linear programming outside Lean). -/
def walkList : Fin 91 → List (Fin 4) :=
  ![[0],
    [1],
    [2],
    [3],
    [0, 0, 1],
    [0, 0, 2],
    [0, 0, 3],
    [0, 1, 1],
    [0, 2, 1],
    [0, 2, 2],
    [0, 2, 3],
    [0, 3, 3],
    [1, 1, 2],
    [1, 1, 3],
    [1, 2, 2],
    [1, 3, 2],
    [1, 3, 3],
    [2, 2, 3],
    [2, 3, 3],
    [0, 0, 0, 1, 2],
    [0, 0, 0, 1, 3],
    [0, 0, 0, 2, 1],
    [0, 0, 0, 3, 2],
    [0, 0, 1, 1, 2],
    [0, 0, 1, 1, 3],
    [0, 0, 1, 2, 2],
    [0, 0, 1, 3, 3],
    [0, 0, 2, 1, 1],
    [0, 0, 2, 2, 1],
    [0, 0, 2, 2, 3],
    [0, 0, 2, 3, 3],
    [0, 0, 3, 1, 1],
    [0, 0, 3, 2, 2],
    [0, 0, 3, 3, 1],
    [0, 0, 3, 3, 2],
    [0, 1, 0, 1, 2],
    [0, 1, 0, 2, 3],
    [0, 1, 0, 3, 1],
    [0, 1, 1, 1, 2],
    [0, 1, 1, 2, 2],
    [0, 1, 1, 3, 3],
    [0, 1, 2, 1, 3],
    [0, 1, 2, 2, 2],
    [0, 1, 2, 3, 2],
    [0, 1, 3, 0, 2],
    [0, 1, 3, 1, 3],
    [0, 1, 3, 3, 3],
    [0, 2, 0, 3, 1],
    [0, 2, 1, 3, 1],
    [0, 2, 1, 3, 2],
    [0, 2, 2, 1, 1],
    [0, 2, 2, 2, 1],
    [0, 2, 2, 2, 3],
    [0, 2, 2, 3, 3],
    [0, 2, 3, 1, 2],
    [0, 2, 3, 3, 3],
    [0, 3, 1, 1, 1],
    [0, 3, 1, 2, 3],
    [0, 3, 1, 3, 2],
    [0, 3, 2, 1, 2],
    [0, 3, 2, 3, 1],
    [0, 3, 3, 1, 1],
    [0, 3, 3, 2, 2],
    [0, 3, 3, 3, 2],
    [1, 1, 1, 2, 3],
    [1, 1, 1, 3, 2],
    [1, 1, 2, 2, 3],
    [1, 1, 2, 3, 3],
    [1, 1, 3, 2, 2],
    [1, 1, 3, 3, 2],
    [1, 2, 1, 2, 3],
    [1, 2, 2, 3, 3],
    [1, 3, 3, 2, 2],
    [1, 3, 3, 3, 2],
    [0, 0, 0, 2, 3, 2, 3],
    [0, 0, 0, 3, 1, 3, 1],
    [0, 1, 0, 1, 2, 3, 2],
    [0, 1, 0, 2, 3, 2, 3],
    [0, 1, 0, 3, 3, 3, 1],
    [0, 1, 1, 1, 3, 0, 3],
    [0, 1, 2, 1, 3, 0, 3],
    [0, 1, 3, 1, 2, 0, 2],
    [0, 1, 3, 2, 3, 2, 1],
    [0, 2, 0, 2, 1, 1, 1],
    [0, 2, 0, 2, 3, 1, 3],
    [0, 2, 0, 3, 0, 3, 2],
    [0, 2, 1, 2, 1, 0, 3],
    [0, 3, 0, 3, 2, 2, 2],
    [1, 2, 1, 2, 3, 3, 3],
    [1, 2, 2, 2, 3, 1, 3],
    [1, 3, 1, 3, 2, 2, 2]]

def walkLen (i : Fin 91) : ℕ := (walkList i).length

def walkStr (i : Fin 91) (n : ℕ) : Fin 4 := (walkList i).getD n 0

/-- Weights of the circular strings, in units of 1/2. -/
def walkWt : Fin 91 → ℕ :=
  ![2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1]

set_option maxHeartbeats 0 in
/-- **Lower bound:** every scheme for (σ, w, k) = (4, 2, 2) has at least 156 charged
contexts (of 256). The weighted packing gives 312/2, which rounds up to 156. -/
theorem charged_ge (f : Scheme (Fin 4) 2 1) : 156 ≤ chargedCount f := by
  have h := walk_packing_bound_weighted (w := 2) (m := 1) (by norm_num) f walkLen walkStr
    (by decide +kernel) walkWt 2 (by decide +kernel)
  have hsum : ∑ i : Fin 91, walkWt i * ((walkLen i + 2 - 1) / 2) = 312 := by decide +kernel
  omega

end Example422


#print axioms Example422.charged_ge

/-
  Sampling schemes for k-mers and a lower bound on their density.

  Background. Tools such as minimap2 do not index every k-mer (substring of
  length k) of a genome. They slide a window of `w` consecutive k-mers along
  the sequence and keep one k-mer per window. A *scheme* is the rule that
  says which one. Fewer kept k-mers means a smaller index, so one wants the
  fraction kept, the *density*, to be as low as possible. Since every window
  must contain a kept k-mer, the density is at least 1/w.

  This file proves the stronger lower bound

      density ≥ ⌈(w + k) / w⌉ / (w + k),

  the simple form of the bound of Kille, Groot Koerkamp, McAdams, Liu and
  Treangen (Bioinformatics, 2024). The definitions below (forward scheme,
  charged context, density as the fraction of charged contexts of length
  w + k) were checked against that paper on 2026-11-27. The paper also proves
  two sharper forms, not formalized here; see the accompanying paper.

  Conventions. We write `k = m + 1`, so that `k ≥ 1` is built in.
  * A window of `w` consecutive k-mers is a string of `w + k - 1 = w + m`
    characters.
  * Two consecutive windows together form a *context* of `w + m + 1 = w + k`
    characters.
-/
import Mathlib

open Finset
open Fin.NatCast Fin.CommRing

namespace Minimizer

variable {α : Type*} [Fintype α] {w m : ℕ}

/-- A window: `w + m` characters, i.e. `w` consecutive k-mers with `k = m + 1`. -/
abbrev Window (α : Type*) (w m : ℕ) := Fin (w + m) → α

/-- A context: `w + m + 1` characters, i.e. two consecutive windows. -/
abbrev Context (α : Type*) (w m : ℕ) := Fin (w + m + 1) → α

/-- A (local) sampling scheme: for each window, which of its `w` k-mers to
keep, as a position `0, …, w-1` inside the window. -/
abbrev Scheme (α : Type*) (w m : ℕ) := Window α w m → Fin w

/-- The first window of a context. -/
def left (c : Context α w m) : Window α w m := fun i => c i.castSucc

/-- The second window of a context (shifted by one character). -/
def right (c : Context α w m) : Window α w m := fun i => c i.succ

/-- A scheme is *forward* if the kept position never moves backwards as the
window slides: in sequence coordinates, the position kept by the second
window is at least the position kept by the first. All minimizer schemes are
forward. -/
def Forward (f : Scheme α w m) : Prop :=
  ∀ c : Context α w m, (f (left c) : ℕ) ≤ f (right c) + 1

/-- A context is *charged* if its two windows keep different k-mers. In
sequence coordinates the first window keeps position `f (left c)` and the
second keeps `f (right c) + 1`. -/
def Charged (f : Scheme α w m) (c : Context α w m) : Prop :=
  (f (right c) : ℕ) + 1 ≠ f (left c)

instance (f : Scheme α w m) : DecidablePred (Charged f) := fun c => by
  unfold Charged; infer_instance

/-- The number of charged contexts. For a forward scheme the density is this
number divided by the number of all contexts, `|α| ^ (w + k)`: sliding along
a random sequence, a new k-mer is kept exactly when the current context is
charged. -/
def chargedCount (f : Scheme α w m) : ℕ := #{c : Context α w m | Charged f c}

/-! ### Rotating a context -/

/-- Read a context as a circular string and start `j` characters later. -/
def rot (j : Fin (w + m + 1)) (c : Context α w m) : Context α w m := fun i => c (i + j)

/-- Rotation is a bijection on contexts. -/
def rotEquiv (j : Fin (w + m + 1)) : Context α w m ≃ Context α w m where
  toFun := rot j
  invFun := rot (-j)
  left_inv c := by funext i; simp [rot]
  right_inv c := by funext i; simp [rot]

/-- The second window of a context is the first window of its rotation. -/
lemma right_rot (j : Fin (w + m + 1)) (c : Context α w m) :
    right (rot j c) = left (rot (j + 1) c) := by
  funext i
  simp only [right, left, rot]
  congr 1
  rw [← Fin.coeSucc_eq_succ]
  ring

/-! ### The key lemma: one circular string -/

/-- **Key lemma.** Among the `w + k` rotations of any context, at least
`(w + k) / w` are charged. Precisely: `w + k ≤ w · (number charged)`.

Reason: read the context as a circular string with `w + k` k-mer positions.
Window `j` keeps some position `sel j` among `j, j+1, …, j+w-1`.
* Each position is kept by at most `w` windows, so at least `(w+k)/w`
  different positions are kept.
* Each kept position `p` is kept by some window whose predecessor keeps a
  different position (otherwise every window would keep `p`, impossible since
  `w < w + k`). That rotation is charged. -/
lemma card_le_mul_charged_rot (f : Scheme α w m) (c : Context α w m) :
    w + m + 1 ≤ w * #{j : Fin (w + m + 1) | Charged f (rot j c)} := by
  set F : Fin (w + m + 1) → ℕ := fun j => (f (left (rot j c)) : ℕ) with hF
  have hFw : ∀ j, F j < w := fun j => (f (left (rot j c))).isLt
  set sel : Fin (w + m + 1) → Fin (w + m + 1) := fun j => j + ((F j : ℕ) : Fin (w + m + 1))
    with hsel
  -- (1) each position is kept by at most w windows
  have h1 : (univ : Finset (Fin (w + m + 1))).card ≤ w * (univ.image sel).card := by
    apply card_le_mul_card_image
    intro p _
    have hsub : (univ.filter (fun j => sel j = p)) ⊆
        (univ : Finset (Fin w)).image (fun t : Fin w => p - ((t.val : ℕ) : Fin (w + m + 1))) := by
      intro j hj
      rw [mem_filter] at hj
      rw [mem_image]
      refine ⟨⟨F j, hFw j⟩, mem_univ _, ?_⟩
      rw [← hj.2]
      simp [hsel]
    calc (univ.filter (fun j => sel j = p)).card
        ≤ ((univ : Finset (Fin w)).image (fun t : Fin w => p - ((t.val : ℕ) : Fin (w + m + 1)))).card :=
          card_le_card hsub
      _ ≤ (univ : Finset (Fin w)).card := card_image_le
      _ = w := by simp
  rw [card_univ, Fintype.card_fin] at h1
  -- (2) each kept position is newly kept by some window
  have h2 : (univ.image sel).card ≤ (univ.filter (fun j => sel (j + 1) ≠ sel j)).card := by
    have hsub : univ.image sel ⊆
        (univ.filter (fun j => sel (j + 1) ≠ sel j)).image (fun j => sel (j + 1)) := by
      intro p hp
      obtain ⟨j0, -, hj0⟩ := mem_image.1 hp
      by_contra hcon
      have hstep : ∀ j, sel (j + 1) = p → sel j = p := by
        intro j hj
        by_contra hne
        apply hcon
        rw [mem_image]
        exact ⟨j, mem_filter.2 ⟨mem_univ _, by rw [hj]; exact fun e => hne e.symm⟩, hj⟩
      have hall : ∀ i : ℕ, sel (j0 - (i : Fin (w + m + 1))) = p := by
        intro i
        induction i with
        | zero => simpa using hj0
        | succ i ih =>
          apply hstep
          have : j0 - ((i + 1 : ℕ) : Fin (w + m + 1)) + 1 = j0 - (i : Fin (w + m + 1)) := by
            push_cast; ring
          rw [this]; exact ih
      have hconst : ∀ j, sel j = p := by
        intro j
        have := hall ((j0 - j : Fin (w + m + 1)) : ℕ)
        rwa [Fin.cast_val_eq_self, sub_sub_cancel] at this
      have himg : univ.image sel = {p} := by
        ext x
        simp only [mem_image, mem_univ, true_and, mem_singleton]
        exact ⟨fun ⟨j, hj⟩ => hj ▸ hconst j, fun hx => ⟨j0, hx ▸ hconst j0⟩⟩
      rw [himg, card_singleton] at h1
      omega
    exact (card_le_card hsub).trans card_image_le
  -- (3) a window that keeps a different position from its predecessor is a charged rotation
  have h3 : (univ.filter (fun j => sel (j + 1) ≠ sel j)) ⊆
      univ.filter (fun j => Charged f (rot j c)) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨mem_univ _, ?_⟩
    by_contra hnc
    apply hj.2
    have heq : F (j + 1) + 1 = F j := by
      unfold Charged at hnc
      push Not at hnc
      rw [right_rot] at hnc
      exact hnc
    simp only [hsel]
    rw [← heq]
    push_cast
    ring
  calc w + m + 1 ≤ w * (univ.image sel).card := h1
    _ ≤ w * (univ.filter (fun j => sel (j + 1) ≠ sel j)).card := Nat.mul_le_mul_left _ h2
    _ ≤ w * #{j : Fin (w + m + 1) | Charged f (rot j c)} :=
        Nat.mul_le_mul_left _ (card_le_card h3)

/-! ### The theorem -/

/-- **Lower bound on density.** For any scheme with window size `w ≥ 1` and
k-mer length `k = m + 1`, over any alphabet,

    ⌈(w + k) / w⌉ · |α| ^ (w + k)  ≤  (w + k) · (number of charged contexts).

Dividing by `(w + k) · |α| ^ (w + k)`: the fraction of charged contexts, which
for a forward scheme is its density, is at least `⌈(w + k) / w⌉ / (w + k)`.
(`(n + w - 1) / w` with natural-number division is `⌈n / w⌉`.) -/
theorem charged_lower_bound (hw : 0 < w) (f : Scheme α w m) :
    ((w + m + 1 + w - 1) / w) * Fintype.card α ^ (w + m + 1)
      ≤ (w + m + 1) * chargedCount f := by
  -- every circular string has at least ⌈(w+k)/w⌉ charged rotations
  have hper : ∀ c : Context α w m,
      (w + m + 1 + w - 1) / w ≤ #{j : Fin (w + m + 1) | Charged f (rot j c)} := by
    intro c
    have h := card_le_mul_charged_rot f c
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hw, Nat.succ_mul, mul_comm]
    omega
  -- count pairs (context, rotation) with the rotation charged, in two ways
  have hswap : ∑ c : Context α w m, #{j : Fin (w + m + 1) | Charged f (rot j c)} =
      ∑ j : Fin (w + m + 1), #{c : Context α w m | Charged f (rot j c)} :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun c j => Charged f (rot j c))
  have hrot : ∀ j : Fin (w + m + 1),
      #{c : Context α w m | Charged f (rot j c)} = chargedCount f := by
    intro j
    unfold chargedCount
    rw [← card_map (rotEquiv j).toEmbedding]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact hc
    · intro hx
      exact ⟨(rotEquiv j).symm x, by
        have : rot j ((rotEquiv j).symm x) = x := (rotEquiv j).apply_symm_apply x
        rw [this]; exact hx, (rotEquiv j).apply_symm_apply x⟩
  calc ((w + m + 1 + w - 1) / w) * Fintype.card α ^ (w + m + 1)
      = ∑ _c : Context α w m, (w + m + 1 + w - 1) / w := by
        rw [sum_const, card_univ, smul_eq_mul, mul_comm]
        simp
    _ ≤ ∑ c : Context α w m, #{j : Fin (w + m + 1) | Charged f (rot j c)} :=
        sum_le_sum (fun c _ => hper c)
    _ = ∑ j : Fin (w + m + 1), #{c : Context α w m | Charged f (rot j c)} := hswap
    _ = (w + m + 1) * chargedCount f := by
        rw [sum_congr rfl (fun j _ => hrot j), sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul]

/-- The same bound, stated for forward schemes (the case where the count of
charged contexts is the density). The forward hypothesis is not needed for
the inequality itself. -/
theorem forward_density_lower_bound (hw : 0 < w) (f : Scheme α w m) (_hf : Forward f) :
    ((w + m + 1 + w - 1) / w) * Fintype.card α ^ (w + m + 1)
      ≤ (w + m + 1) * chargedCount f :=
  charged_lower_bound hw f

end Minimizer

#print axioms Minimizer.charged_lower_bound

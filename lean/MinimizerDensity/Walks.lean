/-
  A stronger lower bound on the density of sampling schemes: closed walks.

  `Minimizer.lean` proves the published bound by looking at the w + k
  rotations of a context. The same argument works for ANY circular string,
  of any length p, read through a window of w + k characters:

      at least ⌈p / w⌉ of its p contexts are charged.

  (In graph terms: any closed walk of length p in the de Bruijn graph of
  order w + k contains at least ⌈p / w⌉ charged contexts. The published
  bounds use only the closed walks obtained by rotating a context.)

  Consequently, for any family of circular strings whose contexts are all
  different,

      (number of charged contexts) ≥ Σ ⌈pᵢ / w⌉.

  The last section applies this to the binary alphabet with w = 3, k = 2,
  where it gives 15, against 14 from the best published bound, and exhibits
  a forward scheme with exactly 15 charged contexts. So the minimum density
  of a forward scheme for (σ, w, k) = (2, 3, 2) is exactly 15/32.
-/
import MinimizerDensity.Basic

open Finset
open Fin.NatCast Fin.CommRing

namespace Minimizer

variable {α : Type*} [Fintype α] {w m : ℕ}

/-! ### One circular string -/

/-- The context read from the circular string `c` (of length `q + 1`)
starting at position `j`. -/
def ctx {q : ℕ} (c : Fin (q + 1) → α) (j : Fin (q + 1)) : Context α w m :=
  fun i => c (j + ((i : ℕ) : Fin (q + 1)))

omit [Fintype α] in
lemma right_ctx {q : ℕ} (c : Fin (q + 1) → α) (j : Fin (q + 1)) :
    right (ctx (w := w) (m := m) c j) = left (ctx c (j + 1)) := by
  funext i
  simp only [right, left, ctx]
  congr 1
  simp only [Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

/-- **Closed-walk lemma.** A circular string of length `p = q + 1` has at
least `p / w` charged contexts: `p ≤ w · (number charged)`.

Reason: if `w` consecutive contexts were all uncharged, the kept position
inside the window would have to decrease by one at each step, `w` times in a
row, which is impossible for a number between `0` and `w - 1`. So every `w`
consecutive contexts contain a charged one. -/
lemma walk_charged (f : Scheme α w m) {q : ℕ} (c : Fin (q + 1) → α) :
    q + 1 ≤ w * #{j : Fin (q + 1) | Charged f (ctx c j)} := by
  set F : Fin (q + 1) → ℕ := fun j => (f (left (ctx c j)) : ℕ) with hF
  have hFw : ∀ j, F j < w := fun j => (f (left (ctx c j))).isLt
  have hnc : ∀ j, ¬ Charged f (ctx c j) → F (j + 1) + 1 = F j := by
    intro j h
    unfold Charged at h
    push Not at h
    rw [right_ctx] at h
    exact h
  -- every w consecutive contexts contain a charged one
  have hex : ∀ j, ∃ i : Fin w, Charged f (ctx c (j + ((i : ℕ) : Fin (q + 1)))) := by
    intro j
    by_contra hcon
    push Not at hcon
    have key : ∀ i : ℕ, i ≤ w → F (j + ((i : ℕ) : Fin (q + 1))) + i = F j := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h1 := hnc _ (hcon ⟨i, by omega⟩)
        have h2 := ih (by omega)
        have e : j + ((i + 1 : ℕ) : Fin (q + 1)) = j + ((i : ℕ) : Fin (q + 1)) + 1 := by
          push_cast; ring
        rw [e]
        dsimp only at h1
        omega
    have h3 := key w le_rfl
    have h4 := hFw j
    omega
  choose g hg using hex
  -- send each position to a charged position at most w - 1 steps ahead
  have h1 : (univ : Finset (Fin (q + 1))).card ≤
      w * (univ.image (fun j => j + ((g j : ℕ) : Fin (q + 1)))).card := by
    apply card_le_mul_card_image
    intro p _
    have hsub : (univ.filter (fun j => j + ((g j : ℕ) : Fin (q + 1)) = p)) ⊆
        (univ : Finset (Fin w)).image (fun t : Fin w => p - ((t.val : ℕ) : Fin (q + 1))) := by
      intro j hj
      rw [mem_filter] at hj
      rw [mem_image]
      refine ⟨g j, mem_univ _, ?_⟩
      rw [← hj.2]
      simp
    calc (univ.filter (fun j => j + ((g j : ℕ) : Fin (q + 1)) = p)).card
        ≤ ((univ : Finset (Fin w)).image
            (fun t : Fin w => p - ((t.val : ℕ) : Fin (q + 1)))).card := card_le_card hsub
      _ ≤ (univ : Finset (Fin w)).card := card_image_le
      _ = w := by simp
  rw [card_univ, Fintype.card_fin] at h1
  have h2 : univ.image (fun j => j + ((g j : ℕ) : Fin (q + 1))) ⊆
      univ.filter (fun j => Charged f (ctx c j)) := by
    intro p hp
    obtain ⟨j, -, rfl⟩ := mem_image.1 hp
    exact mem_filter.2 ⟨mem_univ _, hg j⟩
  exact h1.trans (Nat.mul_le_mul_left _ (card_le_card h2))

/-! ### The same, with positions as plain numbers

For concrete examples it is easier to describe a circular string of length
`p` by a function `s` on `0, 1, …, p - 1`, and read position `j + i` modulo
`p`. -/

/-- The context at position `j` of the circular string `s` of length `p`. -/
def ctxN (s : ℕ → α) (p j : ℕ) : Context α w m := fun i => s ((j + (i : ℕ)) % p)

omit [Fintype α] in
lemma ctx_eq_ctxN (s : ℕ → α) (q : ℕ) (j : Fin (q + 1)) :
    (ctx (fun x : Fin (q + 1) => s x.val) j : Context α w m) = ctxN s (q + 1) j.val := by
  funext i
  simp only [ctx, ctxN]
  congr 1
  rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]

/-- Closed-walk lemma, numeric form. -/
lemma walkN_charged (f : Scheme α w m) (s : ℕ → α) {p : ℕ} (hp : 0 < p) :
    p ≤ w * #{j ∈ range p | Charged f (ctxN s p j)} := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h := walk_charged f (fun x : Fin (q + 1) => s x.val)
  have hcard : #{j : Fin (q + 1) | Charged f (ctx (fun x : Fin (q + 1) => s x.val) j)} =
      #{j ∈ range (q + 1) | Charged f (ctxN s (q + 1) j)} := by
    rw [← card_map Fin.valEmbedding]
    congr 1
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.isLt, by rw [← ctx_eq_ctxN]; exact hx⟩
    · rintro ⟨hj, hc⟩
      exact ⟨⟨j, hj⟩, by rw [ctx_eq_ctxN]; exact hc, rfl⟩
  rw [hcard] at h
  exact h

/-! ### Packing closed walks -/

/-- **Closed-walk packing bound.** Take any finite family of circular
strings, the `i`-th of length `p i`, such that all the contexts read from
them are different. Then the number of charged contexts of any scheme is at
least `Σ ⌈p i / w⌉`. -/
theorem walk_packing_bound (hw : 0 < w) (f : Scheme α w m) {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (s : ι → ℕ → α) (hp : ∀ i, 0 < p i)
    (hinj : ∀ i i' : ι, ∀ j < p i, ∀ j' < p i',
      (ctxN (s i) (p i) j : Context α w m) = ctxN (s i') (p i') j' → i = i' ∧ j = j') :
    ∑ i, (p i + w - 1) / w ≤ chargedCount f := by
  have hper : ∀ i, (p i + w - 1) / w ≤ #{j ∈ range (p i) | Charged f (ctxN (s i) (p i) j)} := by
    intro i
    have h := walkN_charged f (s i) (hp i)
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hw, Nat.succ_mul, mul_comm]
    omega
  calc ∑ i, (p i + w - 1) / w
      ≤ ∑ i, #{j ∈ range (p i) | Charged f (ctxN (s i) (p i) j)} :=
        sum_le_sum (fun i _ => hper i)
    _ = #((univ : Finset ι).sigma
          (fun i => (range (p i)).filter (fun j => Charged f (ctxN (s i) (p i) j)))) :=
        (card_sigma _ _).symm
    _ ≤ chargedCount f := by
        unfold chargedCount
        apply card_le_card_of_injOn (fun x => (ctxN (s x.1) (p x.1) x.2 : Context α w m))
        · intro x hx
          rw [mem_coe, mem_sigma, mem_filter] at hx
          rw [mem_coe, mem_filter]
          exact ⟨mem_univ _, hx.2.2⟩
        · rintro ⟨i, j⟩ hx ⟨i', j'⟩ hy hxy
          rw [mem_coe, mem_sigma, mem_filter, mem_range] at hx hy
          obtain ⟨rfl, rfl⟩ := hinj i i' j hx.2.1 j' hy.2.1 hxy
          rfl

/-- **Closed-walk packing bound, with weights.** Give the `i`-th circular
string a weight `a i`, and suppose every context carries total weight at most
`D` (counting each time it occurs on each string). Then

    Σ a i · ⌈p i / w⌉  ≤  D · (number of charged contexts).

With all weights 1 and `D = 1` this is `walk_packing_bound`; in general it is
the fractional packing with weights `a i / D`. -/
theorem walk_packing_bound_weighted [DecidableEq α] (hw : 0 < w) (f : Scheme α w m)
    {ι : Type*} [Fintype ι] (p : ι → ℕ) (s : ι → ℕ → α) (hp : ∀ i, 0 < p i) (a : ι → ℕ) (D : ℕ)
    (hload : ∀ x : Context α w m,
      ∑ i, a i * #{j ∈ range (p i) | (ctxN (s i) (p i) j : Context α w m) = x} ≤ D) :
    ∑ i, a i * ((p i + w - 1) / w) ≤ D * chargedCount f := by
  have hper : ∀ i, (p i + w - 1) / w ≤ #{j ∈ range (p i) | Charged f (ctxN (s i) (p i) j)} := by
    intro i
    have h := walkN_charged f (s i) (hp i)
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hw, Nat.succ_mul, mul_comm]
    omega
  have hfib : ∀ i, #{j ∈ range (p i) | Charged f (ctxN (s i) (p i) j)} =
      ∑ x ∈ univ.filter (fun x : Context α w m => Charged f x),
        #{j ∈ range (p i) | (ctxN (s i) (p i) j : Context α w m) = x} := by
    intro i
    rw [card_eq_sum_card_fiberwise (f := fun j => (ctxN (s i) (p i) j : Context α w m))
      (t := univ.filter (fun x : Context α w m => Charged f x))]
    · apply sum_congr rfl
      intro x hx
      congr 1
      ext j
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hj, _⟩, e⟩
        exact ⟨hj, e⟩
      · rintro ⟨hj, e⟩
        exact ⟨⟨hj, e ▸ (mem_filter.1 hx).2⟩, e⟩
    · intro j hj
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩
  calc ∑ i, a i * ((p i + w - 1) / w)
      ≤ ∑ i, a i * #{j ∈ range (p i) | Charged f (ctxN (s i) (p i) j)} :=
        sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hper i))
    _ = ∑ i, ∑ x ∈ univ.filter (fun x : Context α w m => Charged f x),
          a i * #{j ∈ range (p i) | (ctxN (s i) (p i) j : Context α w m) = x} := by
        apply sum_congr rfl
        intro i _
        rw [hfib i, mul_sum]
    _ = ∑ x ∈ univ.filter (fun x : Context α w m => Charged f x),
          ∑ i, a i * #{j ∈ range (p i) | (ctxN (s i) (p i) j : Context α w m) = x} := sum_comm
    _ ≤ ∑ _x ∈ univ.filter (fun x : Context α w m => Charged f x), D :=
        sum_le_sum (fun x _ => hload x)
    _ = D * chargedCount f := by
        rw [sum_const, smul_eq_mul, mul_comm]
        rfl

/-! ### All circular strings of one length: the bound for every p ≥ w + k

Averaging the closed-walk lemma over ALL circular strings of a fixed length
`p = w + k + r` gives  density ≥ ⌈p / w⌉ / p  for every `p ≥ w + k`. Taking
`p = w + k'` with `k' ≥ k` and `k' ≡ 1 (mod w)` is the simple form of the best
published bound (Kille et al., Theorem 2), obtained here without changing
`k`. -/

/-- Rotate a circular string. -/
def rotc {q : ℕ} (j : Fin (q + 1)) (c : Fin (q + 1) → α) : Fin (q + 1) → α := fun i => c (i + j)

/-- Rotation is a bijection on circular strings. -/
def rotcEquiv {q : ℕ} (j : Fin (q + 1)) : (Fin (q + 1) → α) ≃ (Fin (q + 1) → α) where
  toFun := rotc j
  invFun := rotc (-j)
  left_inv c := by funext i; simp [rotc]
  right_inv c := by funext i; simp [rotc]

omit [Fintype α] in
lemma ctx_rotc {q : ℕ} (c : Fin (q + 1) → α) (j j' : Fin (q + 1)) :
    (ctx (rotc j c) j' : Context α w m) = ctx c (j' + j) := by
  funext i
  simp only [ctx, rotc]
  congr 1
  ring

/-- The number of circular strings whose context at position `j` is charged
does not depend on `j`. -/
lemma card_charged_ctx_eq (f : Scheme α w m) {q : ℕ} (j : Fin (q + 1)) :
    #{c : Fin (q + 1) → α | Charged f (ctx c j)} =
      #{c : Fin (q + 1) → α | Charged f (ctx c 0)} := by
  rw [← card_map (rotcEquiv j).toEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨c, hc, rfl⟩
    change Charged f (ctx (rotc j c) 0)
    rw [ctx_rotc, zero_add]
    exact hc
  · intro hx
    refine ⟨(rotcEquiv j).symm x, ?_, (rotcEquiv j).apply_symm_apply x⟩
    have e : rotc j ((rotcEquiv j).symm x) = x := (rotcEquiv j).apply_symm_apply x
    have h2 := ctx_rotc (w := w) (m := m) ((rotcEquiv j).symm x) j 0
    rw [e, zero_add] at h2
    rw [← h2]
    exact hx

/-- Split a string of length `w + k + r` into its first `w + k` characters
(a context) and the remaining `r`. -/
def splitEquiv (α : Type*) (w m r : ℕ) :
    (Fin (w + m + r + 1) → α) ≃ Context α w m × (Fin r → α) :=
  (Equiv.arrowCongr
      ((finSumFinEquiv (m := w + m + 1) (n := r)).trans (finCongr (by omega))).symm
      (Equiv.refl α)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

omit [Fintype α] in
lemma splitEquiv_fst (r : ℕ) (c : Fin (w + m + r + 1) → α) :
    (splitEquiv α w m r c).1 = ctx c 0 := by
  funext i
  simp only [splitEquiv, ctx, Equiv.trans_apply, Equiv.sumArrowEquivProdArrow_apply_fst,
    Function.comp_apply, Equiv.arrowCongr_apply, Equiv.coe_refl, id_eq, Equiv.symm_symm,
    zero_add]
  congr 1
  apply Fin.ext
  simp [Nat.mod_eq_of_lt (show (i : ℕ) < w + m + r + 1 by omega)]

/-- Among strings of length `w + k + r`, exactly `σ^r · (charged contexts)`
have a charged context at position 0. -/
lemma card_charged_ctx_zero (f : Scheme α w m) (r : ℕ) :
    #{c : Fin (w + m + r + 1) → α | Charged f (ctx c 0)} =
      chargedCount f * Fintype.card α ^ r := by
  classical
  have h : (univ.filter (fun c : Fin (w + m + r + 1) → α => Charged f (ctx c 0))).map
      (splitEquiv α w m r).toEmbedding =
      (univ.filter (fun x : Context α w m => Charged f x)) ×ˢ (univ : Finset (Fin r → α)) := by
    ext ⟨x, y⟩
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding, mem_product,
      and_true]
    constructor
    · rintro ⟨c, hc, hcx⟩
      have : (splitEquiv α w m r c).1 = x := by rw [hcx]
      rw [← this, splitEquiv_fst]
      exact hc
    · intro hx
      refine ⟨(splitEquiv α w m r).symm (x, y), ?_, (splitEquiv α w m r).apply_symm_apply _⟩
      have := splitEquiv_fst (w := w) (m := m) r ((splitEquiv α w m r).symm (x, y))
      rw [(splitEquiv α w m r).apply_symm_apply] at this
      rw [← this]
      exact hx
  rw [← card_map (splitEquiv α w m r).toEmbedding, h, card_product, card_univ]
  simp [chargedCount]

/-- **The bound for every circular length.** For every `r ≥ 0`, with
`p = w + k + r`:

    ⌈p / w⌉ · σ^p  ≤  p · σ^r · (number of charged contexts),

that is, density ≥ ⌈p / w⌉ / p for every `p ≥ w + k`. -/
theorem charged_lower_bound_long (hw : 0 < w) (f : Scheme α w m) (r : ℕ) :
    ((w + m + r + 1 + w - 1) / w) * Fintype.card α ^ (w + m + r + 1)
      ≤ (w + m + r + 1) * (chargedCount f * Fintype.card α ^ r) := by
  have hper : ∀ c : Fin (w + m + r + 1) → α,
      (w + m + r + 1 + w - 1) / w ≤ #{j : Fin (w + m + r + 1) | Charged f (ctx c j)} := by
    intro c
    have h := walk_charged f c
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hw, Nat.succ_mul, mul_comm]
    omega
  have hswap : ∑ c : Fin (w + m + r + 1) → α, #{j : Fin (w + m + r + 1) | Charged f (ctx c j)} =
      ∑ j : Fin (w + m + r + 1), #{c : Fin (w + m + r + 1) → α | Charged f (ctx c j)} :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun c j => Charged f (ctx c j))
  calc ((w + m + r + 1 + w - 1) / w) * Fintype.card α ^ (w + m + r + 1)
      = ∑ _c : Fin (w + m + r + 1) → α, (w + m + r + 1 + w - 1) / w := by
        rw [sum_const, card_univ, smul_eq_mul, mul_comm]
        simp
    _ ≤ ∑ c : Fin (w + m + r + 1) → α, #{j : Fin (w + m + r + 1) | Charged f (ctx c j)} :=
        sum_le_sum (fun c _ => hper c)
    _ = ∑ j : Fin (w + m + r + 1), #{c : Fin (w + m + r + 1) → α | Charged f (ctx c j)} := hswap
    _ = (w + m + r + 1) * (chargedCount f * Fintype.card α ^ r) := by
        rw [sum_congr rfl (fun j _ => (card_charged_ctx_eq f j).trans (card_charged_ctx_zero f r)),
          sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end Minimizer

/-! ## The smallest case where the published bound is not tight

Binary alphabet, window of w = 3 k-mers, k = 2. A context has 5 characters,
so there are 32 contexts. The best published bound gives 14 charged
contexts; the truth is 15. -/

namespace Example232

open Minimizer

/-- Eight circular strings whose 1 + 1 + 4 + 4 + 5 + 5 + 5 + 7 = 32 contexts
are exactly the 32 binary contexts of length 5, each once. -/
def walkList : Fin 8 → List (Fin 2) :=
  ![[0], [1], [0, 0, 1, 1], [0, 0, 0, 1], [0, 0, 1, 0, 1], [0, 1, 1, 1, 1], [0, 1, 0, 1, 1],
    [0, 0, 0, 0, 1, 1, 1]]

def walkLen (i : Fin 8) : ℕ := (walkList i).length

def walkStr (i : Fin 8) (n : ℕ) : Fin 2 := (walkList i).getD n 0

/-- **Lower bound: every scheme for (σ, w, k) = (2, 3, 2) has at least 15
charged contexts.** The eight circular strings force
1 + 1 + 2 + 2 + 2 + 2 + 2 + 3 = 15. -/
theorem charged_ge_15 (f : Scheme (Fin 2) 3 1) : 15 ≤ chargedCount f := by
  have h := walk_packing_bound (w := 3) (m := 1) (by norm_num) f walkLen walkStr
    (by decide) (by decide +kernel)
  have hsum : ∑ i : Fin 8, (walkLen i + 3 - 1) / 3 = 15 := by decide
  omega

/-- An optimal forward scheme, found by exhaustive search: the position kept
in each of the 16 windows, indexed by the window read as a binary number. -/
def bestTable : List (Fin 3) := [0, 2, 1, 1, 0, 0, 0, 0, 1, 2, 1, 1, 0, 2, 1, 2]

def bestScheme : Scheme (Fin 2) 3 1 := fun W =>
  bestTable.getD (8 * (W 0).val + 4 * (W 1).val + 2 * (W 2).val + (W 3).val) 0

theorem bestScheme_forward : Forward bestScheme := by
  unfold Forward
  decide +kernel

theorem bestScheme_charged : chargedCount bestScheme = 15 := by
  unfold chargedCount
  decide +kernel

/-- **The minimum is exactly 15 of 32.** Every scheme has at least 15 charged
contexts, and a forward scheme with exactly 15 exists. So the minimum density
of a forward scheme for (σ, w, k) = (2, 3, 2) is 15/32. -/
theorem min_density_232 :
    (∀ f : Scheme (Fin 2) 3 1, 15 ≤ chargedCount f) ∧
      ∃ f : Scheme (Fin 2) 3 1, Forward f ∧ chargedCount f = 15 :=
  ⟨charged_ge_15, bestScheme, bestScheme_forward, bestScheme_charged⟩

end Example232

#print axioms Minimizer.walk_packing_bound
#print axioms Minimizer.walk_packing_bound_weighted
#print axioms Minimizer.charged_lower_bound_long
#print axioms Example232.min_density_232

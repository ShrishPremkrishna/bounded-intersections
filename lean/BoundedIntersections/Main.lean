module

public import BoundedIntersections.Branching
public import BoundedIntersections.Quadratic
public import BoundedIntersections.OneOrTwo
public import BoundedIntersections.Construction

/-!
# Intersecting families with bounded intersections

The definitions and the statements of the paper. Everything else in this project serves to prove
`branching_threshold` (Proposition 1), `quadratic_threshold` (Theorem 2), `one_or_two_threshold`
(Theorem 3), `construction` (Theorem 4) and `sufficient_bounds` (Corollary 5) below.
-/

@[expose] public section

open Finset
open scoped Classical

namespace BoundedIntersections

/-- `F` consists of `s`-element subsets of the `n`-element set `Fin n`, and any two distinct members
have at least one and at most `k` common points. -/
def IsBounded {n : ℕ} (s k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ F, #A = s) ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → 1 ≤ #(A ∩ B) ∧ #(A ∩ B) ≤ k

/-- The packing bound `C(n-1,k) / C(s-1,k)`, as a rational number. -/
def packingBound (n s k : ℕ) : ℚ := ((n-1).choose k : ℚ) / ((s-1).choose k : ℚ)

/-- All members of `F` contain the point `x`, and every `k`-set of other points lies in exactly one
member. So removing `x` from the members gives the blocks of a Steiner system `S(k, s-1, n-1)`. -/
def IsPointedSteiner {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n) : Prop :=
  (∀ A ∈ F, x ∈ A) ∧ ∀ K : Finset (Fin n), #K = k → x ∉ K → ∃! A, A ∈ F ∧ K ⊆ A

section
variable {n s k : ℕ} {F : Finset (Finset (Fin n))}

lemma le_packingBound (h : k ≤ s-1) (M : ℕ) :
    (M : ℚ) ≤ packingBound n s k ↔ M * (s-1).choose k ≤ (n-1).choose k := by
  have pos : (0 : ℚ) < ((s-1).choose k : ℚ) := by exact_mod_cast Nat.choose_pos h
  rw [packingBound, le_div_iff₀ pos]
  exact_mod_cast Iff.rfl

lemma eq_packingBound (h : k ≤ s-1) (M : ℕ) :
    (M : ℚ) = packingBound n s k ↔ M * (s-1).choose k = (n-1).choose k := by
  have pos : (0 : ℚ) < ((s-1).choose k : ℚ) := by exact_mod_cast Nat.choose_pos h
  rw [packingBound, eq_div_iff pos.ne']
  exact_mod_cast Iff.rfl

/-- The `k`-sets that lie in `A` and avoid `x`. -/
def others (x : Fin n) (k : ℕ) (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (A.erase x).powersetCard k

lemma mem_others {x : Fin n} {A K : Finset (Fin n)} :
    K ∈ others x k A ↔ (K ⊆ A ∧ x ∉ K) ∧ #K = k := by
  rw [others, mem_powersetCard, subset_erase]

lemma others_unique (hF : IsBounded s k F) {x : Fin n} (hx : ∀ A ∈ F, x ∈ A) {A B K : Finset (Fin n)}
    (hA : A ∈ F) (hB : B ∈ F) (a : K ∈ others x k A) (b : K ∈ others x k B) : A = B := by
  by_contra ne
  obtain ⟨⟨KA, xK⟩, c⟩ := mem_others.mp a
  obtain ⟨⟨KB, _⟩, _⟩ := mem_others.mp b
  have := card_le_card (insert_subset (mem_inter.mpr ⟨hx A hA, hx B hB⟩) (subset_inter KA KB))
  rw [card_insert_of_notMem xK, c] at this
  have := (hF.2 A hA B hB ne).2
  omega

lemma card_covered (hF : IsBounded s k F) {x : Fin n} (hx : ∀ A ∈ F, x ∈ A) :
    #(F.biUnion (others x k)) = #F * (s-1).choose k := by
  rw [card_biUnion fun A hA B hB ne => disjoint_left.mpr fun K a b =>
    ne (others_unique hF hx hA hB a b)]
  rw [sum_congr rfl fun A hA => show #(others x k A) = (s-1).choose k by
    rw [others, card_powersetCard, card_erase_of_mem (hx A hA), hF.1 A hA]]
  simp

lemma covered_subset (x : Fin n) : F.biUnion (others x k) ⊆ others x k univ := by
  intro K hK
  obtain ⟨A, _, h⟩ := mem_biUnion.mp hK
  obtain ⟨⟨_, xK⟩, c⟩ := mem_others.mp h
  exact mem_others.mpr ⟨⟨subset_univ K, xK⟩, c⟩

lemma card_others_univ (x : Fin n) : #(others x k univ) = (n-1).choose k := by
  rw [others, card_powersetCard, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]

/-- If a family that reaches the packing bound must have a common point, then the bound holds, and
it is attained exactly by the pointed Steiner systems. -/
lemma of_common_point (h : k ≤ s-1) (hF : IsBounded s k F)
    (common : (n-1).choose k ≤ #F * (s-1).choose k → ∃ x, ∀ A ∈ F, x ∈ A) :
    (#F : ℚ) ≤ packingBound n s k ∧
      ((#F : ℚ) = packingBound n s k ↔ ∃ x, IsPointedSteiner k F x) := by
  rw [le_packingBound h, eq_packingBound h]
  constructor
  · by_contra! lt
    obtain ⟨x, hx⟩ := common lt.le
    have := card_le_card (covered_subset (F := F) (k := k) x)
    rw [card_covered hF hx, card_others_univ] at this
    omega
  constructor
  · intro eq
    obtain ⟨x, hx⟩ := common eq.ge
    have all : F.biUnion (others x k) = others x k univ :=
      eq_of_subset_of_card_le (covered_subset x) (by rw [card_covered hF hx, card_others_univ, eq])
    refine ⟨x, hx, fun K c xK => ?_⟩
    have mem : K ∈ F.biUnion (others x k) := all ▸ mem_others.mpr ⟨⟨subset_univ K, xK⟩, c⟩
    obtain ⟨A, hA, a⟩ := mem_biUnion.mp mem
    refine ⟨A, ⟨hA, (mem_others.mp a).1.1⟩, fun B ⟨hB, KB⟩ => ?_⟩
    exact others_unique hF hx hB hA (mem_others.mpr ⟨⟨KB, xK⟩, c⟩) a
  · rintro ⟨x, hx, cover⟩
    have all : F.biUnion (others x k) = others x k univ := by
      refine (covered_subset x).antisymm fun K hK => ?_
      obtain ⟨⟨_, xK⟩, c⟩ := mem_others.mp hK
      obtain ⟨A, ⟨hA, KA⟩, _⟩ := cover K c xK
      exact mem_biUnion.mpr ⟨A, hA, mem_others.mpr ⟨⟨KA, xK⟩, c⟩⟩
    rw [← card_covered hF hx, all, card_others_univ]

/-- **Proposition 1.** Let `2 ≤ k ≤ s - 2`, `n ≥ 2 * s ^ 2` and `n ≥ s ^ (2 + 1 / k)`, that is
`s ^ (2 * k + 1) ≤ n ^ k`. Then `|F| ≤ C(n-1,k) / C(s-1,k)`, with equality exactly for the pointed
Steiner systems. -/
theorem branching_threshold (hk : 2 ≤ k) (hs : k + 2 ≤ s) (hn : 2 * s^2 ≤ n)
    (hp : s^(2 * k + 1) ≤ n^k) (hF : IsBounded s k F) :
    (#F : ℚ) ≤ packingBound n s k ∧
      ((#F : ℚ) = packingBound n s k ↔ ∃ x, IsPointedSteiner k F x) :=
  of_common_point (by omega) hF (commonPointBranching (by omega) hs hn hp F hF.1 hF.2)

/-- **Theorem 2.** Let `2 ≤ k ≤ s - 2` and `n ≥ 4 * s ^ 2`. Then `|F| ≤ C(n-1,k) / C(s-1,k)`, with
equality exactly for the pointed Steiner systems. -/
theorem quadratic_threshold (hk : 2 ≤ k) (hs : k + 2 ≤ s) (hn : 4 * s^2 ≤ n) (hF : IsBounded s k F) :
    (#F : ℚ) ≤ packingBound n s k ∧
      ((#F : ℚ) = packingBound n s k ↔ ∃ x, IsPointedSteiner k F x) :=
  of_common_point (by omega) hF (commonPointQuadratic hk hs hn F hF.1 hF.2)

/-- **Theorem 3.** Let `s ≥ 41` and `n ≥ (s-1)^2 + 2`. If any two members of `F` have one or two
common points, then `|F| ≤ C(n-1,2) / C(s-1,2)`, with equality exactly for the pointed Steiner systems. -/
theorem one_or_two_threshold (hs : 41 ≤ s) (hn : (s-1)^2 + 2 ≤ n) (hF : IsBounded s 2 F) :
    (#F : ℚ) ≤ packingBound n s 2 ∧
      ((#F : ℚ) = packingBound n s 2 ↔ ∃ x, IsPointedSteiner 2 F x) :=
  of_common_point (by omega) hF
    (commonPointTwo F (p := s-1) (by omega) hn (fun A hA => by rw [hF.1 A hA]; omega) hF.2)

end

/-- **Theorem 4.** For every prime power `q ≥ 3` there is a family of `(q+2)`-subsets of a set of
`n = q^2 + q + 2` points, any two of which have one or two common points, with one member more than the
packing bound. For `s = q + 2` we have `n = s^2 - 3 * s + 4`. -/
theorem construction (q : ℕ) (hq : IsPrimePow q) (h3 : 3 ≤ q) :
    ∃ F : Finset (Finset (Fin (q^2 + q + 2))), IsBounded (q + 2) 2 F ∧
      (#F : ℚ) = packingBound (q^2 + q + 2) (q + 2) 2 + 1 := by
  obtain ⟨p, d, hp, hd, rfl⟩ := hq
  obtain ⟨F, card, size, inter, _⟩ := Construction.primePower p d hp.nat_prime hd h3
  refine ⟨F, ⟨size, inter⟩, ?_⟩
  have key : ((p^d)^2 + p^d + 1) * (p^d + 2 - 1).choose 2 = ((p^d)^2 + p^d + 2 - 1).choose 2 := by
    generalize p^d = q
    have a := twice (q + 1)
    have b := twice (q^2 + q + 1)
    simp only [Nat.add_sub_cancel] at a b
    rw [show q + 2 - 1 = q + 1 by omega, show q^2 + q + 2 - 1 = q^2 + q + 1 by omega]
    nlinarith
  rw [card, ← (eq_packingBound (by omega) _).mpr key]
  push_cast
  ring

/-- `N` is sufficient for `s` and `k` if the packing bound holds on all sets of at least `N` points. -/
def Sufficient (s k N : ℕ) : Prop :=
  ∀ n, N ≤ n → ∀ F : Finset (Finset (Fin n)), IsBounded s k F → (#F : ℚ) ≤ packingBound n s k

/-- **Corollary 5.** If `s ≥ 41` and `s - 2` is a prime power, then the least number that is sufficient
for `s` and `k = 2` is between `s^2 - 3 * s + 5` and `s^2 - 2 * s + 3`. -/
theorem sufficient_bounds (s : ℕ) (hs : 41 ≤ s) :
    Sufficient s 2 (s^2 - 2 * s + 3) ∧
      (IsPrimePow (s - 2) → ∀ N, Sufficient s 2 N → s^2 - 3 * s + 5 ≤ N) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ s by omega)
  have e1 : (q + 2)^2 - 2 * (q + 2) + 3 = (q + 2 - 1)^2 + 2 := by
    rw [show q + 2 - 1 = q + 1 by omega]
    have : 2 * (q + 2) ≤ (q + 2)^2 := by nlinarith
    zify [this]
    ring
  have e2 : (q + 2)^2 - 3 * (q + 2) + 5 = q^2 + q + 2 + 1 := by
    have : 3 * (q + 2) ≤ (q + 2)^2 := by nlinarith
    zify [this]
    ring
  refine ⟨fun n hn F hF => (one_or_two_threshold hs (e1 ▸ hn) hF).1, fun hq N hN => ?_⟩
  rw [e2]
  by_contra! lt
  obtain ⟨F, hF, big⟩ := construction q (by simpa using hq) (by omega)
  have := hN _ (Nat.lt_succ_iff.mp lt) F hF
  linarith

end BoundedIntersections

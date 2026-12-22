module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Counting blocks through a set, and covers

If distinct blocks have at most `k` common points, then a set of `k + 1` points lies in at most one
block. Counting such sets bounds the number of blocks through a given set (`pack`).
-/

@[expose] public section
open Finset
open scoped Classical
namespace BoundedIntersections

lemma ratio {u v r m k a : ℕ}
    (hs : k ≤ u) (hn : u ≤ v) (hr : ∀ i ≤ u, r * (u-i) ≤ v-i)
    (ha : a ≤ k)
    (h : m * (u-a).choose (k-a) ≤ (v-a).choose (k-a)) :
    r^a * m * u.choose k ≤ v.choose k := by
  induction a generalizing m with
  | zero => simpa using h
  | succ a ih =>
    have step (w : ℕ) (e : k ≤ w) :
        (w-a) * (w-(a+1)).choose (k-(a+1)) = (w-a).choose (k-a) * (k-a) := by
      have p := Nat.add_one_mul_choose_eq (w-(a+1)) (k-(a+1))
      rwa [show w-(a+1)+1=w-a by omega,show k-(a+1)+1=k-a by omega] at p
    have l : r*m * (u-a).choose (k-a) ≤ (v-a).choose (k-a) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < k-a by omega)
      calc
        _ = (r*(u-a)) * (m*(u-(a+1)).choose (k-(a+1))) := by
          rw [mul_assoc (r*m),← step u hs]; ring
        _ ≤ (v-a) * (v-(a+1)).choose (k-(a+1)) := Nat.mul_le_mul (hr _ (by omega)) h
        _ = _ := step v (by omega)
    rw [pow_succ, mul_assoc (r^a) r m]
    exact ih (by omega) l

variable {I : Type} [DecidableEq I]
/-- The members of `F` that contain `A`. -/
def through (F : Finset (Finset I)) (A : Finset I) := F.filter fun B => A ⊆ B
/-- `A` meets every member of `F`. -/
def hits (F : Finset (Finset I)) (A : Finset I) := ∀ B ∈ F, (A ∩ B).Nonempty

lemma branches (F : Finset (Finset I)) {A B : Finset I}
    (meet : ∀ U ∈ F, ∀ V ∈ F, 1 ≤ #(U ∩ V)) (hB : B ∈ F)
    (m : ℕ) (h : ∀ x ∈ B, #(through F (insert x A)) ≤ m) :
    #(through F A) ≤ #B * m := by
  have sub : through F A ⊆ B.biUnion (fun x => through F (insert x A)) := by
    intro U hu
    obtain ⟨p,q⟩ := mem_filter.mp hu
    obtain ⟨x,hx⟩ := card_pos.mp (meet B hB U p)
    obtain ⟨u,v⟩ := mem_inter.mp hx
    exact mem_biUnion.mpr ⟨x,u,mem_filter.mpr ⟨p,insert_subset v q⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (by simpa using sum_le_sum h))

lemma cover (F : Finset (Finset I)) {A : Finset I} (h : hits F A)
    (m : ℕ) (bound : ∀ i, #(through F {i}) ≤ m) :
    #F ≤ #A * m := by
  have sub : F ⊆ A.biUnion (fun i => through F {i}) := by
    intro U hu
    obtain ⟨i,hi⟩ := h U hu
    obtain ⟨u,v⟩ := mem_inter.mp hi
    exact mem_biUnion.mpr ⟨i,u,mem_filter.mpr ⟨hu,singleton_subset_iff.mpr v⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (by
    simpa using sum_le_sum (s := A) (fun i _ => bound i)))

variable [Fintype I] (F : Finset (Finset I)) {s k : ℕ}

lemma pack (size : ∀ B ∈ F, #B = s) (upper : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → #(U ∩ V) ≤ k)
    (A : Finset I) {a : ℕ} (ha : #A = a+1) (low : a ≤ k) :
    #(through F A) * (s-(a+1)).choose (k-a) ≤
      (Fintype.card I-(a+1)).choose (k-a) := by
  let ext (B : Finset I) := (B \ A).powersetCard (k-a)
  have uniq : Set.PairwiseDisjoint (↑(through F A)) ext := by
    intro U hU V hV ne
    obtain ⟨u,p⟩ := mem_filter.mp hU
    obtain ⟨v,q⟩ := mem_filter.mp hV
    apply disjoint_left.mpr
    intro W wu wv
    obtain ⟨su,how⟩ := mem_powersetCard.mp wu
    obtain ⟨sv,_⟩ := mem_powersetCard.mp wv
    have sub : W ⊆ (U ∩ V) \ A := by
      intro i hi
      obtain ⟨iu,o⟩ := mem_sdiff.mp (su hi)
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨iu,(mem_sdiff.mp (sv hi)).1⟩,o⟩
    have d := card_le_card sub
    rw [card_sdiff_of_subset (subset_inter p q)] at d
    have e := upper _ u _ v ne
    have l := card_le_card (subset_inter p q)
    omega
  have incl : (through F A).biUnion ext ⊆ ext univ := by
    intro W hw
    obtain ⟨B,_,w⟩ := mem_biUnion.mp hw
    obtain ⟨su,how⟩ := mem_powersetCard.mp w
    exact mem_powersetCard.mpr ⟨fun i hi => mem_sdiff.mpr
      ⟨mem_univ i,(mem_sdiff.mp (su hi)).2⟩,how⟩
  have e := card_le_card incl
  rw [card_biUnion uniq] at e
  have step (B) (hB : B ∈ through F A) : #(ext B) = (s-(a+1)).choose (k-a) := by
    obtain ⟨m,p⟩ := mem_filter.mp hB
    unfold ext
    rw [card_powersetCard,card_sdiff_of_subset p,ha,size B m]
  rw [sum_congr rfl step,sum_const, Nat.nsmul_eq_mul] at e
  unfold ext at e
  rwa [card_powersetCard,card_sdiff_of_subset (subset_univ _),ha,card_univ] at e

lemma shrink {n r : ℕ} (hr : 1 ≤ r) (hn : r*(s-1)+1 ≤ n) (i : ℕ) (hi : i ≤ s-1) :
    r*((s-1)-i) ≤ (n-1)-i := by
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hi
  have e : s-1-i = c := by omega
  have l : i ≤ r*i := Nat.le_mul_of_pos_left i hr
  rw [hc, mul_add] at hn
  rw [e]
  omega

/-- If `n > r * (s - 1)`, then the number of blocks through `a + 1` points is smaller than the packing
bound by a factor of at least `r ^ a`. -/
lemma packScale {r : ℕ} (size : ∀ B ∈ F, #B = s)
    (upper : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → #(U ∩ V) ≤ k)
    (hs : k+2 ≤ s) (hr : 1 ≤ r) (hn : r*(s-1)+1 ≤ Fintype.card I)
    (A : Finset I) {a : ℕ} (ha : #A = a+1) (low : a ≤ k) :
    r^a * #(through F A) * (s-1).choose k ≤ (Fintype.card I-1).choose k := by
  have v := pack F size upper A ha low
  rw [add_comm a 1,← Nat.sub_sub,← Nat.sub_sub] at v
  have big : s-1 ≤ r*(s-1) := Nat.le_mul_of_pos_left _ hr
  exact ratio (by omega) (by omega) (shrink hr hn) low v

lemma packFloor {n r : ℕ} (hs : k+2 ≤ s) (hr : 1 ≤ r) (hn : r*(s-1)+1 ≤ n) :
    r^k * (s-1).choose k ≤ (n-1).choose k := by
  have big : s-1 ≤ r*(s-1) := Nat.le_mul_of_pos_left _ hr
  simpa using ratio (u := s-1) (v := n-1) (k := k) (a := k) (m := 1)
    (by omega) (by omega) (shrink hr hn) le_rfl (by simp)

lemma two (a : ℕ) : a+1 ≤ 2^a := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := a); omega

/-- The branching argument. If no point is common to all blocks and the packing bound is reached, then
every point lies in at most `s ^ k` blocks. -/
theorem maxDegree (size : ∀ B ∈ F, #B = s)
    (upper : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → #(U ∩ V) ≤ k)
    (meet : ∀ U ∈ F, ∀ V ∈ F, 1 ≤ #(U ∩ V))
    (hs : k+2 ≤ s) (hn : 2*s^2 ≤ Fintype.card I)
    (high : (Fintype.card I-1).choose k ≤ #F * (s-1).choose k)
    (none : ∀ i, ¬ hits F {i}) :
    ∀ i, #(through F {i}) ≤ s^k := by
  intro i
  have wide : (2*s+1)*(s-1)+1 ≤ Fintype.card I := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s by omega)
    rw [Nat.add_sub_cancel]
    nlinarith only [hn]
  obtain ⟨x,_,mx⟩ := exists_max_image univ (fun j => #(through F {j})) ⟨i,mem_univ _⟩
  have chain (a : ℕ) (h : a ≤ k) :
      ∃ S : Finset I, #S = a+1 ∧ #(through F {x}) ≤ s^a * #(through F S) := by
    induction a with
    | zero => exact ⟨{x},by simp,by simp⟩
    | succ a ih =>
      obtain ⟨S,c,sub⟩ := ih (by omega)
      have nh : ¬hits F S := by
        intro all
        by_cases z : a = 0
        · obtain ⟨y,rfl⟩ := card_eq_one.mp (show #S = 1 by omega)
          exact none y all
        have le := (cover F all _ (fun j => mx j (mem_univ _))).trans
          (Nat.mul_le_mul_left _ sub)
        rw [c,← mul_assoc] at le
        have packUpper := packScale F size upper hs (by omega) wide S c (by omega : a ≤ k)
        have p : 0 < #(through F S) := by
          have big : s ≤ Fintype.card I := by nlinarith
          have e := Nat.choose_pos (show k ≤ Fintype.card I-1 by omega)
          by_contra! l
          rw [Nat.eq_zero_of_le_zero l,mul_zero] at le
          rw [Nat.eq_zero_of_le_zero le,zero_mul] at high
          omega
        have low : #F * (s-1).choose k <
            (2*s+1)^a * #(through F S) * (s-1).choose k := by
          apply Nat.mul_lt_mul_of_pos_right _ (Nat.choose_pos (by omega))
          apply lt_of_le_of_lt le
          refine Nat.mul_lt_mul_of_pos_right ?_ p
          calc (a+1)*s^a ≤ 2^a*s^a := Nat.mul_le_mul_right _ (two a)
            _ = (2*s)^a := (mul_pow 2 s a).symm
            _ < (2*s+1)^a := Nat.pow_lt_pow_left (Nat.lt_succ_self _) z
        exact (lt_irrefl _) (low.trans_le (packUpper.trans high))
      unfold hits at nh
      push Not at nh
      obtain ⟨B,b,no⟩ := nh
      obtain ⟨y,hy,m⟩ := exists_max_image B (fun j => #(through F (insert j S)))
        (card_pos.mp (by rw [size _ b]; omega))
      have n : y ∉ S := fun u => (show (S ∩ B).Nonempty from ⟨y,mem_inter.mpr ⟨u,hy⟩⟩).ne_empty no
      have br := branches F (A := S) meet b _ m
      rw [size B b] at br
      refine ⟨insert y S,by rw [card_insert_of_notMem n,c],sub.trans ?_⟩
      rw [pow_succ,mul_assoc]
      exact Nat.mul_le_mul_left _ br
  obtain ⟨S,c,sub⟩ := chain k le_rfl
  have p := pack F size upper S c le_rfl
  simp only [Nat.sub_self,Nat.choose_zero_right,mul_one] at p
  exact (mx i (mem_univ _)).trans (sub.trans (by simpa using Nat.mul_le_mul_left (s^k) p))

end BoundedIntersections

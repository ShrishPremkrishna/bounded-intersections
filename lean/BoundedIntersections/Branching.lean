module

public import BoundedIntersections.Packing
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# What the branching argument gives

If `n ≥ 2 * s ^ 2` and `n ^ k ≥ s ^ (2 * k + 1)`, then counting along branches is enough.
-/

@[expose] public section
open Finset
open scoped Classical
namespace BoundedIntersections

lemma fallingBound {s n : ℕ} (h : s ≤ n) (j : ℕ) :
    n^j * (s-1).descFactorial j ≤ s^j * (n-1).descFactorial j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have step : n * (s-1-j) ≤ s * (n-1-j) := by
      rw [Nat.sub_sub, Nat.sub_sub, Nat.mul_sub, Nat.mul_sub, mul_comm n s]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _
    calc _ = (n * (s-1-j)) * (n^j * (s-1).descFactorial j) := by ring
      _ ≤ (s * (n-1-j)) * (s^j * (n-1).descFactorial j) := Nat.mul_le_mul step ih
      _ = _ := by ring

/-- `C(n-1,k) / C(s-1,k)` is greater than `(n/s) ^ k`. -/
lemma chooseBound {s n k : ℕ} (h : s < n) (hk : 1 ≤ k) (hs : k+1 ≤ s) :
    n^k * (s-1).choose k < s^k * (n-1).choose k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
  have pos : 0 < n^j * (s-1).descFactorial j :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.descFactorial_pos.mpr (by omega))
  have step : n * (s-1-j) < s * (n-1-j) := by
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (show 1+j ≤ s by omega)
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 1+j ≤ n by omega)
    rw [show s-1-j = c by omega, show n-1-j = d by omega, hc, hd]
    nlinarith only [show c+1 ≤ d by omega]
  have falling : n^(j+1) * (s-1).descFactorial (j+1) <
      s^(j+1) * (n-1).descFactorial (j+1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc _ = (n * (s-1-j)) * (n^j * (s-1).descFactorial j) := by ring
      _ < (s * (n-1-j)) * (n^j * (s-1).descFactorial j) := Nat.mul_lt_mul_of_pos_right step pos
      _ ≤ (s * (n-1-j)) * (s^j * (n-1).descFactorial j) :=
          Nat.mul_le_mul_left _ (fallingBound h.le j)
      _ = _ := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm, mul_left_comm (s^(j+1))] at falling
  exact Nat.lt_of_mul_lt_mul_left falling

/-- If `n ≥ 2 * s ^ 2` and `n ^ k ≥ s ^ (2 * k + 1)`, then a family that reaches the packing bound has a
common point. -/
theorem commonPointBranching {n s k : ℕ} (hk : 1 ≤ k) (hs : k+2 ≤ s) (hn : 2*s^2 ≤ n)
    (hp : s^(2*k+1) ≤ n^k)
    (F : Finset (Finset (Fin n))) (size : ∀ U ∈ F, #U = s)
    (inter : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → 1 ≤ #(U ∩ V) ∧ #(U ∩ V) ≤ k)
    (large : (n-1).choose k ≤ #F * (s-1).choose k) :
    ∃ i : Fin n, ∀ U ∈ F, i ∈ U := by
  have sn : s < n := by nlinarith only [hn, hs]
  by_contra miss
  have meet (U) (u : U ∈ F) (V) (v : V ∈ F) : 1 ≤ #(U ∩ V) := by
    by_cases e : U = V
    · subst V
      rw [inter_self,size _ u]
      omega
    exact (inter U u V v e).1
  have none : ∀ i, ¬ hits F {i} := by
    intro i p
    refine miss ⟨i,fun U u => ?_⟩
    obtain ⟨y,hy⟩ := p U u
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
    exact (mem_singleton.mp h₁) ▸ h₂
  have degree := maxDegree F size (fun U u V v e => (inter U u V v e).2) meet hs
    (by simpa using hn) (by simpa using large) none
  -- every member meets a fixed member
  obtain ⟨B,hB⟩ : F.Nonempty := by
    rw [← card_pos]
    refine Nat.pos_of_ne_zero fun z => ?_
    rw [z, zero_mul] at large
    exact absurd (Nat.choose_pos (show k ≤ n-1 by omega)) (by omega)
  have few : #F ≤ s^(k+1) := by
    have c := cover F (A := B) (fun U u => card_pos.mp (meet B hB U u)) (s^k) degree
    rwa [size B hB, ← pow_succ'] at c
  have small := chooseBound sn hk (show k+1 ≤ s by omega)
  have : s^k * (n-1).choose k ≤ n^k * (s-1).choose k := by
    calc _ ≤ s^k * (s^(k+1) * (s-1).choose k) :=
          Nat.mul_le_mul_left _ (large.trans (Nat.mul_le_mul_right _ few))
      _ = s^(2*k+1) * (s-1).choose k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hp
  omega

end BoundedIntersections

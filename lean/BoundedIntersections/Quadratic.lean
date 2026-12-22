module

public import BoundedIntersections.Packing
public import BoundedIntersections.Sampling
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# The quadratic threshold for every `k`
-/

@[expose] public section
open Finset
open scoped Classical
namespace BoundedIntersections

lemma expBound (j : ℕ) (h : 1 ≤ j) : 16 * (j:ℝ)^2 ≤ 4^(j+1) := by
  induction j,h using Nat.le_induction with
  | base => norm_num
  | succ j l ih =>
    rw [pow_succ _ (j+1), Nat.cast_add, Nat.cast_one]
    have e : (1:ℝ) ≤ j := by exact_mod_cast l
    nlinarith only [e, ih, mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ j by positivity)]

lemma contradictionBound (j : ℕ) (step : 1 ≤ j) (s M b : ℝ)
    (hs : 1+j ≤ s) (high : (4*s)^(j+1) ≤ M)
    (bp : 0 ≤ b) (small : b * 4^(j+1) ≤ 1)
    (test : M * ((1-b)^2*1-2*(j:ℝ)^2*b) ≤
       (s-(1+j)) * ((j:ℝ)*(s/(1-j*b))^j+(s-1))) : False := by
  have l : (1:ℝ) ≤ j := by exact_mod_cast step
  have js : (j:ℝ) ≤ (j:ℝ)^2 := by nlinarith
  have e := expBound j step
  have x : 16*(j:ℝ)^2*b ≤ 1 := by
    linarith only [small,mul_le_mul_of_nonneg_right e bp]
  have y : 16*(j:ℝ)*b ≤ 1 := by
    linarith only [x,mul_le_mul_of_nonneg_right js bp]
  have z : b ≤ 1/16 := by nlinarith only [y,mul_le_mul_of_nonneg_right l bp]
  have ok : 0 < 1-j*b := by linarith
  have coeff : 3/4 < (1-b)^2*1 - 2*(j:ℝ)^2*b := by
    nlinarith only [x,z,sq_nonneg b]
  have pow : 1/2 ≤ (1-j*b)^j := by
    have h := one_add_mul_le_pow (show -2 ≤ -(j:ℝ)*b by linarith) j
    rw [neg_mul,← sub_eq_add_neg] at h
    linarith only [x,h]
  have sp : 1 ≤ s := by linarith
  have pos : 0 < s := by linarith
  have pp : (s/(1-j*b))^j ≤ 2*s^j := by
    rw [div_pow,div_le_iff₀ (pow_pos ok j)]
    linarith only [mul_le_mul_of_nonneg_left pow (pow_pos pos j).le]
  have ss : s ≤ s^j := by simpa only [pow_one] using pow_le_pow_right₀ sp step
  have rr : (s-(1+j)) * ((j:ℝ)*(s/(1-j*b))^j+(s-1)) ≤
      (2*j+1)*s^(j+1) := by
    rw [pow_succ,mul_comm (s-(1+j)),← mul_assoc]
    apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
    linarith only [ss, mul_le_mul_of_nonneg_left pp (by positivity : (0:ℝ) ≤ j)]
  have big : 2*(j:ℝ)+1 ≤ 3/4 * 4^(j+1) := by linarith only [l,e,js]
  have mp : 0 < M := (pow_pos (by positivity : 0 < 4*s) _).trans_le high
  rw [mul_pow] at high
  linarith only [test.trans rr, mul_lt_mul_of_pos_left coeff mp, high,
    mul_le_mul_of_nonneg_right big (pow_pos pos (j+1)).le]

/-- If `n ≥ 4 * s ^ 2`, then a family that reaches the packing bound has a common point. -/
theorem commonPointQuadratic {n s k : ℕ} (hk : 2 ≤ k) (hs : k+2 ≤ s) (hn : 4*s^2 ≤ n)
    (F : Finset (Finset (Fin n))) (size : ∀ U ∈ F, #U = s)
    (inter : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → 1 ≤ #(U ∩ V) ∧ #(U ∩ V) ≤ k)
    (large : (n-1).choose k ≤ #F * (s-1).choose k) :
    ∃ i : Fin n, ∀ U ∈ F, i ∈ U := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have step : 1 ≤ j := by omega
  have wide : 4*s*(s-1)+1 ≤ n := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s by omega)
    rw [Nat.add_sub_cancel]
    nlinarith only [hn]
  have fs : (4*s)^(j+1) ≤ #F := by
    apply Nat.le_of_mul_le_mul_right ((packFloor hs (by omega) wide).trans large)
    exact Nat.choose_pos (by omega)
  have fn : 0 < #F := lt_of_lt_of_le (Nat.pow_pos (by omega)) fs
  let _ : Nonempty ↥F := card_pos.mp fn |>.to_subtype
  by_contra miss
  have meet (U) (u : U ∈ F) (V) (v : V ∈ F) : 1 ≤ #(U ∩ V) := by
    by_cases e : U = V
    · subst V
      rw [inter_self,size _ u]
      omega
    exact (inter U u V v e).1
  have none : ∀ i, ¬ hits F {i} := by
    intro i p
    apply miss
    refine ⟨i,fun U u => ?_⟩
    obtain ⟨y,hy⟩ := p U u
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
    exact (mem_singleton.mp h₁) ▸ h₂
  have degree := maxDegree F size (k := j+1) (fun U u V v e => (inter U u V v e).2)
    meet hs (by rw [Fintype.card_fin]; omega) (by simpa using large) none
  let W : ↥F → Finset (Fin n) := fun x => x.val
  let b : ℝ := 1/4^(j+1)
  have bp : 0 ≤ b := by unfold b; positivity
  have small : b * 4^(j+1) ≤ 1 := by unfold b; field_simp; exact le_rfl
  have cap (i : Fin n) : marginals W i ≤ b := by
    have eq : marginals W i = (1/(#F:ℝ)) * (#(through F {i}) : ℝ) := by
      unfold marginals mean uniformWeight vec W
      rw [← mul_sum,Fintype.card_coe]
      unfold through
      simp only [singleton_subset_iff,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
      congr 1
      exact (Finset.sum_subtype F (fun _ => Iff.rfl) (fun x => if i ∈ x then (1:ℝ) else 0)).symm
    have r : 4^(j+1) * #(through F {i}) ≤ #F := by
      rw [mul_pow] at fs
      exact (Nat.mul_le_mul_left _ (degree i)).trans fs
    have pos : 0 < (#F:ℝ) := by exact_mod_cast fn
    have v : (4:ℝ)^(j+1) * (#(through F {i}) : ℝ) ≤ #F := by exact_mod_cast r
    rw [eq]
    unfold b
    field_simp
    linarith only [v]
  have room : 1+(j:ℝ) ≤ s := by exact_mod_cast (show 1+j ≤ s by omega)
  have l : (1:ℝ) ≤ j := by exact_mod_cast step
  have e := expBound j step
  have jb : (j:ℝ)*b < 1 := by
    nlinarith only [small,mul_le_mul_of_nonneg_right e bp,
      mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ j^2 by nlinarith) bp]
  have m := sparseBound W 1 s b j (fun x => by exact_mod_cast size _ x.property)
    (fun x y ne => by
      have h := inter _ x.property _ y.property (fun e => ne (Subtype.ext e))
      rw [Nat.add_comm j] at h
      exact_mod_cast h) cap bp (by nlinarith only [jb,mul_le_mul_of_nonneg_right l bp])
      (by linarith) room
  exact contradictionBound j step s (Fintype.card ↥F) b room
    (by rw [Fintype.card_coe]; exact_mod_cast fs) bp small m

end BoundedIntersections

module

public import BoundedIntersections.Sampling
public import Mathlib.Tactic.LinearCombination

/-!
# Projecting the pair probabilities

`C i j` stands for the probability that a random block contains `i` and `j`. We compare it with the
matrix `fit` that has the same diagonal and row sums and is otherwise of the form `x i + x j`.
The sums run over ordered pairs including the diagonal.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace BoundedIntersections
variable {I X : Type} [DecidableEq I] [Fintype I] [Fintype X]

/-- The comparison matrix. -/
def fit (u x : I → ℝ) (i j : I) := x i + x j + if i = j then u i - 2*x i else 0

lemma projected (u x : I → ℝ) (C : I → I → ℝ) (p : ℝ)
    (sym : ∀ i j, C i j = C j i) (diag : ∀ i, C i i = u i)
    (row : ∀ i, ∑ j, C i j = (p+1)*u i) :
    (∑ i, ∑ j, fit u x i j * C i j) = dot u u + 2*p*dot x u := by
  have eq (i j : I) : fit u x i j * C i j =
      x i * C i j + x j * C j i + if i = j then (u i - 2*x i)*u i else 0 := by
    unfold fit
    by_cases h : i = j
    · subst j
      rw [diag]
      simp
      ring
    · rw [ite_eq_right h,ite_eq_right h,sym i j]
      ring
  simp only [eq,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  rw [sum_comm (f := fun i j => x j * C j i)]
  simp only [← mul_sum,row,dot]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma projection (u : I → ℝ) (C : I → I → ℝ) (p v : ℝ)
    (hv : 1 < v) (card : (Fintype.card I : ℝ) = v+1)
    (sym : ∀ i j, C i j = C j i) (diag : ∀ i, C i i = u i)
    (row : ∀ i, ∑ j, C i j = (p+1)*u i) (mass : ∑ i, u i = p+1) :
    dot u u + 2*p*((p*dot u u - (p*(p+1)/(2*v))*(p+1))/(v-1))
      ≤ ∑ i, ∑ j, C i j ^ 2 := by
  let x := fun i => (p*u i - p*(p+1)/(2*v))/(v-1)
  have nz : 0 < v := by linarith
  have z : 0 < v-1 := by linarith
  have sx : ∑ i, x i = p*(p+1)/(2*v) := by
    simp only [x,div_eq_mul_inv,← sum_mul,sum_sub_distrib,← mul_sum,mass,sum_const,card_univ,
      nsmul_eq_mul,card]
    field_simp
    ring
  have dx : dot x u = (p*dot u u - (p*(p+1)/(2*v))*(p+1))/(v-1) := by
    unfold dot
    rw [← mass, mul_sum, mul_sum, ← sum_sub_distrib,div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun i _ => by unfold x; rw [mass]; ring
  have fsym (i j : I) : fit u x i j = fit u x j i := by
    unfold fit
    by_cases h : i = j
    · subst j; rfl
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),add_comm (x i)]
  have fdiag (i : I) : fit u x i i = u i := by simp [fit]; ring
  have frow (i : I) : ∑ j, fit u x i j = (p+1)*u i := by
    simp only [fit,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sx,sum_const,card_univ,
      nsmul_eq_mul,card]
    unfold x
    field_simp
    ring
  have diff : 2 * (∑ i, ∑ j, fit u x i j * C i j) -
      (∑ i, ∑ j, fit u x i j * fit u x i j) ≤ ∑ i, ∑ j, C i j ^ 2 := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
      nlinarith only [sq_nonneg (C i j - fit u x i j)]
  rw [projected u x C p sym diag row,projected u x _ p fsym fdiag frow,dx] at diff
  linarith only [diff]

/-- The probability that a random block contains both `i` and `j`. -/
def joint (w : X → ℝ) (f : X → I → ℝ) (i j : I) :=
  mean w (squareIncidence f) (i,j)

omit [DecidableEq I] [Fintype I] in
lemma jsym (w : X → ℝ) (f : X → I → ℝ) (i j : I) :
    joint w f i j = joint w f j i := by simp [joint,mean,squareIncidence,mul_comm (f _ i)]

omit [DecidableEq I] [Fintype I] in
lemma jdiag (w : X → ℝ) (f : X → I → ℝ) (bits : ∀ x i, f x i = 0 ∨ f x i = 1) (i : I) :
    joint w f i i = mean w f i := by
  unfold joint mean
  apply sum_congr rfl
  intro x _
  rcases bits x i with h|h <;> simp [squareIncidence,h]

omit [DecidableEq I] in
lemma jrow (w : X → ℝ) (f : X → I → ℝ) (s : ℝ) (size : ∀ x, ∑ i, f x i = s) (i : I) :
    ∑ j, joint w f i j = s*mean w f i := by
  unfold joint mean squareIncidence
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [← mul_sum,size]
  ring

omit [DecidableEq I] in
lemma jsq (w : X → ℝ) (f : X → I → ℝ) :
    ∑ i, ∑ j, joint w f i j ^ 2 = second w f := by
  have h := collision w (squareIncidence f)
  simp only [squareDot] at h
  simp only [dot,Fintype.sum_prod_type] at h
  simpa only [joint,sq,second,dot] using h

end BoundedIntersections

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Random blocks and their incidence vectors

A random block `x : X` has weight `w x` and incidence vector `f x`. `mean w f i` is the probability
that the block contains the point `i`, and `second w f` is the second moment of the size of the
intersection of two independent random blocks.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace BoundedIntersections
variable {I X T : Type*} [Fintype I] [Fintype X] [Fintype T]

/-- The scalar product. -/
def dot (x y : I → ℝ) := ∑ i, x i * y i

/-- The mean of `f` under the weights `w`. -/
def mean (w : X → ℝ) (f : X → I → ℝ) (i : I) := ∑ x, w x * f x i

lemma dotMean (p : I → ℝ) (w : X → ℝ) (f : X → I → ℝ) :
    dot p (mean w f) = ∑ x, w x * dot p (f x) := by
  unfold dot mean
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma meanDot (w : X → ℝ) (f : X → I → ℝ) (p : I → ℝ) :
    dot (mean w f) p = ∑ x, w x * dot (f x) p := by
  unfold dot mean
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma collision (w : X → ℝ) (f : X → I → ℝ) :
    dot (mean w f) (mean w f) = ∑ x, w x * ∑ y, w y * dot (f x) (f y) := by
  rw [meanDot]
  simp_rw [dotMean]

lemma tangent (p a : I → ℝ) (c : ℝ) :
    c * (2 * dot p a - c * dot p p) ≤ dot a a := by
  unfold dot
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (a i - c * p i)]

lemma conditional (p : I → ℝ) (w : X → ℝ) (f : X → I → ℝ)
    (t d B : ℝ) (h : ∀ x, 0 ≤ w x) (hd : 0 ≤ d) (hb : 0 ≤ B)
    (cap : ∀ x, w x ≤ B)
    (pairs : ∀ x y, w x ≠ 0 → w y ≠ 0 → x ≠ y → dot (f x) (f y) ≤ t)
    (diag : ∀ x, w x ≠ 0 → dot (f x) (f x) ≤ t + d) :
    2 * dot p (mean w f) - (∑ x, w x) * dot p p ≤ (∑ x, w x) * t + d * B := by
  have pos := sum_nonneg (s := univ) fun x _ => h x
  rcases pos.eq_or_lt with z|z
  · have zw (x : X) : w x = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun y _ => h y)).mp z.symm x (mem_univ _)
    simpa [dot, mean, zw] using mul_nonneg hd hb
  apply le_of_mul_le_mul_left _ z
  apply (tangent _ _ _).trans
  rw [collision,sum_mul]
  refine sum_le_sum ?_
  intro x _
  by_cases hx : w x = 0
  · simp [hx]
  apply mul_le_mul_of_nonneg_left _ (h x)
  have step (y : X) (_ : y ∈ univ) :
      w y * dot (f x) (f y) ≤ w y * t + if y = x then d * B else 0 := by
    by_cases eq : y = x
    · subst y
      rw [ite_eq_left rfl]
      nlinarith only [mul_le_mul_of_nonneg_left (diag x hx) (h x),
        mul_le_mul_of_nonneg_left (cap x) hd]
    rw [ite_eq_right eq,add_zero]
    by_cases hy : w y = 0
    · simp [hy]
    exact mul_le_mul_of_nonneg_left (pairs x y hx hy (Ne.symm eq)) (h y)
  simpa only [sum_add_distrib,← sum_mul, sum_ite_eq',mem_univ,ite_true] using sum_le_sum step

/-- `w r x` is the joint probability of a list `r` and a block `x`, and `f r x` is the incidence vector
of `x` after removing the points of `r`. The vector `b` restores them: it has total mass `j`, on points of
frequency at most `ε`. -/
theorem restore (p b : I → ℝ) (w : T → X → ℝ) (f : T → X → I → ℝ)
    (t d j ε : ℝ) (B : T → ℝ)
    (positive : ∀ r x, 0 ≤ w r x) (total : ∑ r, ∑ x, w r x = 1)
    (hd : 0 ≤ d) (hb : ∀ r, 0 ≤ B r) (cap : ∀ r x, w r x ≤ B r)
    (pairs : ∀ r x y, w r x ≠ 0 → w r y ≠ 0 → x ≠ y → dot (f r x) (f r y) ≤ t)
    (diag : ∀ r x, w r x ≠ 0 → dot (f r x) (f r x) ≤ t + d)
    (marginal : ∀ i, p i = ∑ r, mean (w r) (f r) i + b i)
    (erased : ∑ i, b i = j) (bp : ∀ i, 0 ≤ b i)
    (light : ∀ i, b i ≠ 0 → p i ≤ ε) :
    dot p p ≤ t + d * ∑ r, B r + 2*j*ε := by
  have a := sum_le_sum (s := univ) fun r _ =>
    conditional p (w r) (f r) t d (B r) (positive r) hd (hb r) (cap r) (pairs r) (diag r)
  rw [sum_sub_distrib,← mul_sum,← sum_mul,total,one_mul,sum_add_distrib,← sum_mul,total,
      one_mul,← mul_sum] at a
  have agg : ∑ r, dot p (mean (w r) (f r)) = dot p p - dot p b := by
    unfold dot
    rw [sum_comm,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum]
    linarith only [congrArg (fun z => p i * z) (marginal i)]
  have less : dot p b ≤ j * ε := by
    rw [← erased,sum_mul]
    apply sum_le_sum
    intro i _
    by_cases e : b i = 0
    · simp [e]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (light i e) (bp i)
  linarith only [a,agg,less]

/-- The incidence vector of the pairs of points of a block. -/
def squareIncidence (f : X → I → ℝ) (x : X) (ij : I × I) := f x ij.1 * f x ij.2

omit [Fintype X] in
lemma squareDot (f : X → I → ℝ) (x y : X) :
    dot (squareIncidence f x) (squareIncidence f y) = dot (f x) (f y) ^ 2 := by
  unfold dot squareIncidence
  rw [Fintype.sum_prod_type,sq,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma squareMean (w : X → ℝ) (f : X → I → ℝ) (p : I → ℝ) :
    dot (fun ij : I × I => p ij.1 * p ij.2) (mean w (squareIncidence f)) =
      ∑ x, w x * dot p (f x) ^ 2 := by
  rw [dotMean]
  apply sum_congr rfl
  intro x _
  congr 1
  unfold dot squareIncidence
  rw [Fintype.sum_prod_type,sq,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma weightedSquare (w g : X → ℝ) (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1) :
    (∑ x, w x * g x)^2 ≤ ∑ x, w x * g x ^ 2 := by
  let a := ∑ x, w x * g x
  have b := sum_nonneg (s := univ) (fun x _ =>
    mul_nonneg (hw x) (sq_nonneg (g x - a)))
  have alg (x : X) : w x * (g x - a)^2 = w x * g x^2 - (w x * g x) * (2*a) + w x * a^2 := by ring
  simp only [alg,sum_add_distrib,sum_sub_distrib,← sum_mul,mass] at b
  unfold a at b
  nlinarith only [b]

/-- The second moment of the intersection size of two independent random blocks. -/
def second (w : X → ℝ) (f : X → I → ℝ) :=
  ∑ x, w x * ∑ y, w y * dot (f x) (f y) ^ 2

/-- The variance of the intersection size of two independent random blocks is at least the sum of the
squared diagonal entries of the covariance matrix. -/
theorem varianceLower (w : X → ℝ) (f : X → I → ℝ)
    (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (bits : ∀ x i, f x i = 0 ∨ f x i = 1) :
    let p := mean w f
    ∑ i, (p i)^2 * (1-p i)^2 ≤ second w f - dot p p ^ 2 := by
  intro p
  let m := mean w (squareIncidence f)
  let g (ij : I × I) := p ij.1 * p ij.2
  have l : dot g g = dot p p ^ 2 := by
    unfold dot g
    rw [Fintype.sum_prod_type,sq,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have h : dot p p ^ 2 ≤ dot g m := by
    have e : dot p p = ∑ x, w x * dot p (f x) := dotMean _ _ _
    rw [e]
    unfold g m
    rw [squareMean]
    exact weightedSquare _ _ hw mass
  have a : dot m m = second w f := by
    unfold m second
    rw [collision]
    simp only [squareDot]
  have diag (i : I) : m (i,i) = p i := by
    unfold m p mean squareIncidence
    apply sum_congr rfl
    intro x _
    rcases bits x i with e|e <;> simp [e]
  have sub : ∑ i, (p i)^2 * (1-p i)^2 ≤ ∑ ij, (m ij - g ij)^2 := by
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro i _
    refine le_trans ?_ (single_le_sum (f := fun j => (m (i,j) - g (i,j))^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
    rw [diag]
    unfold g
    exact le_of_eq (by ring)
  have iden : ∑ ij, (m ij - g ij)^2 = dot m m - 2 * dot g m + dot g g := by
    unfold dot
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith only [iden,sub,a,h,l]

/-- An upper bound for the same variance if distinct blocks have intersections between `t` and `k`. -/
theorem varianceUpper (w : X → ℝ) (f : X → I → ℝ) (t k n : ℝ)
    (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (diag : ∀ x, dot (f x) (f x) = n)
    (pairs : ∀ x y, x ≠ y → t ≤ dot (f x) (f y) ∧ dot (f x) (f y) ≤ k) :
    let μ := dot (mean w f) (mean w f)
    second w f - μ ^ 2 ≤ (μ - t) * (k - μ) + (n-t)*(n-k)*∑ x, w x^2 := by
  intro μ
  have inner (x : X) : (∑ y, w y * dot (f x) (f y) ^ 2) ≤
      (t+k) * (∑ y, w y * dot (f x) (f y)) - t*k + (n-t)*(n-k)*w x := by
    have step (y : X) (_ : y ∈ univ) :
        w y * dot (f x) (f y)^2 ≤
        (t+k)*(w y * dot (f x) (f y)) - t*k*w y +
        if y = x then (n-t)*(n-k)*w y else 0 := by
      by_cases e : y = x
      · subst y
        rw [ite_eq_left rfl, diag]
        exact le_of_eq (by ring)
      rw [ite_eq_right e, add_zero]
      obtain ⟨l,u⟩ := pairs x y (Ne.symm e)
      linarith only [mul_nonneg (hw y) (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u))]
    simpa only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true,
      mass,mul_one] using sum_le_sum step
  have bound : second w f ≤ (t+k)*μ - t*k + (n-t)*(n-k)*∑ x, w x^2 := by
    have step (x : X) (_ : x ∈ univ) :
        w x * (∑ y, w y * dot (f x) (f y)^2) ≤
        (t+k) * (w x * ∑ y, w y * dot (f x) (f y)) - t*k*w x + (n-t)*(n-k)*w x^2 := by
      linarith only [mul_le_mul_of_nonneg_left (inner x) (hw x)]
    unfold second μ
    rw [collision]
    simpa only [sum_add_distrib,sum_sub_distrib,← mul_sum,mass,mul_one] using sum_le_sum step
  linarith only [bound]

end BoundedIntersections

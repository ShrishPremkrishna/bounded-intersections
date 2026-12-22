module

public import BoundedIntersections.Projection

/-!
# The scalar inequalities and the weighted test

The variables are `p = s - 1`, `v = n - 1`, `m = 1 / |F|` and `μ`, the mean intersection size of two
independent uniform blocks.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace BoundedIntersections

lemma projectedMean (μ m p v : ℝ) (hp : 40 ≤ p) (hv : p^2+1 ≤ v)
    (big : v*(v-1)*m ≤ p*(p-1))
    (strict : v = p^2+1 → v*(v-1)*m < p*(p-1))
    (pr : μ + 2*p*((p*μ - (p*(p+1)/(2*v))*(p+1))/(v-1)) ≤
         3*μ-2+p*(p-1)*m) : 1+p^2/v ≤ μ := by
  have vo : 1 < v := by nlinarith
  have vp : 0 < v := by linarith
  have vn : 0 < v-1 := by linarith
  have pp : 0 < p*(p-1) := by nlinarith
  have raw : 2 * (v-1-p^2) * (μ*v-v-p^2) ≥
      p*(p-1)*(p*(p-1) - v*(v-1)*m) := by
    field_simp at pr
    linarith only [pr]
  rcases hv.eq_or_lt with ht|ht
  · have a := mul_pos pp (sub_pos.mpr (strict ht.symm))
    rw [show v-1-p^2=0 by linarith, mul_zero,zero_mul] at raw
    exact (not_lt.mpr raw a).elim
  have nn := nonneg_of_mul_nonneg_right
    ((mul_nonneg pp.le (sub_nonneg.mpr big)).trans raw)
    (by linarith : 0 < 2*(v-1-p^2))
  rw [← le_sub_iff_add_le' ,div_le_iff₀ vp]
  linarith only [nn]

lemma scalars (m p v : ℝ) (hp : 40 ≤ p) (hv : p^2+1 ≤ v)
    (big : v*(v-1)*m ≤ p*(p-1)) :
    p/v ≤ 1/40 ∧ (p-1)*m ≤ 1/40 ∧ p*(p-1)*m ≤ (p^2/v)^2 := by
  have pp : 0 < p := by linarith
  have vp : 0 < v := by nlinarith
  have vn : 0 < v-1 := by nlinarith
  have l : p/v ≤ 1/40 := by rw [div_le_iff₀ vp]; nlinarith
  have e : (p-1)*m ≤ p/v := by
    rw [le_div_iff₀ vp]
    have t := mul_le_mul_of_nonneg_left big (by linarith : 0 ≤ p-1)
    apply le_of_mul_le_mul_left _ vn
    linarith only [t, mul_le_mul_of_nonneg_left
      (show (p-1)^2 ≤ v-1 by nlinarith) pp.le]
  refine ⟨l,e.trans l,?_⟩
  rw [div_pow,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ vn
  have t := mul_le_mul_of_nonneg_left big (show 0 ≤ p*(p-1)*v by
    exact mul_nonneg (by nlinarith) vp.le)
  have y : (p-1)^2 * v ≤ p^2*(v-1) := by nlinarith
  linarith only [t,mul_le_mul_of_nonneg_left y (sq_nonneg p)]

lemma individual (μ m p v b : ℝ) (hv : p^2+1 ≤ v)
    (small : p/v ≤ 1/40) (tiny : (p-1)*m ≤ 1/40)
    (high : 1+p^2/v ≤ μ) (b1 : b < 1)
    (test : μ ≤ b^2 + p/v*((p+1)*(2-b)-b) + 2*(1-b)^2+(p-1)*m*(1-b)) :
    b ≤ 7/10 := by
  have vp : 0 < v := by nlinarith
  have r : p^2/v ≤ 1 := by rw [div_le_iff₀ vp]; linarith
  have f : p/v*p = p^2/v := by ring
  have e : 0 ≤ (1-b)*(1+p^2/v+2*(p/v)+(p-1)*m-3*b) := by
    linarith only [test,high,f,congrArg (fun x : ℝ => b*x) f]
  linarith only [nonneg_of_mul_nonneg_right e (sub_pos.mpr b1),small,tiny,r]

variable {I X : Type} [Fintype I] [Fintype X]

lemma score (f : X → I → ℝ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (bits : ∀ x i, f x i = 0 ∨ f x i = 1)
    (pair : ∀ i j, i ≠ j → joint w f i j ≤ 1/40)
    (low : 1 ≤ dot (mean w f) (mean w f) -
      (second w f - dot (mean w f) (mean w f)^2))
    (upper : dot (mean w f) (mean w f) ≤ 2+1/40)
    (cap : ∀ i, mean w f i ≤ 7/10) : False := by
  let u := mean w f
  let g := fun i => u i ^ 2 * (2-u i)
  have up (i : I) : 0 ≤ u i := sum_nonneg fun x _ =>
    mul_nonneg (hw x) (by rcases bits x i with h|h <;> simp [h])
  have gp (i : I) : 0 ≤ g i := mul_nonneg (sq_nonneg _) (by
    have h : u i ≤ 7/10 := cap i
    linarith)
  have gt (i : I) : g i ≤ 637/1000 := by
    have t : u i ≤ 7/10 := cap i
    have e : 0 ≤ (7/10-u i)*(91/100+u i*(13/10-u i)) :=
      mul_nonneg (by linarith) (add_nonneg (by norm_num) (mul_nonneg (up i) (by linarith)))
    unfold g
    linarith only [e]
  let T := dot g u
  have high : 1 ≤ T := by
    have h := varianceLower w f hw mass bits
    have eq : dot u u - ∑ i, (u i)^2 * (1-u i)^2 = T := by
      unfold T dot g
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    unfold u at eq
    linarith only [h,low,eq]
  have tot : ∑ i, g i ≤ 355/100 := by
    have e : ∑ i, g i ≤ 2*dot u u - T/2 := by
      rw [show T/2 = (1/2)*dot g u by unfold T; ring]
      unfold dot g
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (u i ^ 2)]
    change dot u u ≤ _ at upper
    linarith
  have bound (i j : I) : g i*g j*joint w f i j ≤
      g i*g j*(1/40) + if i = j then (637/1000)*(g i*u i) else 0 := by
    by_cases h : i = j
    · subst j
      rw [jdiag _ _ bits,ite_eq_left rfl]
      change g i*g i*u i ≤ _
      linarith only [mul_le_mul_of_nonneg_right (gt i) (mul_nonneg (gp i) (up i)),sq_nonneg (g i)]
    · rw [ite_eq_right h,add_zero]
      exact mul_le_mul_of_nonneg_left (pair _ _ h) (mul_nonneg (gp i) (gp j))
  have upper2 : T^2 ≤ (∑ i, g i)^2*(1/40) + (637/1000)*T := by
    have j := weightedSquare w (fun x => dot g (f x)) hw mass
    change (∑ x, w x * dot g (f x))^2 ≤ ∑ x, w x * dot g (f x)^2 at j
    rw [← dotMean,← squareMean] at j
    refine j.trans ?_
    unfold dot
    rw [Fintype.sum_prod_type]
    have step := sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun j _ => bound i j
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← sum_mul,← mul_sum] at step
    simpa only [T,dot,u,joint,sq] using step
  have z : 0 ≤ ∑ i, g i := sum_nonneg fun i _ => gp i
  nlinarith only [high,upper2,pow_le_pow_left₀ z tot 2]

end BoundedIntersections

module

public import BoundedIntersections.Test

/-!
# The uniform law on the blocks, and its restriction to the blocks avoiding one point
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace BoundedIntersections
variable {I X : Type} [Fintype I] [Fintype X]

lemma upper (f : X → I → ℝ) (w : X → ℝ) (p m : ℝ)
    (hw : ∀ x, 0 ≤ w x) (cap : ∀ x, w x ≤ m)
    (hp : 1 ≤ p) (diag : ∀ x, dot (f x) (f x) = p+1)
    (inter : ∀ x y, x ≠ y → dot (f x) (f y) ≤ 2) :
    dot (mean w f) (mean w f) ≤ 2*(∑ x, w x)^2+(p-1)*m*(∑ x, w x) := by
  have row (x : X) : ∑ y, w y * dot (f x) (f y) ≤ 2*(∑ y, w y) + (p-1)*m := by
    have h (y : X) (_ : y ∈ univ) :
        w y * dot (f x) (f y) ≤ 2*w y + if x=y then (p-1)*m else 0 := by
      by_cases eq : x = y
      · subst y
        rw [diag,ite_eq_left rfl]
        linarith only [mul_le_mul_of_nonneg_left (cap x) (sub_nonneg.mpr hp)]
      rw [ite_eq_right eq]
      linarith only [mul_le_mul_of_nonneg_left (inter x y eq) (hw y)]
    simpa only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum] using sum_le_sum h
  rw [collision]
  calc
    _ ≤ ∑ x, w x * (2*(∑ y, w y) + (p-1)*m) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (row x) (hw x)
    _ = _ := by rw [← sum_mul]; ring

lemma outsider (f : X → I → ℝ) (w : X → ℝ) (p m D : ℝ)
    (hw : ∀ x, 0 ≤ w x) (cap : ∀ x, w x ≤ m) (mass : ∑ x, w x = 1)
    (hp : 1 ≤ p) (diag : ∀ x, dot (f x) (f x) = p+1)
    (inter : ∀ x y, x ≠ y → dot (f x) (f y) ≤ 2)
    (bits : ∀ x i, f x i = 0 ∨ f x i = 1)
    (size : ∀ x, ∑ j, f x j = p+1) (freq : ∑ j, mean w f j = p+1)
    (pair : ∀ i j, i ≠ j → joint w f i j ≤ D) (i : I) :
    let u := mean w f
    dot u u ≤ (u i)^2 + D*((p+1)*(2-u i)-u i) + 2*(1-u i)^2+(p-1)*m*(1-u i) := by
  intro u
  classical
  let z (x : X) := w x - w x * f x i
  have zn (x : X) : 0 ≤ z x := by
    rcases bits x i with h|h <;> simp [z,h,hw]
  have zm (x : X) : z x ≤ m := by
    rcases bits x i with h|h <;> simp [z,h,cap,(hw x).trans (cap x)]
  have s : ∑ x, z x = 1-u i := by simp only [z,sum_sub_distrib,mass,u,mean]
  have low := upper f z p m zn zm hp diag inter
  rw [s] at low
  have splitAt (j : I) : u j = joint w f i j + mean z f j := by
    unfold u joint mean
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold squareIncidence z; ring
  have un (j : I) : 0 ≤ u j := sum_nonneg fun x _ =>
    mul_nonneg (hw x) (by rcases bits x j with h|h <;> simp [h])
  have cn (j : I) : 0 ≤ mean z f j := sum_nonneg fun x _ =>
    mul_nonneg (zn x) (by rcases bits x j with h|h <;> simp [h])
  have a (j : I) (_ : j ∈ univ) :
      u j * u j ≤ (mean z f j)*(mean z f j) + D*(2*u j-joint w f i j)
        + if i = j then (u i)^2-D*u i else 0 := by
    classical
    by_cases h : i = j
    · subst j
      rw [jdiag _ _ bits,ite_eq_left rfl]
      change u i * u i ≤ (mean z f i)*(mean z f i) + D*(2*u i-u i) + _
      nlinarith only [sq_nonneg (mean z f i)]
    rw [ite_eq_right h,add_zero]
    have l := mul_le_mul_of_nonneg_right (pair i j h) (add_nonneg (un j) (cn j))
    rw [splitAt j] at l ⊢
    linarith only [l]
  have sumBound := sum_le_sum a
  have us : ∑ j, u j = p+1 := freq
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,
    sum_sub_distrib,us,jrow w f _ size] at sumBound
  change dot u u ≤ dot (mean z f) (mean z f) +
    D * (2*(p+1)-(p+1)*u i) + ((u i)^2-D*u i) at sumBound
  linarith only [sumBound,low]

variable [DecidableEq I] [Nonempty X]
lemma test (W : X → Finset I) (p v : ℝ)
    (hp : 40 ≤ p) (hv : p^2+1 ≤ v) (card : (Fintype.card I : ℝ) = v+1)
    (sizes : ∀ x, (#(W x) : ℝ) = p+1)
    (inter : ∀ x y, x ≠ y →
      1 ≤ (#(W x ∩ W y) : ℝ) ∧ (#(W x ∩ W y) : ℝ) ≤ 2)
    (big : v*(v-1)*(1/Fintype.card X) ≤ p*(p-1))
    (strict : v = p^2+1 → v*(v-1)*(1/Fintype.card X) < p*(p-1))
    (pair : ∀ i j, i ≠ j → joint (uniformWeight X) (fun x => vec (W x)) i j ≤ p/v)
    (miss : ∀ i, marginals W i < 1) : False := by
  let w := uniformWeight X
  let f := fun x => vec (W x)
  let m : ℝ := 1/Fintype.card X
  let μ := dot (mean w f) (mean w f)
  have a := scalars m p v hp hv big
  have hw (x : X) : 0 ≤ w x := by unfold w uniformWeight; positivity
  have mass : ∑ x, w x = 1 := priorMass X
  have diag (x : X) : dot (f x) (f x) = p+1 := by simp [f,vecDot,sizes]
  have meets (x y : X) (e : x ≠ y) :
      1 ≤ dot (f x) (f y) ∧ dot (f x) (f y) ≤ 2 := by
    simpa only [f,vecDot] using inter x y e
  have hi := fun x y e => (meets x y e).2
  have bits (x : X) (i : I) : f x i = 0 ∨ f x i = 1 := by
    unfold f vec; split <;> simp
  have size (x : X) : ∑ i, f x i = p+1 := by rw [show f x = vec (W x) from rfl,vecMass,sizes]
  have freq : ∑ i, mean w f i = p+1 := totalFreq W _ sizes
  have cap (x : X) : w x ≤ m := le_rfl
  have tax : ∑ x, w x ^ 2 = m := by
    simp only [w,uniformWeight,sum_const,card_univ,nsmul_eq_mul,m]
    field_simp
  have var := varianceUpper w f 1 2 (p+1) hw mass diag meets
  rw [tax] at var
  change second w f - μ^2 ≤ (μ-1)*(2-μ) + _ at var
  have pr := projection (mean w f) (joint w f) p v
    (by nlinarith) card (jsym w f) (jdiag w f bits) (jrow w f (p+1) size) freq
  rw [jsq] at pr
  have bound : second w f ≤ 3*μ-2+p*(p-1)*m := by linarith only [var]
  have high := projectedMean μ m p v hp hv big strict (pr.trans bound)
  have one : 1 ≤ p := by linarith
  have z := upper f w p m hw cap one diag hi
  rw [mass] at z
  apply score f w hw mass bits (fun i j e => (pair i j e).trans a.1)
  · change 1 ≤ μ - (second w f - μ^2)
    have vp : 0 < v := by nlinarith
    have pos : 0 ≤ p^2/v := by positivity
    nlinarith only [bound,a.2.2,pow_le_pow_left₀ pos (by linarith only [high] : p^2/v ≤ μ-1) 2]
  · linarith only [z,a.2.1]
  · intro i
    exact individual μ m p v (mean w f i) hv a.1 a.2.1 high (miss i)
      (outsider f w p m _ hw cap mass one diag hi bits size freq pair i)

end BoundedIntersections

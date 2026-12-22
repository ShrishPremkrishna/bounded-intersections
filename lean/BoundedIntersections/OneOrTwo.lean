module

public import BoundedIntersections.Family
public import BoundedIntersections.Packing

/-!
# The threshold for intersections of size one and two

`commonPointTwo`: a family that reaches the packing bound has a common point.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace BoundedIntersections

lemma twice (a : ℕ) : a.choose 2 * 2 = a * (a-1) := by
  simpa using Nat.choose_succ_right_eq a 1

lemma strictBoundary (p M : ℕ) (hp : 40 ≤ p) :
    (p^2+1)*p^2 ≠ M*p*(p-1) := by
  have h : 0 < p := by omega
  have e : 0 < p-1 := by omega
  intro eq
  rcases le_or_gt M (p^2+p+2) with l|l
  · have w := Nat.mul_le_mul_right (p-1) (Nat.mul_le_mul_right p l)
    rw [← eq] at w
    have a : (p^2+p+2)*p*(p-1)+2*p=(p^2+1)*p^2 := by
      rw [Nat.mul_sub_left_distrib]
      have b : (p^2+p+2)*p*1 ≤ (p^2+p+2)*p*p :=
        Nat.mul_le_mul_left _ h
      have q := Nat.sub_add_cancel b
      linarith only [q]
    omega
  · have t : p^2+p+3 ≤ M := by omega
    have w := Nat.mul_le_mul_right (p-1) (Nat.mul_le_mul_right p t)
    rw [← eq] at w
    rw [Nat.mul_sub_left_distrib] at w
    have b : (p^2+p+3)*p*1 ≤ (p^2+p+3)*p*p := Nat.mul_le_mul_left _ h
    nlinarith only [w,Nat.sub_add_cancel b,hp]

variable {n p : ℕ} (F : Finset (Finset (Fin n)))

lemma pairDegree (hp : 40 ≤ p) (hn : p^2+2 ≤ n)
    (sizes : ∀ U ∈ F, #U = p+1)
    (inter : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → #(U ∩ V) ≤ 2)
    (big : (n-1)*(n-2) ≤ #F*p*(p-1)) (fn : 0 < #F)
    (i j : Fin n) (ne : i ≠ j) :
    joint (uniformWeight ↥F) (fun x => vec x.val) i j ≤ (p:ℝ)/(n-1 : ℕ) := by
  have d := pack F sizes (k := 2) inter {i,j} (a := 1) (card_pair ne) (by omega)
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.choose_one_right,Fintype.card_fin] at d
  rw [show p+1-2=p-1 by omega] at d
  have w : #(through F {i,j})*(n-1) ≤ p*#F := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
    linarith only [Nat.mul_le_mul_left (n-1) d,big]
  have eq : joint (uniformWeight ↥F) (fun x => vec x.val) i j =
      (1/(#F:ℝ)) * (#(through F {i,j}) : ℝ) := by
    unfold joint mean squareIncidence uniformWeight through vec
    rw [← mul_sum,Fintype.card_coe]
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    congr 1
    rw [Finset.sum_subtype F (fun _ => Iff.rfl)
      (fun U => if ({i,j} : Finset _) ⊆ U then (1:ℝ) else 0)]
    apply sum_congr rfl
    intro U _
    simp only [insert_subset_iff,singleton_subset_iff]
    by_cases a : i ∈ U.val <;> by_cases b : j ∈ U.val <;> simp [a,b]
  rw [eq]
  have v : 0 < ((n-1 : ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have m : 0 < (#F:ℝ) := by exact_mod_cast fn
  field_simp
  rw [mul_comm p] at w
  exact_mod_cast w

/-- Equality, or a hypothetical violation, forces a common point. -/
theorem commonPointTwo (hp : 40 ≤ p) (hn : p^2+2 ≤ n)
    (sizes : ∀ U ∈ F, #U = p+1)
    (inter : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → 1 ≤ #(U ∩ V) ∧ #(U ∩ V) ≤ 2)
    (large : (n-1).choose 2 ≤ #F * p.choose 2) :
    ∃ i : Fin n, ∀ U ∈ F, i ∈ U := by
  have big := Nat.mul_le_mul_right 2 large
  rw [twice, mul_assoc,twice,show n-1-1=n-2 by omega,← mul_assoc] at big
  have : 3 ≤ n := by nlinarith
  have pos : 0 < (n-1)*(n-2) := Nat.mul_pos (by omega) (by omega)
  have fn : 0 < #F := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (pos.trans_le big))
  let _ : Nonempty ↥F := card_pos.mp fn |>.to_subtype
  let v : ℝ := (n-1 : ℕ)
  let W : ↥F → Finset (Fin n) := fun x => x.val
  have m : 0 < (Fintype.card ↥F : ℝ) := by positivity
  have hv : (p:ℝ)^2+1 ≤ v := by
    unfold v
    exact_mod_cast (show p^2+1 ≤ n-1 by omega)
  have sub : v-1 = ((n-2:ℕ):ℝ) := by
    unfold v
    rw [← show n-1-1=n-2 by omega,Nat.cast_sub (by omega : 1 ≤ n-1),Nat.cast_one]
  have card : (Fintype.card (Fin n):ℝ) = v+1 := by
    rw [Fintype.card_fin]
    unfold v
    exact_mod_cast (show n=n-1+1 by omega)
  by_contra none
  apply test W (p:ℝ) v (by exact_mod_cast hp) hv card
  · intro x
    exact_mod_cast sizes _ x.property
  · intro x y ne
    exact_mod_cast inter _ x.property _ y.property (fun e => ne (Subtype.ext e))
  · rw [sub,← mul_div_assoc,mul_one,div_le_iff₀ m,Fintype.card_coe,
      ← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ p)]
    unfold v
    exact_mod_cast (show (n-1)*(n-2) ≤ p*(p-1)*#F by linarith only [big])
  · intro e
    have eq : n-1 = p^2+1 := by unfold v at e; exact_mod_cast e
    have ee : (n-1)*(n-2) ≠ #F*p*(p-1) := by
      rw [eq,show n-2=p^2 by omega]
      exact strictBoundary _ _ hp
    rw [sub,← mul_div_assoc,mul_one,div_lt_iff₀ m,Fintype.card_coe,
      ← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ p)]
    unfold v
    exact_mod_cast (show (n-1)*(n-2) < p*(p-1)*#F by linarith only [lt_of_le_of_ne big ee])
  · exact pairDegree F hp hn sizes (fun _ a _ b e => (inter _ a _ b e).2) big fn
  · intro i
    have z : #(through F {i}) < #F := by
      apply card_lt_card
      refine ⟨filter_subset _ _,fun h => none ⟨i,fun U hu => ?_⟩⟩
      exact singleton_subset_iff.mp (mem_filter.mp (h hu)).2
    have eq : marginals W i = (1/(#F:ℝ)) * (#(through F {i}) : ℝ) := by
      unfold marginals mean uniformWeight vec W
      rw [← mul_sum,Fintype.card_coe]
      unfold through
      simp only [singleton_subset_iff,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
      congr 1
      exact (Finset.sum_subtype F (fun _ => Iff.rfl) (fun x => if i ∈ x then (1:ℝ) else 0)).symm
    rw [eq,one_div,inv_mul_lt_iff₀ (by exact_mod_cast fn : 0 < (#F:ℝ)),mul_one]
    exact_mod_cast z

end BoundedIntersections

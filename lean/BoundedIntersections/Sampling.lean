module

public import BoundedIntersections.Incidence
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FieldSimp

/-!
# Sampling with the point frequencies

Choose a block uniformly and then a `j`-subset of it with probability proportional to the product of
the weights `z`. After removing the chosen points, distinct blocks with the same choice have at most `t`
common points. `sparseBound` is Lemma 9 of the paper.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace BoundedIntersections
variable {I X : Type} [DecidableEq I]

/-- The elementary symmetric sum of degree `j` over `U`. -/
def elementary (z : I → ℝ) (U : Finset I) (j : ℕ) :=
  ∑ S ∈ U.powersetCard j, ∏ i ∈ S, z i

lemma extendSum (z : I → ℝ) (U : Finset I) (j : ℕ) :
    (↑j + 1 : ℝ) * elementary z U (j+1) =
    ∑ S ∈ U.powersetCard j, (∏ i ∈ S, z i) * ∑ i ∈ U \ S, z i := by
  let f (S T : Finset I) := if S ⊆ T then ∏ i ∈ T, z i else 0
  have left (T) (ht : T ∈ U.powersetCard (j+1)) :
      ∑ S ∈ U.powersetCard j, f S T = (↑j + 1 : ℝ) * ∏ i ∈ T, z i := by
    obtain ⟨h,c⟩ := mem_powersetCard.mp ht
    have e : (U.powersetCard j).filter (· ⊆ T) = T.powersetCard j := by
      ext S
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨a.1.trans h,a.2⟩,a.1⟩⟩
    unfold f
    rw [← sum_filter,e,sum_const,card_powersetCard,c,Nat.choose_succ_self_right,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have right (S) (hs : S ∈ U.powersetCard j) :
      ∑ T ∈ U.powersetCard (j+1), f S T =
      (∏ i ∈ S, z i) * ∑ i ∈ U \ S, z i := by
    obtain ⟨h,c⟩ := mem_powersetCard.mp hs
    unfold f
    rw [← sum_filter,mul_sum]
    symm
    apply sum_bij (fun i _ => insert i S)
    · intro i hi
      obtain ⟨l,r⟩ := mem_sdiff.mp hi
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset l h,by
        rw [card_insert_of_notMem r,c]⟩,subset_insert _ _⟩
    · intro i hi k _ e
      exact (mem_insert.mp (show i ∈ insert k S by rw [← e]; simp)).resolve_right
        (mem_sdiff.mp hi).2
    · intro T ht
      obtain ⟨a,b⟩ := mem_filter.mp ht
      obtain ⟨u,v⟩ := mem_powersetCard.mp a
      obtain ⟨i,it,ni⟩ := exists_mem_notMem_of_card_lt_card
        (show S.card < T.card by omega)
      refine ⟨i,mem_sdiff.mpr ⟨u it,ni⟩,eq_of_subset_of_card_le (insert_subset it b) ?_⟩
      rw [card_insert_of_notMem ni,c,v]
    · intro i hi
      rw [prod_insert (mem_sdiff.mp hi).2,mul_comm]
  unfold elementary
  rw [mul_sum]
  rw [← sum_congr rfl left, sum_comm]
  exact sum_congr rfl right

omit [DecidableEq I] in
lemma upperElementary {z : I → ℝ} (pos : ∀ i, 0 ≤ z i) (U : Finset I) (j : ℕ) :
    (j.factorial : ℝ) * elementary z U j ≤ (∑ i ∈ U, z i)^j := by
  classical
  induction j with
  | zero => simp [elementary]
  | succ j ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm (j+1:ℝ),
      mul_assoc, extendSum,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sum_nonneg fun i _ => pos i))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold elementary
    rw [sum_mul]
    apply sum_le_sum
    intro S _
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun i _ _ => pos i)
      (prod_nonneg fun i _ => pos i)

omit [DecidableEq I] in
lemma lowerElementary {z : I → ℝ} (pos : ∀ i, 0 ≤ z i)
    {ε u : ℝ} (e : 0 ≤ ε) (bound : ∀ i, z i ≤ ε) (U : Finset I)
    (mass : u ≤ ∑ i ∈ U, z i) (j : ℕ) (ok : 0 < u - j * ε) :
    (u - j * ε)^j ≤ (j.factorial : ℝ) * elementary z U j := by
  classical
  induction j with
  | zero => simp [elementary]
  | succ j ih =>
    rw [Nat.cast_add,Nat.cast_one] at ok ⊢
    have a : u - (j+1:ℝ)*ε ≤ u - j*ε := by linarith
    have le := (pow_le_pow_left₀ ok.le a j).trans (ih (ok.trans_le a))
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm (j+1:ℝ) (j.factorial : ℝ),
      mul_assoc,extendSum,pow_succ]
    refine (mul_le_mul_of_nonneg_right le ok.le).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold elementary
    rw [sum_mul]
    apply sum_le_sum
    intro S hs
    obtain ⟨h,c⟩ := mem_powersetCard.mp hs
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => pos i)
    have sm : ∑ i ∈ S, z i ≤ j * ε := by
      simpa [c] using sum_le_card_nsmul S z ε (fun i _ => bound i)
    linarith only [a,sm,mass,sum_sdiff h (f := z)]

/-- The incidence vector of a set. -/
def vec (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0

variable [Fintype I] [Fintype X]

lemma vecDot (S T : Finset I) : dot (vec S) (vec T) = #(S ∩ T) := by
  unfold dot vec
  rw [← show (univ.filter fun i => i ∈ S ∩ T) = S ∩ T by ext; simp]
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [h]

lemma vecMass (S : Finset I) : (∑ i, vec S i) = (S.card : ℝ) := by
  simp [vec]

lemma eraseDot (S T R : Finset I) (a : R ⊆ S) (b : R ⊆ T) :
    dot (vec (S \ R)) (vec (T \ R)) + R.card = #(S ∩ T) := by
  have e : (S \ R) ∩ (T \ R) = (S ∩ T) \ R := by
    ext i
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩⟩
  rw [vecDot,e,← Nat.cast_add,card_sdiff_add_card_eq_card (subset_inter a b)]

/-- The product weight of a `j`-set `R`. -/
def wt (z : I → ℝ) (j : ℕ) (R : Finset I) : ℝ :=
  if R.card = j then ∏ i ∈ R, z i else 0

lemma wtSum (z : I → ℝ) (j : ℕ) (U : Finset I) :
    ∑ R : Finset I, (if R ⊆ U then wt z j R else 0) = elementary z U j := by
  unfold wt elementary
  simp only [← sum_filter]
  congr 1
  ext R
  simp [mem_powersetCard]

omit [Fintype I] [DecidableEq I] in
lemma wtPos {z : I → ℝ} (pos : ∀ i, 0 ≤ z i) (j : ℕ) (R : Finset I) :
    0 ≤ wt z j R := by
  unfold wt
  split
  · exact prod_nonneg fun i _ => pos i
  · exact le_rfl

omit [Fintype I] [DecidableEq I] in
lemma wtSupport {z : I → ℝ} {j : ℕ} {R : Finset I} (h : wt z j R ≠ 0) :
    R.card = j ∧ ∀ i ∈ R, z i ≠ 0 := by
  unfold wt at h
  split at h
  next e => exact ⟨e,fun i hi zero => h (prod_eq_zero hi zero)⟩
  next => contradiction

/-- The uniform weights. -/
def uniformWeight (X : Type) [Fintype X] (_ : X) : ℝ := 1 / Fintype.card X

/-- The point frequencies of a uniformly random block. -/
def marginals (W : X → Finset I) : I → ℝ := mean (uniformWeight X) (fun x => vec (W x))

/-- The joint law of a uniform block `x` and a `j`-subset `R` of it, chosen with product weights. -/
def sample (W : X → Finset I) (z : I → ℝ) (j : ℕ) (R : Finset I) (x : X) :=
  (if R ⊆ W x then wt z j R else 0) / (Fintype.card X * elementary z (W x) j)

omit [Fintype I] in
lemma sampleSupport {W : X → Finset I} {z : I → ℝ} {j : ℕ} {R : Finset I} {x : X}
    (h : sample W z j R x ≠ 0) : R ⊆ W x ∧ #R = j ∧ ∀ i ∈ R, z i ≠ 0 := by
  unfold sample at h
  by_cases e : R ⊆ W x
  · rw [ite_eq_left e] at h
    exact ⟨e,wtSupport (fun hz => h (by rw [hz,zero_div]))⟩
  · simp [e] at h

lemma sampleMass (W : X → Finset I) (z : I → ℝ) (j : ℕ)
    (den : ∀ x, 0 < elementary z (W x) j) (x : X) :
    ∑ R : Finset I, sample W z j R x = uniformWeight X x := by
  unfold sample uniformWeight
  simp only [div_eq_mul_inv, ← sum_mul, wtSum]
  rw [← div_eq_mul_inv,← div_eq_mul_inv]
  have nz := (den x).ne'
  rw [← div_div,div_right_comm,div_self nz]

variable [Nonempty X]

lemma priorMass (X : Type) [Fintype X] [Nonempty X] :
    ∑ x, uniformWeight X x = 1 := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [uniformWeight,h]

omit [Nonempty X] in
lemma reassemble (W : X → Finset I) (z : I → ℝ) (j : ℕ)
    (den : ∀ x, 0 < elementary z (W x) j)
    (p : I → ℝ) (hp : p = marginals W)
    (b : I → ℝ) (hb : b = fun i => ∑ R, ∑ x, sample W z j R x * vec R i) (i : I) :
    p i = ∑ R, mean (sample W z j R) (fun x => vec (W x \ R)) i + b i := by
  rw [hp,hb]
  unfold marginals mean
  simp only [← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sampleMass W z j den x, sum_mul]
  apply sum_congr rfl
  intro R _
  by_cases a : sample W z j R x = 0
  · simp [a]
  by_cases c : i ∈ R
  · have y := (sampleSupport a).1 c
    simp [vec,c,y]
  · simp [vec,c]

/-- The sampling inequality for the mean intersection size. -/
theorem sampler (W : X → Finset I) (z : I → ℝ) (j : ℕ)
    (n t u ε b : ℝ) (hn : t + (j:ℝ) ≤ n)
    (sizes : ∀ x, (#(W x) : ℝ) = n)
    (inter : ∀ x y, x ≠ y → (#(W x ∩ W y) : ℝ) ≤ t + j)
    (pos : ∀ i, 0 ≤ z i) (e : 0 ≤ ε) (cap : ∀ i, z i ≤ ε)
    (mass : ∀ x, u ≤ ∑ i ∈ W x, z i) (ok : 0 < u - j * ε)
    (light : ∀ i, z i ≠ 0 → marginals W i ≤ b) :
    dot (marginals W) (marginals W) ≤ t +
      (n - (t+j)) / Fintype.card X * ((∑ i, z i) / (u - j * ε))^j + 2*j*b := by
  let p := marginals W
  let w := sample W z j
  let E := (u - j * ε)^j
  let B (R : Finset I) := (j.factorial:ℝ) * wt z j R / (Fintype.card X * E)
  have m : 0 < (Fintype.card X : ℝ) := by positivity
  have fac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have ep : 0 < E := pow_pos ok j
  have den (x) : 0 < elementary z (W x) j := by
    exact pos_of_mul_pos_right (ep.trans_le (lowerElementary pos e cap _ (mass x) j ok)) fac.le
  have pp (R x) : 0 ≤ w R x := by
    apply div_nonneg _ (mul_pos m (den x)).le
    split
    · exact wtPos pos _ _
    · exact le_rfl
  have tot : ∑ R, ∑ x, w R x = 1 := by
    rw [sum_comm]
    unfold w
    simp_rw [sampleMass W z j den]
    exact priorMass X
  have cost (R) : 0 ≤ B R := div_nonneg
    (mul_nonneg fac.le (wtPos pos j R)) (mul_pos m ep).le
  have env (R x) : w R x ≤ B R := by
    unfold w sample
    split
    · unfold B
      rw [div_le_div_iff₀ (mul_pos m (den x)) (mul_pos m ep)]
      have l := mul_le_mul_of_nonneg_left (lowerElementary pos e cap _ (mass x) j ok)
        (mul_nonneg m.le (wtPos pos j R))
      dsimp [E]
      linarith only [l]
    · rw [zero_div]
      exact cost R
  have sumB : ∑ R, B R ≤ ((∑ i, z i) / (u - j * ε))^j / Fintype.card X := by
    have a : ∑ R, wt z j R = elementary z univ j := by simpa using wtSum z j univ
    unfold B E
    simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
    rw [a]
    have le := upperElementary pos univ j
    rw [mul_pow, mul_assoc, mul_inv, mul_comm ((Fintype.card X : ℝ)⁻¹)]
    rw [← mul_assoc, mul_assoc ((∑ i, z i)^j), inv_pow]
    exact mul_le_mul_of_nonneg_right le (mul_nonneg (inv_nonneg.mpr (pow_nonneg ok.le j)) (inv_nonneg.mpr m.le))
  let f (R : Finset I) (x : X) := vec (W x \ R)
  have pairs R x y (a : w R x ≠ 0) (c : w R y ≠ 0) (ne : x ≠ y) :
      dot (f R x) (f R y) ≤ t := by
    have l := sampleSupport a
    have r := sampleSupport c
    have eq := eraseDot _ _ _ l.1 r.1
    rw [l.2.1] at eq
    unfold f
    linarith only [eq,inter x y ne]
  have diag R x (a : w R x ≠ 0) : dot (f R x) (f R x) ≤ t + (n-(t+j)) := by
    have l := sampleSupport a
    have eq := eraseDot _ _ _ l.1 l.1
    rw [l.2.1,inter_self,sizes] at eq
    unfold f
    linarith only [eq]
  let r (i : I) := ∑ R, ∑ x, w R x * vec R i
  have rp i : 0 ≤ r i := sum_nonneg fun R _ => sum_nonneg fun x _ =>
    mul_nonneg (pp R x) (by unfold vec; split <;> norm_num)
  have rl i (a : r i ≠ 0) : p i ≤ b := by
    apply light
    intro eq
    apply a
    apply sum_eq_zero
    intro R _
    apply sum_eq_zero
    intro x _
    by_cases h : w R x = 0
    · rw [h,zero_mul]
    have no : i ∉ R := fun hi => (sampleSupport h).2.2 i hi eq
    simp [vec,no]
  have rm : ∑ i, r i = j := by
    unfold r
    rw [sum_comm]
    conv_rhs => rw [← one_mul (j : ℝ),← tot, sum_mul]
    apply sum_congr rfl
    intro R _
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum,vecMass]
    by_cases a : w R x = 0
    · simp [a]
    rw [(sampleSupport a).2.1]
  have h := restore p r w f t (n-(t+j)) j b B pp tot (sub_nonneg.mpr hn)
    cost env pairs diag (reassemble W z j den p rfl r rfl) rm rp rl
  refine h.trans ?_
  have l := mul_le_mul_of_nonneg_left sumB (sub_nonneg.mpr hn)
  simp only [div_eq_mul_inv] at l ⊢
  linarith only [l]

omit [Fintype I] in
lemma freqNonneg (W : X → Finset I) (i : I) : 0 ≤ marginals W i := by
  apply sum_nonneg
  intro x _
  apply mul_nonneg
  · unfold uniformWeight; positivity
  · simp only [vec]; split <;> norm_num

lemma totalFreq (W : X → Finset I) (n : ℝ) (sizes : ∀ x, (#(W x) : ℝ) = n) :
    ∑ i, marginals W i = n := by
  unfold marginals mean
  rw [sum_comm]
  simp only [← mul_sum,vecMass,sizes,← sum_mul,priorMass,one_mul]

lemma freqIn (W : X → Finset I) (t n : ℝ) (ht : t ≤ n) (sizes : ∀ x, (#(W x) : ℝ) = n)
    (inter : ∀ x y, x ≠ y → t ≤ (#(W x ∩ W y) : ℝ)) (x : X) :
    t ≤ ∑ i ∈ W x, marginals W i := by
  have e : dot (vec (W x)) (marginals W) = ∑ i ∈ W x, marginals W i := by
    simp [dot,vec,ite_mul]
  rw [← e]
  unfold marginals
  rw [dotMean]
  conv_lhs => rw [← one_mul t,← priorMass X, sum_mul]
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (by unfold uniformWeight; positivity)
  rw [vecDot]
  by_cases eq : x = y
  · subst y; rwa [inter_self,sizes]
  exact inter _ _ eq

lemma freqLower (W : X → Finset I) (t n : ℝ) (ht : t ≤ n) (sizes : ∀ x, (#(W x) : ℝ) = n)
    (inter : ∀ x y, x ≠ y → t ≤ (#(W x ∩ W y) : ℝ)) :
    t ≤ dot (marginals W) (marginals W) := by
  unfold marginals
  rw [collision]
  conv_lhs => rw [← one_mul t,← priorMass X, sum_mul]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (by unfold uniformWeight; positivity)
  conv_lhs => rw [← one_mul t,← priorMass X, sum_mul]
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (by unfold uniformWeight; positivity)
  rw [vecDot]
  by_cases eq : x = y
  · subst y; rwa [inter_self,sizes]
  exact inter _ _ eq

lemma twoSided (W : X → Finset I) (t k n b : ℝ)
    (sizes : ∀ x, (#(W x) : ℝ) = n)
    (inter : ∀ x y, x ≠ y → t ≤ (#(W x ∩ W y) : ℝ) ∧ (#(W x ∩ W y) : ℝ) ≤ k)
    (cap : ∀ i, marginals W i ≤ b) (hb : b ≤ 1) :
    let μ := dot (marginals W) (marginals W)
    (1-b)^2 * μ ≤ (μ-t)*(k-μ) + (n-t)*(n-k)/Fintype.card X := by
  let v := fun x => vec (W x)
  have h (x : X) : 0 ≤ uniformWeight X x := by unfold uniformWeight; positivity
  have low := varianceLower (uniformWeight X) v h (priorMass X) (by
    intro x i; unfold v vec; split <;> simp)
  have high := varianceUpper (uniformWeight X) v t k n h (priorMass X)
    (by intro x; simp [v,vecDot,sizes]) (by simpa [v,vecDot])
  have diag : ∑ x, uniformWeight X x ^ 2 = (1:ℝ) / Fintype.card X := by
    have pos : 0 < (Fintype.card X : ℝ) := by positivity
    simp only [uniformWeight,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  rw [diag, ← mul_div_assoc,mul_one] at high
  intro μ
  refine le_trans ?_ (low.trans high)
  unfold μ dot
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have a := pow_le_pow_left₀ (sub_nonneg.mpr hb) (sub_le_sub_left (cap i) 1) 2
  change (1-b)^2 * (marginals W i * marginals W i) ≤
      marginals W i ^ 2 * (1-marginals W i)^2
  rw [mul_comm,← sq]
  exact mul_le_mul_of_nonneg_left a (sq_nonneg _)

/-- A size bound independent of the cardinality of I. Here n is the size of
each block, all intersections lie between t and t+j, b bounds the fraction
of the blocks containing any given element, and t > j*b. -/
theorem sparseBound (W : X → Finset I) (t n b : ℝ) (j : ℕ)
    (sizes : ∀ x, (#(W x) : ℝ) = n)
    (inter : ∀ x y, x ≠ y → t ≤ (#(W x ∩ W y) : ℝ) ∧ (#(W x ∩ W y) : ℝ) ≤ t+j)
    (cap : ∀ i, marginals W i ≤ b) (hb : 0 ≤ b) (ub : b ≤ 1)
    (ok : 0 < t - j*b) (enough : t+j ≤ n) :
    (Fintype.card X : ℝ) * ((1-b)^2*t - 2*(j:ℝ)^2*b) ≤
      (n-(t+j)) * (j*(n/(t-j*b))^j + (n-t)) := by
  have lower := fun x y ne => (inter x y ne).1
  have htn : t ≤ n := by have := Nat.cast_nonneg (α := ℝ) j; linarith
  have a := sampler W (marginals W) j n t t b b enough sizes
      (fun x y ne => (inter x y ne).2) (freqNonneg W) hb cap
      (freqIn W t n htn sizes lower) ok (fun i _ => cap i)
  rw [totalFreq W n sizes] at a
  let μ := dot (marginals W) (marginals W)
  have v := twoSided W t (t+j) n b sizes inter cap ub
  have e := freqLower W t n htn sizes lower
  have jpos := Nat.cast_nonneg (α := ℝ) j
  have bound := mul_le_mul_of_nonneg_left a jpos
  have small := mul_le_mul_of_nonneg_left e (sq_nonneg (1-b))
  have pos : 0 < (Fintype.card X : ℝ) := by positivity
  rw [mul_comm (Fintype.card X : ℝ),← le_div_iff₀ pos]
  have delta := sq_nonneg (μ-t)
  unfold μ at delta
  simp only [div_eq_mul_inv] at bound v ⊢
  linarith only [small,v,bound,delta]

end BoundedIntersections

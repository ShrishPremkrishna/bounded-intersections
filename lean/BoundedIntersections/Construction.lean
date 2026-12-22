module

public import Mathlib

/-!
# The construction

The points are the `q ^ 2` points of the affine plane over a field `K` with `q` elements and `q + 2`
labels: `v` for the vertical direction, `star`, and `dir a` for the slope `a`. The blocks are the lines
with two labels each, the parabola `y = x ^ 2` with the labels `v` and `star`, and the set of all labels.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace BoundedIntersections.Construction

variable {K : Type} [Field K] [Fintype K]

abbrev Tag (K : Type) := Option (Option K)
abbrev Space (K : Type) := (K × K) ⊕ Tag K
def v : Tag K := none
def star : Tag K := some none
def dir (a : K) : Tag K := some (some a)

def graph (f : K → K) : Finset (K × K) := univ.image (fun x => (x,f x))
def col (b : K) : Finset (K × K) := univ.image (fun y => (b,y))
def line (a b : K) := graph (fun x => a*x+b)
def arc : Finset (K × K) := graph (fun x => x^2)

omit [Field K] in
@[simp] lemma onGraph (f : K → K) (x y : K) : (x,y) ∈ graph f ↔ f x = y := by
  simp [graph]
omit [Field K] in
@[simp] lemma onCol (b x y : K) : (x,y) ∈ col b ↔ b = x := by
  simp [col]
omit [Field K] in
@[simp] lemma graphSize (f : K → K) : #(graph f) = Fintype.card K := by
  unfold graph
  rw [card_image_of_injective, card_univ]
  exact fun x y h => congrArg Prod.fst h
omit [Field K] in
@[simp] lemma colSize (b : K) : #(col b) = Fintype.card K := by
  unfold col
  rw [card_image_of_injective, card_univ]
  exact fun x y h => congrArg Prod.snd h

omit [Field K] in
lemma graphCol (f : K → K) (b : K) : #(graph f ∩ col b) = 1 := by
  apply card_eq_one.mpr
  refine ⟨(b,f b),?_⟩
  ext ⟨x,y⟩
  simp only [mem_inter,onGraph,onCol,mem_singleton,Prod.mk.injEq]
  grind

lemma twoLines (a b c d : K) (h : a ≠ c) : #(line a b ∩ line c d) = 1 := by
  let u := (d-b)/(a-c)
  have e : (a-c)*u=d-b := mul_div_cancel₀ _ (sub_ne_zero.mpr h)
  apply card_eq_one.mpr
  refine ⟨(u,a*u+b),?_⟩
  ext ⟨x,y⟩
  simp only [line,mem_inter,onGraph,mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨l,r⟩
    have eq : x = u := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr h)
      linear_combination l - r - e
    exact ⟨eq,by rw [← l,eq]⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,by linear_combination -e⟩

lemma secant (a b : K) : #(line a b ∩ arc) ≤ 2 := by
  let S := line a b ∩ arc
  by_cases h : S.Nonempty
  · obtain ⟨⟨u,w⟩,hu⟩ := h
    simp only [S,line,arc,mem_inter,onGraph] at hu
    have sub : S ⊆ {(u,w),(a-u,(a-u)^2)} := by
      rintro ⟨x,y⟩ hx
      simp only [S,line,arc,mem_inter,onGraph] at hx
      have e : (x-u)*(x-(a-u)) = 0 := by
        linear_combination hx.2 - hx.1 - hu.2 + hu.1
      rcases mul_eq_zero.mp e with l|r
      · rw [sub_eq_zero.mp l] at hx ⊢
        simp [← hx.2,hu.2]
      · rw [sub_eq_zero.mp r] at hx ⊢
        simp [← hx.2]
    exact le_trans (card_le_card sub) card_le_two
  · change #S ≤ 2
    simp [not_nonempty_iff_eq_empty.mp h]

def turn (u a : K) := if a = 0 then 1 else if a = 1 then u else 0
def extra (u a b : K) : Tag K :=
  if #(line a b ∩ arc) = 0 then star else dir (turn u a)

omit [Fintype K] in
lemma cycle (u : K) (h : u ≠ 0) (j : u ≠ 1) (a : K) :
    turn u a ≠ a ∧ turn u (turn u a) ≠ a := by
  unfold turn
  split_ifs <;> simp_all
  grind

lemma pairBound {α : Type} [DecidableEq α] {a b c d : α} (ne : a ≠ c)
    (cross : b = c → d ≠ a) : #(({a,b} : Finset α) ∩ {c,d}) ≤ 1 := by
  apply card_le_one.mpr
  simp only [mem_inter,mem_insert,mem_singleton]
  grind

omit [Field K] [Fintype K] in
lemma overlap (A B : Finset (K × K)) (S T : Finset (Tag K)) :
    #(A.disjSum S ∩ B.disjSum T) = #(A ∩ B) + #(S ∩ T) := by
  rw [← card_disjSum]
  congr 1
  ext z
  cases z <;> simp

def block (u : K) : Space K → Finset (Space K)
  | .inl (a,b) => (line a b).disjSum {dir a,extra u a b}
  | .inr (some (some t)) => (col t).disjSum {v,dir 0}
  | .inr (some none) => (arc : Finset (K × K)).disjSum {v,star}
  | .inr none => (∅ : Finset (K × K)).disjSum univ

lemma extra_ne (u : K) (h : u ≠ 0) (j : u ≠ 1) (a b : K) :
    dir a ≠ extra u a b := by
  unfold extra
  split
  · simp [dir,star]
  · simpa [dir] using (cycle u h j a).1.symm

lemma size (u : K) (h : u ≠ 0) (j : u ≠ 1) (z : Space K) :
    #(block u z) = Fintype.card K + 2 := by
  rcases z with ⟨a,b⟩|(_|(_|t))
  · rw [block,card_disjSum,card_pair (extra_ne u h j a b),line,graphSize]
  · simp [block,Tag,Fintype.card_option]
  · simp [block,arc,v,star]
  · simp [block,v,dir]

def good (A B : Finset (Space K)) := 1 ≤ #(A ∩ B) ∧ #(A ∩ B) ≤ 2

omit [Field K] [Fintype K] in
lemma flip {A B : Finset (Space K)} (e : good A B) : good B A := by
  simpa [good,inter_comm B] using e

lemma slopes (u : K) (h : u ≠ 0) (j : u ≠ 1) (a b c d : K)
    (ne : (a,b) ≠ (c,d)) :
    good (block u (.inl (a,b))) (block u (.inl (c,d))) := by
  unfold good
  rw [block,block,overlap]
  by_cases ac : a = c
  · subst c
    have empty : line a b ∩ line a d = ∅ := by
      ext ⟨x,y⟩
      simp only [line,mem_inter,onGraph,notMem_empty,iff_false]
      exact fun e => ne (by rw [add_left_cancel (e.1.trans e.2.symm)])
    rw [empty,card_empty,zero_add]
    refine ⟨card_pos.mpr ⟨dir a,by simp⟩,?_⟩
    exact (card_le_card inter_subset_left).trans card_le_two
  · rw [twoLines a b c d ac]
    have bound : #(({dir a,extra u a b} : Finset (Tag K)) ∩ {dir c,extra u c d}) ≤ 1 := by
      apply pairBound (by simpa [dir] using ac)
      unfold extra
      split_ifs <;> simp [dir,star]
      rintro rfl
      exact (cycle u h j a).2
    omega

lemma slopeCol (u a b t : K) :
    good (block u (.inl (a,b))) (block u (.inr (dir t))) := by
  unfold good dir
  rw [block,block,overlap,line,graphCol]
  have bound : #(({dir a,extra u a b} : Finset (Tag K)) ∩ {v,dir 0}) ≤ 1 := by
    apply pairBound (by simp [dir,v])
    unfold extra
    split <;> simp [v,dir,star]
  omega

lemma slopeArc (u a b : K) :
    good (block u (.inl (a,b))) (block u (.inr star)) := by
  unfold good star
  rw [block,block,overlap]
  have h := secant a b
  unfold extra
  split
  next e =>
    have one : ({dir a,star} : Finset (Tag K)) ∩ {v,star} = {star} := by
      ext z
      simp [dir,v,star]
    rw [e,one,card_singleton]
    decide
  next e =>
    have zero : ({dir a,dir (turn u a)} : Finset (Tag K)) ∩ {v,star} = ∅ := by
      ext z
      simp [dir,v,star]
    rw [zero,card_empty]
    omega

lemma infinity (u : K) (h : u ≠ 0) (j : u ≠ 1) (z : Space K) (ne : z ≠ .inr none) :
    good (block u z) (block u (.inr none)) := by
  unfold good
  rcases z with ⟨a,b⟩|(_|(_|t))
  · rw [block,block,overlap,inter_empty,inter_univ,card_pair (extra_ne u h j a b)]
    simp
  · exact (ne rfl).elim
  · rw [block,block,overlap]
    simp [v,star]
  · rw [block,block,overlap]
    simp [v,dir]

lemma colArc (u t : K) :
    good (block u (.inr (dir t))) (block u (.inr star)) := by
  unfold good dir star
  rw [block,block,overlap,inter_comm (col t),arc,graphCol]
  have e : ({v,dir 0} : Finset (Tag K)) ∩ {v,star} = {v} := by
    ext z
    simp [v,star,dir]
  rw [e,card_singleton]
  decide

lemma isGood (u : K) (h : u ≠ 0) (j : u ≠ 1) (z w : Space K) (ne : z ≠ w) :
    good (block u z) (block u w) := by
  by_cases a : z = .inr none
  · subst z
    exact flip (infinity u h j w ne.symm)
  by_cases b : w = .inr none
  · subst w
    exact infinity u h j z ne
  rcases z with ⟨i,k⟩|(_|(_|t)) <;> rcases w with ⟨l,m⟩|(_|(_|r)) <;>
    try first | exact (a rfl).elim | exact (b rfl).elim | exact (ne rfl).elim
  · exact slopes u h j i k l m (fun e => ne (congrArg Sum.inl e))
  · exact slopeArc u i k
  · exact slopeCol u i k r
  · exact flip (slopeArc u l m)
  · exact flip (colArc u r)
  · exact flip (slopeCol u l m t)
  · exact colArc u t
  · have e : col t ∩ col r = ∅ := by
      ext ⟨x,y⟩
      simp only [mem_inter,onCol,notMem_empty,iff_false]
      rintro ⟨rfl,rfl⟩
      exact ne rfl
    unfold good
    rw [block,block,overlap,e,inter_self]
    simp [v,dir]

def exampleAt (q : ℕ) : Prop :=
  let n := q^2+q+2
  let s := q+2
  ∃ F : Finset (Finset (Fin n)), #F = n ∧
    (∀ U ∈ F, #U = s) ∧
    (∀ U ∈ F, ∀ V ∈ F, U ≠ V → 1 ≤ #(U ∩ V) ∧ #(U ∩ V) ≤ 2) ∧
    (n-1).choose 2 < #F * (s-1).choose 2

theorem overField (K : Type) [Field K] [Fintype K] (q : ℕ)
    (c : Fintype.card K = q) (hq : 3 ≤ q) : exampleAt q := by
  obtain ⟨u,hu,hj⟩ : ∃ u : K, u ≠ 0 ∧ u ≠ 1 := by
    by_contra! h
    have sub : (univ : Finset K) ⊆ {0,1} := by
      intro z _
      exact mem_insert.mpr (or_iff_not_imp_left.mpr (fun ne => mem_singleton.mpr (h z ne)))
    have k := (card_le_card sub).trans card_le_two
    rw [card_univ,c] at k
    omega
  have card : Fintype.card (Space K) = q^2+q+2 := by
    simp only [Space,Tag,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,c]
    ring
  let e := (Fintype.equivFinOfCardEq card).toEmbedding
  let B := fun z => (block u z).map e
  have sizes (z : Space K) : #(B z) = q+2 := by
    unfold B
    rw [card_map,size u hu hj,c]
  have pair (z w : Space K) (ne : z ≠ w) :
      1 ≤ #(B z ∩ B w) ∧ #(B z ∩ B w) ≤ 2 := by
    unfold B
    rw [← map_inter,card_map]
    exact isGood u hu hj z w ne
  have inj : Function.Injective B := by
    intro z w eq
    by_contra ne
    have upper := (pair z w ne).2
    rw [eq,inter_self,sizes] at upper
    omega
  have count : #(univ.image B) = q^2+q+2 := by rw [card_image_of_injective _ inj,card_univ,card]
  refine ⟨univ.image B,count,?_,?_,?_⟩
  · intro U h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact sizes z
  · intro U h V j ne
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    obtain ⟨w,_,rfl⟩ := mem_image.mp j
    exact pair z w (fun eq => ne (congrArg B eq))
  · have choose (a : ℕ) : a.choose 2 * 2 = a * (a-1) := by
      simpa using Nat.choose_succ_right_eq a 1
    apply (show ∀ {a b : ℕ}, a * 2 < b * 2 → a < b from fun {_ _} h => by omega)
    rw [count,mul_assoc,choose,choose]
    simp only [Nat.reduceSubDiff,Nat.add_sub_cancel]
    nlinarith

theorem primePower (p d : ℕ) (hp : p.Prime) (ld : 0 < d) (l : 3 ≤ p^d) :
    exampleAt (p^d) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p d) := Fintype.ofFinite _
  exact overField (GaloisField p d) _ (by rw [← Nat.card_eq_fintype_card,GaloisField.card p d ld.ne']) l

end BoundedIntersections.Construction

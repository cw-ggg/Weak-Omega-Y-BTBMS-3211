import R5ZFeeTreePlain
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q f m i j u v k : ℕ} {h g H : Addr} {σ : Atlas}
variable {x y d n : ℕ}
variable {X Y : List ℕ} {strict : Bool}

def children (A : Table) (i : ℕ) := roots A i (i+1) (endpoint A i)

def packet (A : Table) (L : List ℕ) := L.flatMap (tape A (headAt A))

theorem packet_eq (r : Partition A q y x X) :
    packet A X = (List.range' x (y-x)).map (headAt A) := by
  induction r with
  | nil => simp [packet]
  | @cons i j L d w k ih =>
    have a := w.nonempty
    have b := k.bound
    rw [packet,List.flatMap_cons,←packet,ih,tape,end_at w,← List.map_append,
      show y-i=j-i+(y-j) by omega,←List.range'_append,one_mul,Nat.add_sub_of_le a.le]

theorem emit (o : A.Ordered) (b : i < A.n) :
    tape A (headAt A) i = headAt A i :: packet A (children A i) := by
  have p := block o b
  have u := p.nonempty
  rw [children,packet_eq (partition o p),tape,show endpoint A i-i=endpoint A i-(i+1)+1 by omega,
    List.range'_succ,List.map_cons]

/-- 高孩子列表的递归字典比较，`true` 表严格小，`false` 表逐树等价。 -/
inductive Compare (A : Table) : List ℕ → List ℕ → Bool → Prop where
  | empty : Compare A [] [] false
  | shorter {y : ℕ} {Y : List ℕ} : Compare A [] (y::Y) true
  | charge {x y : ℕ} {X Y : List ℕ} : headAt A x < headAt A y → Compare A (x::X) (y::Y) true
  | high {x y : ℕ} {X Y : List ℕ} : headAt A x = headAt A y → Compare A (children A x) (children A y) true →
      Compare A (x::X) (y::Y) true
  | next {x y : ℕ} {X Y : List ℕ} {strict : Bool} : headAt A x = headAt A y → Compare A (children A x) (children A y) false →
      Compare A X Y strict → Compare A (x::X) (y::Y) strict

def Group (A : Table) (m : ℕ) (X : List ℕ) := 2 ≤ m ∧ ∀ i ∈ X, OY.Direct A m i

theorem group (z : 2 < i) : Group A i (children A i) :=
  ⟨z.le,fun _ h => (roots_mem.mp h).2.2⟩

theorem Group.rest (h : Group A m (x::X)) : Group A m X :=
  ⟨h.1,fun i y => h.2 i (List.mem_cons_of_mem _ y)⟩

theorem Group.first (h : Group A m (x::X)) : 2 < x ∧ x < A.n := by
  have v := (h.2 x List.mem_cons_self).1
  exact ⟨h.1.trans_lt v.left,Table.bound v.choose_spec⟩

theorem tag_depth (s : Anchors A) (o : A.Ordered) (p : Bare A) (l : 2 < i) (b : i < A.n) :
    (ofLex (headAt A i)).1 + 5 = 2 * depth A i := by
  obtain ⟨a,m,_,d,t,_⟩ := p l b
  have y : Pays (col A i) secondRow m := ⟨t,fun ⦃_⦄ k => d.2 ⟨_,k⟩⟩
  rw [headAt,publicHead,ofLex_toLex,publicTag,depth_position s o p l.le b,positionOf,(s.chain o a y).2,
    List.length_append,List.length_singleton];omega

theorem deeper (s : Anchors A) (o : A.Ordered) (p : Bare A) (l : 2 < i) (b : i < A.n)
    (t : OY.Direct A m i) (r : Group A m X) {a c : Header} {W : List Header}
    (y : 2 < x) (u : x < A.n) (eq : headAt A i = headAt A x)
    (e : packet A X = a::W) (h : c ∈ packet A (children A x)) : a < c := by
  have first : ∃ j, OY.Direct A m j ∧ a = headAt A j := by
    cases X with
    | nil => contradiction
    | cons j X =>
      rw [packet,List.flatMap_cons,emit o r.first.2,List.cons_append] at e
      exact ⟨j,r.2 _ List.mem_cons_self,(List.cons.inj e).1.symm⟩
  obtain ⟨j,d,rfl⟩ := first
  rw [children,packet_eq (partition o (block o u))] at h
  obtain ⟨u,y,rfl⟩ := List.mem_map.mp h
  have k := List.mem_range'_1.mp y
  have v := block o (show x < A.n from by assumption)
  have y0 := v.bound
  have w := depth_lt ((v.span u).mpr (by omega))
  apply Prod.Lex.lt_iff.mpr;left
  have k0 := tag_depth s o p (r.1.trans_lt d.1.left) (Table.bound d.1.choose_spec)
  have k1 := tag_depth s o p (by omega : 2 < u) (by omega)
  rw [depth_succ d] at k0
  have dx := tag_depth s o p l b
  have dy := tag_depth s o p (show 2 < x from by assumption) (show x < A.n from by assumption)
  rw [eq,depth_succ t] at dx
  omega

theorem after_less {U V L R : List Header} (k : U < V)
    (b : ∀ a W, L = a::W → ∀ c ∈ V, a < c) : U ++ L < V ++ R := by
  induction k with
  | nil =>
    cases L with
    | nil => exact .nil
    | cons a W => exact .rel (b a W rfl _ List.mem_cons_self)
  | rel t => exact .rel t
  | cons _ ih => exact .cons (ih (fun a W e c t => b a W e c (List.mem_cons_of_mem _ t)))

theorem compare (s : Anchors A) (o : A.Ordered) (p : Bare A) (r : Group A m X) (t : Group A n Y)
    (h : Compare A X Y strict) : if strict then packet A X < packet A Y else packet A X = packet A Y := by
  induction h generalizing m n with
  | empty => rfl
  | shorter =>
    simp only [if_true,packet,List.flatMap_cons,emit o t.first.2,List.cons_append,List.flatMap_nil]
    exact .nil
  | charge l =>
    simp only [if_true,packet,List.flatMap_cons,emit o t.first.2,emit o r.first.2,List.cons_append]
    exact .rel l
  | high e _ ih =>
    have k := ih (group r.first.1) (group t.first.1)
    simp only [if_true] at k ⊢
    rw [packet,packet,List.flatMap_cons,List.flatMap_cons,emit o r.first.2,emit o t.first.2,
      List.cons_append,List.cons_append,e]
    exact .cons (after_less k fun _ _ a _ u => deeper s o p r.first.1 r.first.2 (r.2 _ List.mem_cons_self)
      r.rest t.first.1 t.first.2 e a u)
  | @next x y X Y k e _ _ ih it =>
    have h := ih (group r.first.1) (group t.first.1)
    have l := it r.rest t.rest
    simp only [Bool.false_eq_true,if_false] at h
    simp only [packet,List.flatMap_cons,emit o r.first.2,emit o t.first.2,List.cons_append,e]
    cases k
    · simp only [Bool.false_eq_true,if_false] at l ⊢
      rw [←packet,←packet,←packet,←packet,l,h]
    simp only [if_true] at l ⊢
    rw [←packet,←packet,←packet,←packet,h]
    apply List.Lex.cons
    generalize packet A (children A y) = L
    induction L with
    | nil => exact l
    | cons _ _ ih => exact .cons ih

def Sorted (A : Table) := ∀ ⦃x y m⦄, 2 ≤ m → OY.Direct A m x → OY.Direct A m y →
  endpoint A x = y → ∃ strict, Compare A [y] [x] strict

theorem packet_order (s : Anchors A) (o : A.Ordered) (h : Plain A) (a : Sorted A) : TreeOrder A := by
  have b := h.bare s o
  apply bare_order s o b
  intro x y m l p q e
  obtain ⟨w,u⟩ := a l p q e
  have t := compare s o b (m:=m) (n:=m) ⟨l,by simpa using q⟩ ⟨l,by simpa using p⟩ u
  simp only [packet,List.flatMap_singleton] at t
  cases w
  · exact le_of_eq t
  exact le_of_lt t
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree

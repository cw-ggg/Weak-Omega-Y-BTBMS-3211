import R5ZFeeMixedBill
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m : ℕ} {h g : Addr}

variable {F : Rule} {σ : Atlas}

def Register (F : Rule) (σ : Atlas) (A : Table) := ∀ ⦃i⦄, 2 < i → i < A.n → BilledAt F σ A i

theorem rises (s : Anchors A) (o : A.Ordered) (r : Register F σ A) (z : 2 < x)
    (e : col A x = col A (x+d)) (b : A.BelowCol (x+d) (i+d)) (h : A.Over x d i) :
    tape A (leaf σ A) x < tape A (leaf σ A) (x+d) := by
  have l := h.bound_end
  have a := h.start
  have y := ((block o (over_root h).2).span _).mp b
  have c (k : ℕ) (u : 2 < k) (v : k+d < A.n) :=
    ((r u (by omega : k < A.n)).encoded s o).order ((r (by omega) v).encoded s o)
  obtain ⟨p,t⟩ := over_stamp s o z e h (r (by omega) (by omega)).1 (r (by omega) l).1
  have m (x : ℕ) : (tape A (leaf σ A) x).length = endpoint A x-x := by simp [tape]
  have m0 := m x
  have m1 := m (x+d)
  have j0 (k : ℕ) (u : k < (tape A (leaf σ A) x).length) (v : x+k < i) :
      (tape A (leaf σ A) x)[k] = (tape A (leaf σ A) (x+d))[k]'(by omega) := by
    rw [tape_at,tape_at,show x+d+k=x+k+d by omega]
    exact (c _ (by omega) (by omega)).2.mp (p _ (by omega) v)
  rw [List.lt_iff_exists]
  by_cases u : i < endpoint A x
  · refine .inr ⟨i-x,by omega,by omega,fun k h => j0 k (by omega) (by omega),?_⟩
    rw [tape_at,tape_at,show x+(i-x)=i by omega,show x+d+(i-x)=i+d by omega]
    exact (c _ (by omega) l).1.mp t
  refine .inl ⟨?_,by omega⟩
  apply List.ext_getElem (by rw [List.length_take];omega)
  intro k t _
  rw [List.getElem_take];exact j0 k t (by omega)

theorem tree_order (s : Anchors A) (o : A.Ordered) (r : Register F σ A) (k : Siblings A (leaf σ A)) :
    TreeOrder A := by
  obtain ⟨w,rfl⟩ := o.represent
  by_contra c
  obtain ⟨x,d,i,p,u,e,b,h⟩ := adjacent c
  have l := (over_root h).2
  have m := h.width
  have z := (r (by omega) l).1
  rw [← show col (code w) (x+d) publicRow 2 = (code w) publicRow 2 (x+d) from rfl,←e] at z
  have a : (code w) publicRow 2 x := z
  obtain ⟨r0,y,t⟩ := parts s o a
  have f := ground_direct (names s o a t).1
  have g : Direct (code w) r0 (x+d) := ground_direct (by rw [←e];exact (names s o a t).1)
  exact (k (f.2 ⟨_,a⟩) f g u).not_gt (rises s o r (Table.lt a) e b h)

variable {X Y : List ℕ} {strict : Bool}
def forest (A : Table) (L : List ℕ) := L.flatMap (tape A (leaf original A))

theorem forest_eq (r : Partition A q y x X) :
    forest A X = (List.range' x (y-x)).map (leaf original A) := by
  induction r with
  | nil => simp [forest]
  | @cons i j L d w k ih =>
    have a := w.nonempty
    have b := k.bound
    rw [forest,List.flatMap_cons,←forest,ih,tape,end_at w,← List.map_append,
      show y-i=j-i+(y-j) by omega,←List.range'_append,one_mul,Nat.add_sub_of_le a.le]

theorem open_tree (o : A.Ordered) (b : i < A.n) :
    tape A (leaf original A) i = leaf original A i :: forest A (children A i) := by
  have p := block o b
  have u := p.nonempty
  rw [children,forest_eq (partition o p),tape,show endpoint A i-i=endpoint A i-(i+1)+1 by omega,
    List.range'_succ,List.map_cons]


theorem deeper (o : A.Ordered) (r : Group A m (i::X)) (t : Group A n (x::Y))
    (w : depth A m = depth A n) {a c : Leaf} {W : List Leaf}
    (e : forest A X = a::W) (h : c ∈ forest A (children A x)) : a < c := by
  have first : ∃ j, OY.Direct A m j ∧ a = leaf original A j := by
    cases X with
    | nil => contradiction
    | cons j X =>
      rw [forest,List.flatMap_cons,open_tree o r.rest.first.2,List.cons_append] at e
      exact ⟨j,r.rest.2 _ List.mem_cons_self,(List.cons.inj e).1.symm⟩
  obtain ⟨j,d,rfl⟩ := first
  rw [children,forest_eq (partition o (block o t.first.2))] at h
  obtain ⟨u,y,rfl⟩ := List.mem_map.mp h
  have k := List.mem_range'_1.mp y
  have v := block o t.first.2
  have h0 := depth_lt ((v.span u).mpr (by omega))
  rw [depth_succ (t.2 _ List.mem_cons_self),← w,← depth_succ d] at h0
  exact Prod.Lex.left _ _ h0
theorem extend_lt {U V L R : List Leaf} (k : U < V)
    (b : ∀ a W, L = a::W → ∀ c ∈ V, a < c) : U ++ L < V ++ R := by
  induction k with
  | nil =>
    cases L with
    | nil => exact .nil
    | cons a W => exact .rel (b a W rfl _ List.mem_cons_self)
  | rel t => exact .rel t
  | cons _ ih => exact .cons (ih (fun a W e c t => b a W e c (List.mem_cons_of_mem _ t)))

theorem compare (o : A.Ordered) (r : Group A m X) (t : Group A n Y) (w : depth A m = depth A n)
    (h : Compare A X Y strict) : if strict then forest A X < forest A Y else forest A X = forest A Y := by
  induction h generalizing m n with
  | empty => rfl
  | shorter =>
    simp only [if_true,forest,List.flatMap_cons,open_tree o t.first.2,List.cons_append,List.flatMap_nil]
    exact .nil
  | charge l =>
    simp only [if_true,forest,List.flatMap_cons,open_tree o t.first.2,open_tree o r.first.2,List.cons_append]
    apply List.Lex.rel
    exact Prod.Lex.lt_iff.mpr (.inr ⟨by
      simp only [leaf,ofLex_toLex,depth_succ (r.2 _ List.mem_cons_self),depth_succ (t.2 _ List.mem_cons_self),w],l⟩)
  | @high x y X Y e _ ih =>
    have a : depth A x = depth A y := by
      rw [depth_succ (r.2 _ List.mem_cons_self),depth_succ (t.2 _ List.mem_cons_self),w]
    have f : leaf original A x = leaf original A y := by unfold leaf;rw [a];unfold headAt at e;rw [e]
    have k := ih (group r.first.1) (group t.first.1) a
    simp only [if_true] at k ⊢
    rw [forest,forest,List.flatMap_cons,List.flatMap_cons,open_tree o r.first.2,open_tree o t.first.2,
      List.cons_append,List.cons_append,f]
    exact .cons (extend_lt k fun _ _ a _ u => deeper o r t w a u)
  | @next x y X Y k e _ _ ih it =>
    have a : depth A x = depth A y := by
      rw [depth_succ (r.2 _ List.mem_cons_self),depth_succ (t.2 _ List.mem_cons_self),w]
    have f : leaf original A x = leaf original A y := by unfold leaf;rw [a];unfold headAt at e;rw [e]
    have h := ih (group r.first.1) (group t.first.1) a
    have l := it r.rest t.rest w
    simp only [Bool.false_eq_true,if_false] at h
    simp only [forest,List.flatMap_cons,open_tree o r.first.2,open_tree o t.first.2,List.cons_append,f]
    cases k
    · simp only [Bool.false_eq_true,if_false] at l ⊢
      rw [←forest,←forest,←forest,←forest,l,h]
    simp only [if_true] at l ⊢
    rw [←forest,←forest,←forest,←forest,h]
    apply List.Lex.cons
    generalize forest A (children A y) = L
    induction L with
    | nil => exact l
    | cons _ _ ih => exact .cons ih

theorem sorted (s : Anchors A) (o : A.Ordered) (h : Register F original A) (a : Sorted A) : TreeOrder A := by
  apply tree_order s o h
  intro x y m l p q e
  obtain ⟨w,u⟩ := a l p q e
  have t := compare o (m:=m) (n:=m) ⟨l,by simpa using q⟩ ⟨l,by simpa using p⟩ rfl u
  simp only [forest,List.flatMap_singleton] at t
  cases w
  · exact le_of_eq t
  exact le_of_lt t

theorem flat_sorted (s : Anchors A) (o : A.Ordered) (h : Active.Flat A A.n)
    (p : ∀ ⦃i⦄, 2 < i → i < A.n → A publicRow 2 i) (a : Sorted A) : TreeOrder A :=
  sorted (F:=fun _ _ => units) s o (fun ⦃_⦄ l b => flat s o (p l b) h b original) a

theorem review_sorted {w : Expr} (head : w.val.take 3 = [1,2,4]) (f : FirstFrom (code w) 2 q d j)
    (top : SlotMax (code w) (q+d) q g) (fee : secondRow < g) (p : publicAt (code w) q)
    (h : Register F original (code w)) (a : Sorted (code w)) : Review w q d j g :=
  review head f top fee p (scan_iff.mpr (sorted (relative head) (code_order _) h a))
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed

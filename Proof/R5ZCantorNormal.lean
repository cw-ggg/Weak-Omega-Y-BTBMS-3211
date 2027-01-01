import R5ZCantorOrder
/-! Expr::normal. The stack is stored newest first. Equal exponents survive. -/
set_option autoImplicit false
namespace R5Z.Cantor
open Ordinal hiding zero
open scoped Ordinal
variable {α : Type} {r : α → Ordinal.{0}} {lt : α → α → Bool}

def push (lt : α → α → Bool) (acc : List (Sized α)) (e : Sized α) :=
  e :: acc.dropWhile (fun x => before lt x e)

def normalize (lt : α → α → Bool) (terms : List (Sized α)) :=
  Sized.collect (terms.foldl (push lt) []).reverse

noncomputable def sum (r : α → Ordinal.{0}) (ts : List (Sized α)) :=
  (ts.map (fun e => ω ^ val r e.term)).sum

structure Stack (r : α → Ordinal.{0}) (xs : List (Sized α)) : Prop where
  legal : ∀ a ∈ xs, Normal r a.term
  asc : xs.Pairwise (fun a b => val r a.term ≤ val r b.term)

variable {acc : List (Sized α)} {e : Sized α}

theorem stack_val (r : α → Ordinal.{0}) (a : Sized α) (v : List (Sized α)) :
    sum r (a :: v).reverse = sum r v.reverse + ω ^ val r a.term := by
  simp [sum,List.reverse_cons]

theorem keep (l : Accurate r lt) (p : Stack r acc) (h : Normal r e.term) :
    Stack r (push lt acc e) ∧
    sum r (push lt acc e).reverse = sum r acc.reverse + ω ^ val r e.term := by
  induction acc with
  | nil => exact ⟨⟨by simpa [push] using h,by simp [push]⟩,stack_val _ _ []⟩
  | cons a v ih =>
    have c := p.legal _ List.mem_cons_self
    obtain ⟨ordered,pv⟩ := List.pairwise_cons.mp p.asc
    by_cases z : before lt a e = true
    · have old : Stack r v := ⟨fun b m => p.legal _ (List.mem_cons_of_mem _ m),pv⟩
      obtain ⟨u,y⟩ := ih old
      have eq := add_omega0_opow ((opow_lt_opow_iff_right one_lt_omega0).mpr ((before_iff l c h).mp z))
      have k : push lt (a::v) e = push lt v e := by rw [push,List.dropWhile_cons_of_pos (p := fun x => before lt x e) (a:=a) z];rfl
      rw [k,y,stack_val,add_assoc,eq]
      exact ⟨u,rfl⟩
    · have k : push lt (a::v) e = e :: a :: v := by rw [push,List.dropWhile_cons_of_neg (p := fun x => before lt x e) (a:=a) z]
      rw [k]
      have le := le_of_not_gt (mt (before_iff l c h).mpr z)
      refine ⟨⟨?_,List.pairwise_cons.mpr ⟨?_,p.asc⟩⟩,stack_val _ _ _⟩
      · intro b m
        rcases List.mem_cons.mp m with rfl|q
        · exact h
        exact p.legal _ q
      intro b m
      rcases List.mem_cons.mp m with rfl|q
      · exact le
      exact le.trans (ordered b q)

theorem scan (l : Accurate r lt) (p : Stack r acc) (ts : List (Sized α))
    (h : ∀ t ∈ ts, Normal r t.term) :
    Stack r (ts.foldl (push lt) acc) ∧
    sum r (ts.foldl (push lt) acc).reverse = sum r acc.reverse + sum r ts := by
  induction ts generalizing acc with
  | nil => exact ⟨p,(add_zero _).symm⟩
  | cons t ts ih =>
    obtain ⟨u,e⟩ := keep l p (h _ List.mem_cons_self)
    obtain ⟨k,q⟩ := ih u (fun x m => h _ (List.mem_cons_of_mem _ m))
    rw [List.foldl_cons,q,e,add_assoc]
    exact ⟨k,rfl⟩

theorem normalize_spec (l : Accurate r lt) (ts : List (Sized α)) (h : ∀ t ∈ ts, Normal r t.term) :
    Normal r (normalize lt ts).term ∧ val r (normalize lt ts).term = sum r ts := by
  obtain ⟨g,k⟩ := scan l (acc:=[]) ⟨by simp,by simp⟩ ts h
  have hv := g.legal
  have ho := g.asc
  unfold normalize
  rw [Sized.form]
  obtain ⟨q,z⟩ := normal_number (r:=r) ((ts.foldl (push lt) []).reverse.map Sized.term)
    (List.forall_mem_map.mpr fun x m => hv x (List.mem_reverse.mp m))
    (List.pairwise_map.mpr (List.pairwise_reverse.mpr ho))
  change sum r (ts.foldl (push lt) []).reverse = 0 + sum r ts at k
  rw [zero_add] at k
  rw [List.map_map] at z
  exact ⟨q,z.trans k⟩

end R5Z.Cantor

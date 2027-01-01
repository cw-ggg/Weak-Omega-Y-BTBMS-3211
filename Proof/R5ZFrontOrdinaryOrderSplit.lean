import R5ZFrontOrdinaryOrderRow
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZFrontOrdinaryOrder
open BTBMS R5Z.Phys
open R5Z.PhysBT (Stack forest)
open R5ZStableInflate (BTree Charges)
open R5ZStableScanY (grade charged)
open R5ZTipOrder (Same First ordinary trees charges forestLT lex_cons)
open R5ZSelfPacketBT (Reads high lower)

/-- 续段只在首项参加跨界比较。 -/
theorem splitLex {α : Type} {r : α → α → Prop} {h k l m : List α}
    (a : ∀ x ∈ h, ∀ y t, m = y::t → ¬r x y ∧ x ≠ y)
    (b : ∀ y ∈ k, ∀ x t, l = x::t → r x y ∧ x ≠ y) :
    (List.Lex r (h ++ l) (k ++ m) ↔ First (List.Lex r) (List.Lex r) h k l m) ∧
    (h ++ l = k ++ m ↔ h = k ∧ l = m) := by
  induction h generalizing k with
  | nil =>
    cases k with
    | nil => simp [First]
    | cons y k =>
      cases l with
      | nil => simp [First]
      | cons x t =>
        obtain ⟨w,e⟩ := b y (.head _) x t rfl
        simp [lex_cons,First,w,e]
  | cons x h ih =>
    cases k with
    | nil =>
      cases m with
      | nil => simp [First]
      | cons y t =>
        obtain ⟨w,e⟩ := a x (.head _) y t rfl
        simp [lex_cons,First,w,e]
    | cons y k =>
      obtain ⟨w,e⟩ := ih (k:=k) (fun _ z => a _ (.tail _ z)) (fun _ z => b _ (.tail _ z))
      simp only [List.cons_append,lex_cons,List.cons.injEq,First] at *
      rw [w,e];tauto

variable {u z i j : ℕ} {path : List ℕ} {R T A B : Stack} {h k l m : List BTree} {r s : Charges}

theorem tree_high {x y : BTree} (e : grade x < grade y) :
    trees ordinary x y ∧ ¬trees ordinary y x ∧ x ≠ y := by
  obtain ⟨v,w⟩ := x;obtain ⟨a,b⟩ := y
  change v.k < a.k at e
  simp [R5ZTipOrder.tree_eq,R5ZTipOrder.tip_eq,First,e,e.not_gt,e.ne',e.ne,
    show v ≠ a from fun h => e.ne (h ▸ rfl),show a ≠ v from fun h => e.ne (h ▸ rfl)]

theorem splitTree (a : lower i h) (b : lower i k) :
    (forestLT ordinary h k ↔ First (forestLT ordinary) (forestLT ordinary)
      (h.takeWhile (high i)) (k.takeWhile (high i)) (h.dropWhile (high i)) (k.dropWhile (high i))) ∧
    (h = k ↔ h.takeWhile (high i) = k.takeWhile (high i) ∧
      h.dropWhile (high i) = k.dropWhile (high i)) := by
  have step {v w : List BTree} (g : lower i w) {x y t} (p : x ∈ v.takeWhile (high i))
      (e : w.dropWhile (high i) = y::t) : grade y < grade x := by
    have q := of_decide_eq_true (List.all_eq_true.mp (List.all_takeWhile (p:=high i)) x p)
    have f := List.all_eq_true.mp g y (by rw [e];exact .head _)
    simp [high] at f
    exact lt_of_le_of_lt f q
  have f := splitLex (r:=trees ordinary) (h:=h.takeWhile (high i)) (k:=k.takeWhile (high i))
    (l:=h.dropWhile (high i)) (m:=k.dropWhile (high i))
    (fun _ p _ _ e => let u := tree_high (step b p e); ⟨u.2.1,u.2.2.symm⟩)
    (fun _ p _ _ e => let u := tree_high (step a p e); ⟨u.1,u.2.2⟩)
  rw [List.takeWhile_append_dropWhile,List.takeWhile_append_dropWhile] at f;exact f

theorem charged_lt (a : lower i h) (b : lower j k) :
    trees ordinary (charged i r (.mk h Tree.empty)) (charged j s (.mk k Tree.empty)) ↔
      i < j ∨ i = j ∧ First (charges ordinary) (forestLT ordinary) r s h k := by
  by_cases e : i = j
  · subst j
    obtain ⟨x,y⟩ := splitTree a b
    delta charges
    simp only [charged,R5ZTipOrder.tree_eq,R5ZTipOrder.tip_eq,R5ZTipOrder.packet_eq,
      R5ZTipOrder.tie,R5ZTipStruct.Tip.k,R5ZTipStruct.Tip.odd.injEq,First,lt_self_iff_false,true_and,
      false_or,and_false,or_false,forestLT] at *
    rw [x];tauto
  simp [charged,R5ZTipOrder.tree_eq,R5ZTipOrder.tip_eq,R5ZTipStruct.Tip.k,First,e]

theorem charged_eq : charged i r (.mk h Tree.empty) = charged j s (.mk k Tree.empty) ↔
    i = j ∧ r = s ∧ h = k := by
  constructor
  · intro e
    simp only [charged,R5ZTipStruct.Tree.mk.injEq,R5ZTipStruct.Tip.odd.injEq,
      R5ZTipStruct.Packet.mk.injEq] at e
    obtain ⟨⟨rfl,rfl,x⟩,y,_⟩ := e
    refine ⟨rfl,rfl,?_⟩
    have g := congrArg₂ (· ++ ·) x y
    rw [List.takeWhile_append_dropWhile,List.takeWhile_append_dropWhile] at g;exact g
  rintro ⟨rfl,rfl,rfl⟩;rfl

open R5Z.PhysBT (below body)

theorem exit {c : Column} {x : List (Token Forest)} {t : List (List (Token Forest))}
    (lt : u < z) (m : below z c) (r : Reads i u path R h) (e : board R = x::t) :
    x < tokens c := by
  obtain (_|⟨⟨p,g⟩,c⟩) := c
  · contradiction
  have l : u < p := by simp [below] at m;omega
  cases r with
  | nil => contradiction
  | node pad =>
    rw [board,List.map_cons,List.cons.injEq] at e
    rw [←e.1]
    cases pad <;> exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl l))

theorem body_sep {W : Stack} {x : List (Token Forest)} {t : List (List (Token Forest))}
    {y : List (Token Forest)} (lt : u < z) (b : B = (body z W).cols) (m : y ∈ board B)
    (r : Reads i u path R h) (e : board R = x::t) : x < y := by
  obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
  rw [b] at k
  exact exit lt (List.all_eq_true.mp (List.all_takeWhile (p:=below z)) c k) r e

theorem splitBody {W V : Stack} (lt : u < z) (a : A = (body z W).cols) (b : B = (body z V).cols)
    (p : Reads i u path R h) (q : Reads j u path T k) :
    board (A ++ R) < board (B ++ T) ↔ First (· < ·) (· < ·) (board A) (board B) (board R) (board T) := by
  simp only [board,List.map_append]
  exact (splitLex (r:=(· < ·)) (h:=board A) (k:=board B) (l:=board R) (m:=board T)
    (fun _ i _ _ e => let g := body_sep lt a i q e;⟨g.not_gt,g.ne'⟩)
    (fun _ i _ _ e => let g := body_sep lt b i p e;⟨g,g.ne⟩)).1
end R5ZFrontOrdinaryOrder

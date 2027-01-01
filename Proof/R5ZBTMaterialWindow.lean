import R5ZBTMaterialProper

/-! 以末笔帽和普通平移夹住尾表，允许旧零落在任意深度。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

open R5ZPaste (node_cols)
variable {i j p : ℕ} {a : Column} {x y : Cut} {E F d : Forest} {bs cs ds : List Column}

abbrev upCol := Tree.mapCol Nat.succ

def Window (F : Forest) := ∃ V, F = Tree.map Nat.succ V ∨ capBT V ≤ F ∧ F < Tree.map Nat.succ V

def Band (a : Column) := ∃ b, a = upCol b ∨ tokens (capCol capBT b) ≤ tokens a ∧ tokens a < tokens (upCol b)

theorem cons_more {α : Type} [LinearOrder α] {a b : α} {v : List α} (h : a ≤ b) : [a] ≤ b :: v := by
  rcases h.eq_or_lt with rfl|h
  · exact List.cons_le_cons _ (le_of_not_gt (List.not_lt_nil _))
  exact le_of_lt (List.Lex.rel h)

theorem slot_window (a : Column) (h : High 1 a) (g : ∀ e ∈ a, Window e.2) :
    (∃ b, a = upCol b) ∨ ∃ (b : Column) (p : ℕ) (V E : Forest) (t : Column),
      a = upCol b ++ (p+1,E)::t ∧ capBT V ≤ E ∧ E < Tree.map Nat.succ V := by
  induction a with
  | nil => exact .inl ⟨[],rfl⟩
  | cons e a ih =>
    obtain ⟨p,F⟩ := e
    have l : 1 ≤ p := h _ (.head _)
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    obtain ⟨V,k⟩ := g _ (.head _)
    change F = Tree.map Nat.succ V ∨ capBT V ≤ F ∧ F < Tree.map Nat.succ V at k
    rcases k with rfl|k
    · rcases ih (fun _ m => h _ (.tail _ m)) (fun _ m => g _ (.tail _ m)) with ⟨b,rfl⟩|⟨b,r,W,G,t,z,l⟩
      · exact .inl ⟨(q,V)::b,rfl⟩
      exact .inr ⟨(q,V)::b,_,_,_,_,by rw [z];rfl,l⟩
    exact .inr ⟨[],_,_,_,_,rfl,k⟩

theorem prefix_le {α : Type} [LinearOrder α] (s : List α) {x y : List α} (h : x ≤ y) : s ++ x ≤ s ++ y := by
  rcases h.eq_or_lt with rfl|l
  · exact le_rfl
  exact le_of_lt (List.Lex.append_left _ l s)

theorem band (h : Good a) (g : ∀ e ∈ a, Window e.2) : Band a := by
  rcases h with h|⟨p,k,rfl⟩
  · rcases slot_window a h g with ⟨b,e⟩|⟨b,r,V,E,t,rfl,l,u⟩
    · exact ⟨b,.inl e⟩
    refine ⟨b ++ [(r,V)],.inr ?_⟩
    rw [cap_col,upCol,ker_mapCol_append,tokens_append,tokens_append,tokens_append]
    constructor
    · apply le_of_not_gt;intro j
      have eq : tip capBT b (r,V) = (r+1,capBT V) := by
        rw [tip,if_neg];intro m
        have v : V = Tree.empty := (Prod.mk.inj m.2).2;rw [v,cap_empty] at l
        rw [v,show Tree.map Nat.succ Tree.empty = Tree.empty from rfl] at u;exact u.not_ge l
      rw [eq] at j
      have y : tokens [(r+1,capBT V)] ≤ tokens ((r+1,E)::t) := cons_more (Prod.Lex.le_iff.mpr (.inr ⟨rfl,l⟩))
      exact (prefix_le _ y).not_gt j
    have stepLt : tokens ((r+1,E)::t) < tokens (Tree.mapCol Nat.succ [(r,V)]) :=
      List.Lex.rel (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,u⟩))
    exact List.Lex.append_left _ stepLt _
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  refine ⟨pair p,.inr ⟨?_,?_⟩⟩
  · rw [show capCol capBT (pair p) = pair (p+1) from keep_last _]
  exact List.Lex.cons (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (Nat.zero_lt_succ _))))

theorem cap_cons (c : Column) (cs : List Column) (n : cs ≠ []) :
    capBT (.node (c::cs)) = .node (upCol c :: (capBT (.node cs)).cols) := by
  rw [cap_eq,R5ZFan.step,Tree.cols,finish_cons _ _ _ _ n,cap_eq];rfl

theorem shelf (h : ∀ a ∈ cs, Band a) : Window (.node cs) := by
  induction cs with
  | nil => exact ⟨Tree.empty,.inl rfl⟩
  | cons c cs ih =>
    obtain ⟨b,rfl|⟨l,u⟩⟩ := h c (.head _)
    · obtain ⟨⟨ds⟩,v⟩ := ih (List.forall_mem_cons.mp h).2
      refine ⟨.node (b::ds),?_⟩
      rcases v with e|⟨l,u⟩
      · left;rw [Tree.map,Tree.node.injEq] at e;rw [e];rfl
      have ne : ds ≠ [] := by
        intro e;subst ds;rw [Tree.map,board_lt] at u;exact List.not_lt_nil _ u
      right;rw [cap_cons _ _ ne,board_le,Tree.map,Tree.mapCols,board_lt]
      rw [← node_cols (capBT _),board_le] at l
      rw [Tree.map,board_lt] at u
      exact ⟨List.cons_le_cons _ l,List.Lex.cons u⟩
    refine ⟨.node [b],.inr ?_⟩
    rw [show capBT (.node [b]) = .node [capCol capBT b] from cap_snoc [] b,board_le,Tree.map,board_lt]
    exact ⟨cons_more l,List.Lex.rel u⟩

theorem Proper.window (t : Proper F) : Window F := by
  induction F using (measure mu).wf.induction with
  | h F ih =>
    obtain ⟨cs⟩ := F
    apply shelf;intro a h
    apply band (t.outer h);intro e m
    obtain ⟨bs,ds,k⟩ := List.append_of_mem h
    exact ih _ (mu_sub (F:=.node cs) (bs:=bs) k m) (t.inner h m)

theorem Proper.lower (t : Proper F) : capBT (removeBase 1 F) ≤ F := by
  obtain ⟨V,rfl|⟨l,u⟩⟩ := t.window
  · rw [← shift_succ,remove_shift,shift_succ];exact cap_le _
  rw [← shift_succ] at u
  exact (cap_strict.monotone (remove_le.mpr u.le)).trans l

theorem Proper.sandwich (t : Proper F) :
    capBT (removeBase 1 F) ≤ F ∧ F ≤ Tree.map Nat.succ (removeBase 1 F) :=
  ⟨t.lower,by rw [← shift_succ];exact remove_le.mp le_rfl⟩

theorem lifted (p : DoubleBlock d) (h : Admission x y d) : lift (primary d) ≤ d := by
  obtain ⟨cs,e⟩ := p.start
  have t := (proper_tail p h).lower
  rw [← node_cols (capBT _),board_le,e,List.tail_cons] at t
  rw [lift,primary,material,rooted,Tree.cols,List.tail_cons,node_cols,← node_cols d,e,Tree.cols,List.tail_cons,board_le]
  exact List.cons_le_cons _ t
end R5ZBTMaterial

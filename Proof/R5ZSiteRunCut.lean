import R5ZSiteRunTree

/-! 由单字母上界读出正规式的精确判据。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSiteRun
open R5Z.Cantor R5Z.Cantor.Queries
open Weak (Word)
open BTBMS (Forest)

section
variable {α β : Type} [LinearOrder α] {q : Queries α} {N : Names α} {S P : α → Prop}
  {read : List α → α} {C : Codec α} {D : Codec β} {g : BlockMap α β} {load : List β → β}

theorem limit {z m : α} (a : q.Alphabet N S read) (s : SupplyCut S P)
    (c : C.Correct N) (e : Fixed N z) (w : q.blocks z = [m])
    (k : ∀ {d}, S d → (P d ↔ d < m)) (x : N.point) :
    Restricted q C P (N.raw x) ↔ N.rank x < N.score z := by
  rw [restricted_iff a s c]
  constructor
  · intro h
    apply lt_of_not_ge;intro l
    have r := h _ e l
    rw [w] at r
    exact lt_irrefl m ((k (s.sub _ (r _ (.head _)))).mp (r _ (.head _)))
  intro l y f u d i
  have t := (a.lt _ _ f e).mp (u.trans_lt l)
  rw [w] at t
  have h := a.valid f
  apply (k (h.2.1 _ i)).mpr
  generalize q.blocks y = ds at t i h
  cases ds with
  | nil => contradiction
  | cons v vs =>
    have b := (List.cons_lt_cons_iff.mp t).resolve_right (fun p => List.not_lt_nil _ p.2)
    rcases List.mem_cons.mp i with rfl|j
    · exact b
    exact lt_of_le_of_lt ((List.pairwise_cons.mp h.2.2.1).1 _ j) b

theorem necessary (a : q.Alphabet N S read) (c : C.Correct N)
    (onlyIf : ∀ {d f t}, S d → q.applyBlock g f d = some t → P d)
    {x : N.point} {u : β} (e : q.value C D g load (N.raw x) = some u) : Restricted q C P (N.raw x) := by
  obtain ⟨_,k,_⟩ := Option.map_eq_some_iff.mp e
  intro z i d m
  obtain ⟨_,r⟩ := accepts.mp ⟨_,k⟩ z i
  have n := (supported (c.read x).1 _ i).1
  rw [a.step.equation _ _ n] at r
  obtain ⟨_,w,_⟩ := Option.map_eq_some_iff.mp r
  obtain ⟨_,_,j⟩ := Table.memberLeft (Table.map_iff.mp w) m
  exact onlyIf ((a.valid n).2.1 _ m) j
end

theorem fixed_endB : Fixed B endB := R5ZSiteTwo.right_fixed edge edge_fixed

theorem equal_end : B.score endB = bound := by
  obtain ⟨s,t,i,j,k⟩ := edge
  rw [bound,← i,← j,y_score,b_score,k]

theorem cut_raw (s : Y.point) : Restricted weak Codec.words SY (Y.raw s) ↔ Y.rank s < bound :=
  limit words ycut Codec.words_ok edge_fixed edge_blocks cut_letter s

theorem cut_rawB (t : B.point) : Restricted ordinary Codec.forests SB (B.raw t) ↔ B.rank t < bound := by
  rw [← equal_end];exact limit forests bcut Codec.forests_ok fixed_endB edge_blocksB cut_letterB t

theorem left (s : Y.point) : Restricted weak Codec.words SY (Y.raw s) ↔ Y.raw s < endY := by
  obtain ⟨a,e,_⟩ := Y.fixed edge_fixed
  rw [cut_raw,bound,← e,Y.read,Named.words_order]

theorem right (t : B.point) : Restricted ordinary Codec.forests SB (B.raw t) ↔ B.raw t < endB := by
  obtain ⟨a,e,_⟩ := B.fixed fixed_endB
  rw [cut_rawB,← equal_end,← e,B.read,Named.forests_order]

theorem requiresY {s : Y.point} {v : Forest} (h : towardBT out (Y.raw s) = some v) :
    Restricted weak Codec.words SY (Y.raw s) :=
  necessary (D:=Codec.forests) (load:=R5ZSupportBT.joinLetters) (g:=out) words Codec.words_ok
    (fun a e => R5ZSiteRun.onlyY a e) h

theorem requiresB {t : B.point} {v : Word} (h : towardY rev (B.raw t) = some v) :
    Restricted ordinary Codec.forests SB (B.raw t) :=
  necessary (D:=Codec.words) (load:=R5Z.YRestore.restoreY) (g:=rev) forests Codec.forests_ok
    (fun a e => R5ZSiteRun.onlyB a e) h
end R5ZSiteRun

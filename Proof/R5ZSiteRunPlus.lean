import R5ZSiteRunNext

/-! 扩展初段的开端点。 -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 30000
namespace R5ZSiteRun.Plus
open R5ZSiteTwo (col11)
open R5Z.Cantor R5Z.Cantor.Queries
open Weak (Word)
open BTBMS (Forest)
open R5ZFan (doubleRoot)

def endY : Word := [1,2,4,7,8,7]
def endB : Forest := .node [[],doubleRoot,col11,[(2,.empty)],col11]
noncomputable def bound := Y.score endY

open R5Z.Short TBMSY TBMSY.BTBMS R4Validity in
theorem edge : R5Translator.EqualRank endY endB := by
  let s : ZeroY.Expr := ⟨[1,2,4,7,8,7],by simp [ZeroY.Legal]⟩
  have k : R5Translator.Succeeds R5Z.Compare.reference (s.values,endB) := by
    apply routed (s:=s) (k:=10)
    · simp only [Digits.inside,show s.values.length = 6 by rfl,Digits.walkTo,R5Z.Short.top_eq]
      unfold s
      decide +kernel
    · simp only [s,endB,doubleRoot,R5ZFan.lowRoot,col11,List.cons_append,List.nil_append,
        enc_node,List.map_cons,List.map_nil,col,cell,enc_empty]
      decide +kernel
  exact k.2.2

theorem edge_fixed : Fixed Y endY := by
  obtain ⟨s,t,j,k,e⟩ := edge
  have v : R5ZFan.leaf t.val.val := by
    rw [k,R5ZFan.leaf,R5ZFan.Strong,R5Global.Level.RawClean,endB,R4Validity.enc_node]
    simp only [R4Validity.col,List.map_cons,List.map_nil]
    decide +kernel
  have idx : Y.score endY = R5TriProbe.R t := by rw [← j,y_score];exact e
  rw [Fixed,idx];exact (R5ZFan.leaf_iff t).mp v

theorem edge_blocks : weak.blocks endY = [[4,7,8,7]] := by
  change R5Z.LetterRun.entry [1,2,4,7,8,7] = _
  rw [R5Z.LetterRun.entry,R5Z.StrongRun.strong,if_pos (.inl (by simp))];rfl

open R5ZFan (Strong)
open R5ZRaisedBT (Raised Charged Paired)
open R5ZZoneBTRun (lifted plain)

def stopY : Word := [4,7,8,7]
def stopB : Forest := .node [doubleRoot,col11,[(2,.empty)],col11]

theorem fixedB : Fixed B endB := R5ZSiteTwo.right_fixed edge edge_fixed
theorem blocksB : ordinary.blocks endB = [stopB] := by rfl

theorem supplied : R5ZSupportBT.Supplied stopB := by
  have v := (forests.valid fixedB).2.1
  rw [blocksB] at v;exact v _ (.head _)

theorem native : R5ZYFirst.Native stopY := by
  have v := (words.valid edge_fixed).2.1
  rw [edge_blocks] at v;exact v _ (.head _)

theorem raisedStop {w : R5ZRaisedBT.Book} (q : Named.BookOrder Codec.forests B w) :
    Raised w stopB (R5ZFan.double Seven.startB) := by
  have t : Paired (Charged w) (lifted stopB).2 [R5ZFan.rootBT] := .cons ⟨price_one w,⟨[],rfl⟩⟩ .nil
  obtain ⟨u,g,r⟩ := R5ZRaisedBT.mount q supplied t
  obtain rfl : u = R5ZFan.double Seven.startB := Option.some.inj g.symm
  exact r

theorem gap {u : Forest} (p : ∃ x : R5WReselectReview.Cut, u = x.val.val) (s : Strong u)
    (l : Seven.startB < u) : R5ZFan.double Seven.startB ≤ u := by
  obtain ⟨x,rfl⟩ := p
  have ne : x.val.val ≠ R5ZFan.rootBT := (lt_trans (top_lt 0) l).ne'
  obtain ⟨_,a,_,e,_⟩ := Seven.begin_pair
  have v := (R5ZFan.leaf_iff a).mpr (by
    have h := R5ZSiteTwo.right_fixed Seven.begin_pair Seven.begin_fixed
    rw [Fixed,← e,b_score] at h;exact h)
  obtain ⟨t,d,j,_⟩ := R5ZFan.successor v.1
  rw [← e] at l ⊢
  rw [d,← not_lt,← R5TriProbe.compare,j]
  exact (OneY.PairPTO.epsilonAbove_le ((R5TriProbe.compare _ _).mpr l)
    ((R5ZFan.leaf_iff x).mp ⟨s,ne⟩)).not_gt

theorem headsB {h : Forest} (v : R5ZZoneBTRun.RealHead h) : h ≤ nextB ↔ h < stopB := by
  refine ⟨fun k => k.trans_lt (by decide +kernel),fun l => le_of_not_gt (fun k => ?_)⟩
  obtain ⟨u,_,r⟩ := R5ZRaisedBT.raise v.1
  obtain ⟨p,s,_⟩ := R5ZRaiseNativeBT.native r v
  exact (gap p s (((raisedNext r.order).compare r).mp k)).not_gt ((r.compare (raisedStop r.order)).mp l)

theorem headsY {h : Word} (v : R5ZZoneYRun.RealHead h) : h ≤ nextY ↔ h < stopY := by
  refine ⟨fun k => k.trans_lt (by decide),fun l => le_of_not_gt (fun k => ?_)⟩
  obtain ⟨t,rfl,a⟩ := v.2
  change [4,7,8] < 4 :: t at k
  change 4 :: t < [4,7,8,7] at l
  cases t with
  | nil => exact (by decide : ¬ ([4,7,8] : Word) < [4]) k
  | cons i t =>
    have k' := List.cons_lt_cons_iff.mp (List.lex_cons_iff.mp k)
    have l' := List.cons_lt_cons_iff.mp (List.lex_cons_iff.mp l)
    obtain ⟨rfl,u⟩ := l'.resolve_left (by have := a i (.head _);omega)
    have w := (k'.resolve_left (lt_irrefl _)).2
    cases t with
    | nil => exact List.not_lt_nil _ w
    | cons j t =>
      obtain ⟨rfl,b⟩ := (List.cons_lt_cons_iff.mp u).resolve_left
        (fun f => w.not_ge (le_of_lt (List.Lex.rel f)))
      cases t with
      | nil => exact lt_irrefl _ w
      | cons x t =>
        have g := a x (.tail _ (.tail _ (.head _)))
        exact List.not_lt_nil _ ((List.cons_lt_cons_iff.mp b).resolve_left (by omega)).2

open Site

theorem cut_letter {d : Word} (v : R5ZYFirst.Native d) : SYplus d ↔ d < stopY :=
  R5ZSiteTwo.tree_cut (P:=fun h => h ≤ nextY) weak_source v native rfl
    (fun _ => List.not_lt_nil _) headsY

theorem cut_letterB {d : Forest} (v : R5ZSupportBT.Supplied d) : SBplus d ↔ d < stopB :=
  R5ZSiteTwo.tree_cut (P:=fun h => h ≤ nextB) ordinary_source v supplied rfl
    (fun _ => BTBMS.Closure.not_lt_empty_E5 _) headsB

theorem left (s : Y.point) : Restricted weak Codec.words SYplus (Y.raw s) ↔ Y.raw s < endY := by
  obtain ⟨a,e,_⟩ := Y.fixed edge_fixed
  rw [limit words plusY Codec.words_ok edge_fixed edge_blocks cut_letter,← e,Y.read,Named.words_order]

theorem right (t : B.point) : Restricted ordinary Codec.forests SBplus (B.raw t) ↔ B.raw t < endB := by
  obtain ⟨a,e,_⟩ := B.fixed fixedB
  rw [limit forests plusB Codec.forests_ok fixedB blocksB cut_letterB,← e,B.read,Named.forests_order]

end R5ZSiteRun.Plus

import R5ZSiteTwoEdge

/-! 两侧按原生实头排序的前三项。普通侧使用接入证明导出的列约束。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZSiteTwo
open R5Z.Cantor R5Z.Cantor.Queries
open Weak (Word)
open BTBMS BTBMS.Scan BTBMS.Closure
open R5ZRenameBT (least)
open R5Z.Phys R5ZBTMaterial
open R5ZFan (doubleRoot)

def HY (h : Word) := R5ZZoneYRun.RealHead h ∧ (h = [4] ∨ h = secondY)
def HB (h : Forest) := R5ZZoneBTRun.RealHead h ∧ (h = least ∨ h = secondB)

theorem realY : HY [4] := ⟨R5ZSiteMin.realY.1,.inl rfl⟩
theorem realB : HB least := ⟨R5ZSiteMin.realB.1,.inl rfl⟩
theorem realY₂ : HY secondY :=
  ⟨⟨R5ZYFirst.native_iff.mp Seven.first_head,[7],rfl,by intro x i; simp at i; omega⟩,.inr rfl⟩

theorem right_fixed {x : Word} {y : Forest} (e : R5Translator.EqualRank x y) (h : Fixed Y x) :
    Fixed B y := by
  obtain ⟨s,t,rfl,rfl,k⟩ := e
  rw [Fixed,y_score,k] at h
  rw [Fixed,b_score];exact h

theorem realB₂ : HB secondB := by
  have v := (forests.valid (right_fixed Seven.edge Seven.edge_fixed)).2.1
  rw [show ordinary.blocks Seven.endB = [secondB] by rfl] at v
  exact ⟨⟨v _ List.mem_cons_self,by decide,by decide⟩,.inr rfl⟩

def third : Forest := .node [doubleRoot,col11,col11]

theorem edge_blocksB : ordinary.blocks endB = [third] := by rfl

theorem thirdB : R5ZZoneBTRun.RealHead third := by
  have v := (forests.valid (right_fixed edge edge_fixed)).2.1
  rw [edge_blocksB] at v
  exact ⟨v _ List.mem_cons_self,by decide,by decide⟩

theorem orderY : [4] < secondY := by decide
theorem orderB : least < secondB := by decide +kernel
theorem nextY : secondY < [4,7,7] := by decide
theorem nextB : secondB < third := by decide +kernel

private theorem col_min {d : Forest} (v : R5ZZoneBTRun.RealHead d)
    (c : Column) (m : c ∈ d.cols.tail) : tokens col11 ≤ tokens c := by
  obtain ⟨p,x,y,h⟩ := R5ZPaste.supplied_iff.mp v.1
  have a := p.2 c m
  have good := (proper_tail p h).outer (a:=c) m
  have low (u : ℕ × Forest) (i : 1 ≤ u.1) : toLex (1,Tree.empty) ≤ toLex u :=
    Prod.Lex.le_iff.mpr (i.eq_or_lt.symm.imp_right fun e => ⟨e,le_of_not_gt (not_lt_empty_E5 _)⟩)
  cases c with
  | nil => contradiction
  | cons u us =>
    rcases (low u (of_decide_eq_true a)).eq_or_lt with e|l
    · obtain rfl := (toLex.injective e).symm
      cases us with
      | nil => exact (v.2.1 m).elim
      | cons w ws =>
        rcases good with g|⟨j,_,q⟩
        · apply List.cons_le_cons
          rcases (low w (g _ (.tail _ (.head _)))).eq_or_lt with f|k
          · obtain rfl := (toLex.injective f).symm
            exact List.cons_le_cons _ (le_of_not_gt (List.not_lt_nil _))
          exact le_of_lt (List.Lex.rel k)
        obtain rfl : j = 1 := (Prod.mk.inj (List.cons.inj q).1).1.symm
        rw [q] at m;exact (v.2.2 m).elim
    exact le_of_lt (List.Lex.rel l)

private theorem first_two {α : Type} [LinearOrder α] {x : α} {xs : List α}
    (v : ∀ a ∈ xs, x ≤ a) (l : xs < [x,x]) : xs = [] ∨ xs = [x] := by
  cases xs with
  | nil => exact .inl rfl
  | cons a xs =>
    obtain ⟨rfl,k⟩ := (List.cons_lt_cons_iff.mp l).resolve_left (v a (.head _)).not_gt
    cases xs with
    | nil => exact .inr rfl
    | cons b xs =>
      have h := (List.cons_lt_cons_iff.mp k).resolve_left (v b (.tail _ (.head _))).not_gt
      exact (List.not_lt_nil _ h.2).elim

theorem headsY {h : Word} (v : R5ZZoneYRun.RealHead h) :
    (h = [4] ∨ h = secondY) ↔ h < [4,7,7] := by
  refine ⟨fun e => e.elim (fun p => p.symm ▸ orderY.trans nextY) (fun p => p.symm ▸ nextY),?_⟩
  obtain ⟨t,rfl,a⟩ := v.2
  intro l
  have k := (List.cons_lt_cons_iff.mp l).resolve_left (lt_irrefl _)
  rcases first_two (x:=7) (xs:=t) (fun _ m => a _ m) k.2 with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

theorem headsB {h : Forest} (v : R5ZZoneBTRun.RealHead h) :
    (h = least ∨ h = secondB) ↔ h < third := by
  refine ⟨fun e => e.elim (fun p => p.symm ▸ orderB.trans nextB) (fun p => p.symm ▸ nextB),?_⟩
  intro l
  have k := (R5ZTreeBT.tails_lt v.1.1 thirdB.1.1).mp l
  have a : ∀ y ∈ board h.cols.tail, tokens col11 ≤ y := by
    intro y m
    obtain ⟨c,i,rfl⟩ := List.mem_map.mp m
    exact col_min v c i
  obtain ⟨cs,e⟩ := v.1.1.start
  rw [← R5ZPaste.node_cols h,e]
  have b : Function.Injective board := List.map_injective_iff.mpr tokens_inj
  rcases first_two a k with p|p
  · have t : h.cols.tail = [] := b p
    rw [e,List.tail_cons] at t
    rw [t];exact .inl rfl
  have t : h.cols.tail = [col11] := b p
  rw [e,List.tail_cons] at t
  rw [t];exact .inr rfl

end R5ZSiteTwo

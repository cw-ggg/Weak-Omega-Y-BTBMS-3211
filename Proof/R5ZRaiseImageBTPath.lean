import R5ZRaiseNativeBT
set_option maxHeartbeats 2300000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRenameBTFull (Rule Ticket cursorAt Cover col_mem)
open R5WReselectReview (Cut)
variable {E F X Y : Forest} {x : Cut} {c o : ColAddr} {p q i k : ℕ} {cs : List Column}

/-- 空根后仅第一列从单裸补成双裸，正文已整体移号。 -/
structure Twin (F E : Forest) : Prop where
  root : F.colAt (outer 0) = some []
  first : F.colAt (outer 1) = some lowRoot
  second : E.colAt (outer 1) = some doubleRoot
  same : ∀ c, c ≠ outer 1 → F.colAt c = E.colAt c
  rest : ∀ c, 0 < c.num 0 → follow F c = follow E c

theorem twin (cs : List Column) : Twin (.node ([]::lowRoot::cs)) (.node ([]::doubleRoot::cs)) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · rintro ⟨π,j⟩ ne
    cases π with
    | nil => cases j with
      | zero => rfl
      | succ j => cases j with
        | zero => exact (ne rfl).elim
        | succ => rfl
    | cons v π =>
      obtain ⟨a,b⟩ := v
      rw [colAt_node_cons,colAt_node_cons]
      rcases a with _|_|a
      · rfl
      · rcases b with _|_|b
        · rfl
        · simp [lowRoot,doubleRoot,spx_colAt_empty]
        rfl
      rfl
  rintro ⟨π,j⟩ pos
  cases π with
  | nil => cases j with
    | zero => exact (Nat.lt_irrefl 0 pos).elim
    | succ => rfl
  | cons v π =>
    obtain ⟨a,b⟩ := v
    rw [follow,follow,ker_forestAt_cons,ker_forestAt_cons]
    rcases a with _|_|a
    · rfl
    · rcases b with _|_|b
      · rfl
      · cases π with
        | nil => rfl
        | cons v π => cases v;rfl
      rfl
    rfl

namespace Twin
variable (u : Twin F E)
include u

theorem swapPath {W : List Key} (t : GPath F c W i p) (h : 0 < p) : GPath E c W i p := by
  induction t with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨o,r,g⟩ := (read_edge _ _ _ _ _).mp e
    have ne : o ≠ outer 1 := by
      rintro rfl
      rw [read_g,parents,u.first] at g
      have v := List.mem_of_getElem? g
      simp [lowRoot] at v;omega
    have pos : 0 < o.num 0 := by
      by_contra! z
      have eq := R5ZBTAdmit.zero_addr (Nat.eq_zero_of_le_zero z)
      subst o
      rw [read_g,parents,u.root] at g;simp at g
    rw [R5Z.Phys.row,R5Z.Phys.raw,u.same o ne] at g
    rw [ColAddr.resolve_num r] at pos
    exact (ih pos).tail ((read_edge _ _ _ _ _).mpr ⟨_,r,g⟩)

theorem backPath {W : List Key} (v : CondV E) (t : GPath E c W i p) (h : 0 < p) : GPath F c W i p := by
  induction t with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨o,r,g⟩ := (read_edge _ _ _ _ _).mp e
    have ne : o ≠ outer 1 := by
      rintro rfl
      rw [read_g,parents,u.second] at g
      have y := List.mem_of_getElem? g
      simp [lowRoot,doubleRoot] at y;omega
    rw [R5Z.Phys.row,R5Z.Phys.raw,← u.same o ne] at g
    exact (ih (h.trans (edge_lt v e))).tail ((read_edge _ _ _ _ _).mpr ⟨_,r,g⟩)

theorem smaller (h : 0 < o.num 0) (W : List Key) :
    suffix F o (pos (R5Z.Phys.row F o) W) ≤ suffix E o (pos (R5Z.Phys.row E o) W) := by
  rw [suffix,suffix,u.rest _ h,R5Z.Phys.row,R5Z.Phys.row,R5Z.Phys.raw,R5Z.Phys.raw]
  by_cases j : o = outer 1
  · subst o;rw [u.first,u.second,Option.getD_some,Option.getD_some,board_le]
    cases W with
    | nil => simp only [pos,cursor_nil_right,List.drop_zero];exact le_of_lt (List.Lex.rel (List.Lex.cons List.Lex.nil))
    | cons a W =>
      have low : (Tree.empty : Key) ≤ a := by cases a with
        | node cs => cases cs with
          | nil => exact le_rfl
          | cons => exact le_of_lt (by rfl)
      have n : pos (priceRow ((outer 1).num 0) lowRoot) (a::W) = 1 := by
        change cursor [Tree.empty] (a::W) = 1
        rcases low.eq_or_lt with rfl|v <;> simp [cursor, *]
      rw [n,show lowRoot.drop 1 = [] from rfl]
      generalize doubleRoot.drop _ = C
      cases C with
      | nil => exact le_rfl
      | cons => exact le_of_lt (List.Lex.rel List.Lex.nil)
  rw [u.same _ j]

end Twin
end R5ZRaiseImageBT

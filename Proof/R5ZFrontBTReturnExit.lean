import R5ZFrontBTReturnSender

/-! 入口的完整后体只读到首个外父。余下低孩子由退冠表的逐列强性排除。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT
open R5ZFrontBTGate
open R5ZStableBT (decodeHead)
open R5ZBTMaterial (mat)
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZHeadWF (bFace)
open R5ZZoneBTRun (RealHead supportLeaves)
variable {H F X Y f : Forest} {c z o : ColAddr} {k n : ℕ}

/-- 不含空根。先在任意深度的首次外号处截断归零，再删水平低续。 -/
def top (F : Forest) : Forest := .node (F.cols.takeWhile tall)

def cutBody (n : ℕ) (F : Forest) := top (removeBase n F)

def outlet (E : Forest) (c : ColAddr) := cutBody (c.num 0) (after E c)

def tail (F : Forest) : Forest := .node F.cols.tail

def Before (X Y : Forest) := gword X <+: gword Y

theorem Before.le (h : Before X Y) : X ≤ Y := by
  rw [←not_lt,Forest.lt_iff_cmp,←gword_lt_iff]
  exact List.IsPrefix.le h

theorem Before.trans {Z : Forest} (a : Before X Y) (b : Before Y Z) : Before X Z :=
  List.IsPrefix.trans a b

theorem Before.columns (h : X.cols <+: Y.cols) : Before X Y := by
  obtain ⟨l,e⟩ := h
  refine ⟨gword (.node l),?_⟩
  rw [←R5ZPaste.node_cols X,← R5ZBTFirst.gword_append,e,R5ZPaste.node_cols]

theorem top_mono : Monotone top := by
  rintro ⟨u⟩ ⟨v⟩ l
  rw [top,top,board_le];exact tall_mono ((board_le _ _).mp l)

theorem recover (s : Shape H) (l : top X < tail (decodeHead H)) : X < tail (decodeHead H) := by
  have e := List.takeWhile_append_of_pos (l₂:=[]) s.tall
  simp only [List.append_nil,List.takeWhile_nil] at e
  have g : top (tail (decodeHead H)) = tail (decodeHead H) := congrArg Tree.node e
  exact lt_of_not_ge fun h => l.not_ge (g.ge.trans (top_mono h))

theorem rooted_lt : rooted X < rooted Y ↔ X < Y := by rw [←not_le,rooted_le,not_le]

theorem back (s : Shape H) (l : outlet (decodeHead H) z < tail (decodeHead H)) :
    mat (decodeHead H) z < decodeHead H := rooted_lt.mpr (recover s l)

theorem primary_below (s : Shape H) (a : Supplied f) (l : f < H) : primary f < decodeHead H := by
  have u : lift (primary f) ≤ f := by
    rcases a.2 with ⟨_,_,h⟩|⟨x,g,_,rfl⟩
    · exact R5ZBTMaterial.lifted a.1 h
    have t := (R5ZRaiseImageBT.regular_tail g).1
    rw [primary_lift (by rw [t];rfl)]
  have e := (R5ZFrontBTGate.original s).2.2
  have eq : lift (decodeHead H) = H :=
    (R5ZStableBT.lift_same (y:=decodeHead H) (by rw [e];exact R5ZStableBT.stable_iff.mp s.literal)).trans e
  apply lt_of_not_ge
  intro g
  rcases g.eq_or_lt with h|h
  · rw [←h,eq] at u;exact l.not_ge u
  exact l.not_ge (eq.ge.trans ((lift_strict (x:=decodeHead H) (y:=primary f) rfl rfl h).le.trans u))

theorem empty_outlet (s : Shape H) : Tree.empty < tail (decodeHead H) := by
  obtain ⟨a,b,g⟩ := List.exists_cons_of_ne_nil s.nonempty
  rw [tail,g,Tree.empty,board_lt];exact List.Lex.nil

/-- 同一个经压名的实头可采用其首次外号或同表计价的升层。 -/
inductive Reading (H f : Forest) : Forest → Prop where
  | plain : Reading H f (removeBase 1 (tail f))
  | raised {n : ℕ} {y : Forest} : width H ≤ n → R5ZRaisedBT.Raised (table n f) f y → Reading H f (tail y)

theorem Reading.below (s : Shape H) (t : Tagged Codec.forests (supportLeaves H))
    (a : RealHead f) (l : f < H) (r : Reading H f X) : X < tail (decodeHead H) := by
  cases r with
  | plain => exact rooted_lt.mp (show rooted _ < rooted (tail (decodeHead H)) from primary_below s a.1 l)
  | @raised n y h u =>
    have g := (R5ZFrontBTGate.compare u s ((width_iff t).mp h)).mp l
    apply rooted_lt.mp
    change rooted (tail y) < decodeHead H
    exact u.start.symm.trans_lt g

theorem budget (up : IsUpward (decodeHead H) c k 0)
    (r : c.resolve 0 0 = some o) (l : mat (decodeHead H) c < decodeHead H) :
    suffix (decodeHead H) c k < shift 0 (c.num 0-0)
      (suffix (decodeHead H) o (pos (row (decodeHead H) o) (query (decodeHead H) c k))) := by
  obtain rfl := R5ZBTAdmit.zero_addr (ColAddr.resolve_num r)
  have g := R5ZBTAdmit.material_lt (A:=decodeHead H) rfl l
  have eq : (R5Z.Phys.raw (decodeHead H) c).drop k = [] := List.drop_eq_nil_iff.mpr
    (by simp [R5ZRaiseNativeBT.up_end up,parents,R5Z.Phys.raw])
  have j : R5Z.Phys.raw (decodeHead H) (outer 0) = [] := rfl
  have y : follow (decodeHead H) (outer 0) = (decodeHead H).cols.tail := by rw [←List.drop_one];rfl
  rw [suffix,suffix,eq,j,List.drop_nil,y,Nat.sub_zero,ker_shift_node,List.map_cons,board_lt]
  rw [after,ker_shift_node,board_lt] at g
  exact List.Lex.cons g
end R5ZFrontBTReturn

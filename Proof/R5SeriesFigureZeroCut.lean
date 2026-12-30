import R5SeriesFigureZeroForms

/-! 两侧独立取最大的加法主项前缀。切点分别是下一个 2 和下一个空列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Series.Figure.Gate.Zero
open R5Translator (EqualRank)
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Affine (num)
open BTBMS (Forest)
variable {K k j i r : ℕ} {p q s : Data}

def cutY (s : List ℕ) := edge s.length 3 fun i => num s i == 2

def cutB (x : Forest) := edge x.cols.length 1 fun i => (R4Validity.enc x).columns[i]? == some .nil

def weakParts (s : List ℕ) := (s.take (cutY s),s.take 2 ++ s.drop (cutY s))

def ordParts (x : Forest) := (Project.cutB x (cutB x),R5Global.suffix (cutB x) x)

theorem cut_y (a : Short K p) (b : Short K q) (d : Fits p q) : cutY (add p q).1 = p.1.length := by
  apply edge_at _ (lower a).1 (sizes a b).2.2.1
  · rw [beq_iff_eq,add,num,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_drop,Nat.add_zero]
    exact (lower b).2.1
  intro i l v
  rw [ne_eq,beq_iff_eq,add,num,List.getElem?_append_left v];exact clear_iff.mp d.1 _ l v

theorem cut_b (a : Short K p) (b : Short K q) (d : Fits p q) : cutB (add p q).2 = p.2.cols.length := by
  obtain ⟨_,z,rfl,u⟩ := real a
  obtain ⟨_,t,rfl,v⟩ := real b
  have k := ((ordinary_iff u).mp d.1).2
  obtain ⟨c,e⟩ := R5Global.Ordinary.front v.1.info.1
  have m := u.1.positive
  have n := (sizes u v).2.2.2.2.1
  rw [Nest.Floor.wide] at m
  rw [Nest.Floor.wide,Nest.Floor.wide] at n
  have f : z.val.val.cols.length = (code z).columns.length := by rw [code,R4Validity.columns,List.length_map]
  unfold code at f e k
  apply edge_at _ m n
  · change (R4Validity.enc (R5Global.plus z.val.val t.val.val)).columns[z.val.val.cols.length]? == some .nil
    rw [beq_iff_eq,f,R5Global.enc_plus,R5PointAnchor.plus,R5PointAnchor.join,TBMS.Native.Expr.columns_append,
      R5PointAnchor.Move.cols,List.getElem?_append_right le_rfl,Nat.sub_self]
    rw [e];rfl
  intro i l w
  rw [ne_eq,beq_iff_eq]
  change (R4Validity.enc (R5Global.plus z.val.val t.val.val)).columns[i]? ≠ _
  change i < z.val.val.cols.length at w
  rw [R5Global.enc_plus,R5PointAnchor.plus,R5PointAnchor.join,TBMS.Native.Expr.columns_append,
    List.getElem?_append_left (w.trans_eq f)]
  intro h
  apply k
  apply List.mem_of_getElem? (i:=i-1)
  rw [List.getElem?_tail,show i-1+1=i by omega];exact h

theorem weak_parts (a : Short K p) (b : Short K q) (d : Fits p q) :
    weakParts (add p q).1 = (p.1,q.1) := by
  have h : p.1.take 2 = q.1.take 2 := by rw [(lower a).2.2.1,(lower b).2.2.1]
  rw [weakParts,cut_y a b d,add,List.take_left,List.drop_left,List.take_append_of_le_length (lower a).1.le,
    h,List.take_append_drop]

theorem ord_parts (a : Short K p) (b : Short K q) (d : Fits p q) :
    ordParts (add p q).2 = (p.2,q.2) := by
  rw [ordParts,cut_b a b d,add,R5Global.suffix_plus]
  rw [Project.cutB,R5Global.plus,BTBMS.Tree.cols,List.take_left]
  cases p.2;rfl

end R5Series.Figure.Gate.Zero

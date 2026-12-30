import R5EpsRise
/-! 两端无需已知底数。弱侧和普通侧分别找首个内部 3 和裸头 1。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Global.Layers.Eps
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Zero (Clean)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5PointAnchor (code bare duo)
open BTBMS (Forest)
open Ordinal
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_le epsilonAbove_fixed)
open scoped Ordinal
open Beyond (Inner strip Check)
open Powers (Basis Door)
variable {K n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {a o v : Ordinal.{0}}
open Figure.Gate (edge edge_at)
open Figure.Gate.Zero (first)
open Figure.Affine (num)

def cutY (s : List ℕ) := edge s.length 3 fun i => num s i == 3

def cutB (x : Forest) := edge x.cols.length 1 fun i => (R4Validity.enc x).columns[i]? == some (.snoc .nil 1 .nil)

def weakParts (s : List ℕ) := (s.take (cutY s),undoY (cutY s) s)

def ordParts (f : Forest) := (Figure.Project.cutB f (cutB f),pullB (cutB f) 0 f)

theorem sizes (a : Inner K p) (b : Inner K q) :
    p.1.length < (raise p q).1.length ∧ q.1.length < (raise p q).1.length ∧
    p.2.cols.length < (raise p q).2.cols.length ∧ q.2.cols.length < (raise p q).2.cols.length := by
  have u := (Figure.Gate.Zero.lower a.1).1;have v := (Figure.Gate.Zero.lower b.1).1;have r := a.1.1.positive;have s := b.1.1.positive
  rw [Figure.Nest.Floor.wide] at r s
  rw [raise,List.length_append,List.length_map,List.length_drop,Figure.Gate.Fall.power_cols p q];omega

theorem cut_y (a : Inner K p) (b : Inner K q) (d : Deep p.1) : cutY (raise p q).1 = p.1.length := by
  apply edge_at _ (Figure.Gate.Zero.lower a.1).1 (sizes a b).1
  · obtain ⟨_,e⟩ := first b.1
    rw [beq_iff_eq,raise,e,num,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  intro i l v
  rw [ne_eq,beq_iff_eq,raise,num,List.getElem?_append_left v,List.getElem?_eq_getElem v,Option.getD_some]
  intro h
  apply d.2;apply List.mem_iff_getElem.mpr
  exact ⟨i-3,by rw [List.length_drop];omega,by simp only [List.getElem_drop,show 3+(i-3)=i by omega,h]⟩

theorem cut_b (a : Inner K p) (b : Inner K q) (d : Deep p.1) : cutB (raise p q).2 = p.2.cols.length := by
  obtain ⟨_,z,rfl,u⟩ := Figure.Gate.Zero.real a.1
  obtain ⟨_,t,rfl,v⟩ := Figure.Gate.Zero.real b.1
  have k := ((agree a).mp d).2
  obtain ⟨c,e⟩ := Ordinary.front v.1.info.1
  have m := u.1.positive
  have n := (sizes a b).2.2.1
  rw [Figure.Nest.Floor.wide] at m
  have f : z.val.val.cols.length = (code z).columns.length := by rw [code,R4Validity.columns,List.length_map]
  apply edge_at _ m n
  · change (R4Validity.enc (powerB z.val.val t.val.val)).columns[z.val.val.cols.length]? == some (bare 1)
    rw [beq_iff_eq,f,Figure.Gate.Fall.code_power,Socket.out_cols,Socket.run,List.getElem?_append_right le_rfl,Nat.sub_self,e,List.map_cons,Socket.port_nil];rfl
  intro i l w
  rw [ne_eq,beq_iff_eq]
  change (R4Validity.enc (powerB z.val.val t.val.val)).columns[i]? ≠ _
  change i < z.val.val.cols.length at w
  rw [Figure.Gate.Fall.code_power,Socket.out_cols,Socket.run,List.getElem?_append_left (w.trans_eq f)]
  intro h
  apply (k (bare 1) (List.mem_of_getElem? (i:=i-1) (by rw [List.getElem?_tail,show i-1+1=i by omega];exact h))).2 rfl

theorem weak_parts (a : Inner K p) (b : Inner K q) (d : Deep p.1) :
    weakParts (raise p q).1 = (p.1,q.1) := by
  rw [weakParts,cut_y a b d,Powers.backY (cert a d) b,raise,List.take_left]

theorem ord_parts (a : Inner K p) (b : Inner K q) (d : Deep p.1) :
    ordParts (raise p q).2 = (p.2,q.2) := by
  rw [ordParts,cut_b a b d,raise,unpower _ _ (Powers.width_pos (cert a d)),Figure.Project.cutB,
    powerB,Figure.Gate.placeB,BTBMS.Tree.cols,List.take_length,List.take_left]
  cases p.2;rfl

theorem smaller (a : Inner K p) (b : Inner K q) (d : Deep p.1) (l : q.2 < (four p).2) :
    let z := Beyond.up K (raise p q)
    massY (Beyond.up K p).1 < massY z.1 ∧ massY (Beyond.up K q).1 < massY z.1 ∧
    massB (Beyond.up K p).2 < massB z.2 ∧ massB (Beyond.up K q).2 < massB z.2 := by
  have c := (cert a d).join b l
  dsimp only;rw [(Beyond.size a).1,(Beyond.size a).2,(Beyond.size b).1,(Beyond.size b).2,(Beyond.size c).1,(Beyond.size c).2,
    Figure.Nest.Floor.wide,Figure.Nest.Floor.wide,Figure.Nest.Floor.wide]
  obtain ⟨i,j,u,v⟩ := sizes a b;omega

end R5Global.Layers.Eps

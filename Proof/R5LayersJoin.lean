import R5LayersAdd

/-! 前置低层 J 的双侧实秩公式和消去。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Global.Layers.Jump
open R5Series
open R5Series.Figure (Data raw tierB)
open R5Global.Level (Slice place unplace)
open R5Global.Power (tag Window low)
open R5Global.Exponents
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K : ℕ} {s t : GeneratedExpr} {x : Cut} {p : Data}

open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Global.Level (J)
open R5Global.Exponents.Tier (stop)
open Power (Can)
open Tier (massY massB)

def front (K : ℕ) := Program.chain K 0

theorem rawJ (K : ℕ) : (Ord.Jk (K+1)).val.val = front K := by
  rw [front,← Program.chain_val,orow,Ord.M_zero]

theorem peak (K : ℕ) : EqualRank (Power.high K) (front K) :=
  ⟨_,_,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2),rawJ K,jump_eq K⟩

theorem head (K : ℕ) : Atom (Power.high K) := by
  simp [Power.high,Atom]

def addY (K : ℕ) (w : List ℕ) := stop K ++ w.drop 2

def addB (K : ℕ) (f : Forest) := putB (K+1) (front K) f

def add (K : ℕ) (p : Data) : Data := (addY K p.1,addB K p.2)

def Fits (K : ℕ) (w : List ℕ) := Window (K+1) w ∧ w < stop K ++ [3]
instance (K : ℕ) (w : List ℕ) : Decidable (Fits K w) := by unfold Fits Window Atom;infer_instance

theorem joint (b : Window (K+1) t.val.val) (f : rho t = R x) (l : index t < J K * ω) :
    ∃ v : GeneratedExpr, ∃ z : Cut, v.val.val = addY K t.val.val ∧
      z.val.val = addB K x.val.val ∧ rho v = R z ∧ Window (K+1) v.val.val ∧
      index v = J K + index t := by
  obtain ⟨v,c,r,u⟩ := weak b l
  obtain ⟨y',m,_,d⟩ := Level.paired b f
  have a : Atom (R5PointWeak.Seam.entry (K+2)).val.val := by
    rw [R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)];exact head K
  obtain ⟨z,h⟩ := (Ordinary.matched (jump_eq K) a).ordinary
  obtain ⟨o,g,t0⟩ := h.add (c:=y') (by rw [h.rank,← jump_eq,m];exact l)
  have eq : R o = index v := by rw [t0,← jump_eq,m,r]
  obtain ⟨w,j,k,_⟩ := Level.ordinary (K:=K+1) (x:=o) (eq.trans_lt (Level.bounded c))
  refine ⟨v,w,u,by rw [j,g,addB,putB,d,rawJ],?_,c,r⟩
  rw [← core,(Level.slice c).rank,k,eq]

def Inside (K : ℕ) (w : List ℕ) := Fits K w ∧ stop K ≤ w
instance (K : ℕ) (w : List ℕ) : Decidable (Inside K w) := by unfold Inside;infer_instance

theorem inside (a : Window (K+1) s.val.val) : Inside K s.val.val ↔ J K ≤ index s ∧ index s < J K * ω := by
  rw [Inside,Fits,and_iff_right a,lt a,← not_lt, Tier.lt_stop a,not_lt,and_comm]

theorem sound (e : EqualRank p.1 p.2) (h : Fits K p.1) :
    EqualRank (add K p).1 (add K p).2 ∧ Inside K (add K p).1 := by
  obtain ⟨s,x,u,v,d⟩ := e
  rw [← u] at h
  have a := (lt h.1).mp h.2
  obtain ⟨t,y,r,b,m,w,q⟩ := joint h.1 d a
  simp only [add,← u,← v,← r,← b]
  refine ⟨⟨_,_,rfl,rfl,m⟩,(inside w).mpr ?_⟩
  rw [q];exact ⟨self_le_add_right _ _,cap_principal _ (pos K)
    (by simpa using (isNormal_mul_right (pos K)).strictMono one_lt_omega0) a⟩

theorem split (a : Inside K s.val.val) : ∃ t : GeneratedExpr, Fits K t.val.val ∧ s.val.val = addY K t.val.val := by
  obtain ⟨l,b⟩ := (inside a.1.1).mp a
  obtain ⟨t,k,u⟩ := Level.of_lt ((Ordinal.sub_le_self (index s) (J K)).trans_lt (Level.bounded a.1.1))
  have h := u.trans_lt ((Ordinal.sub_le_self _ _).trans_lt b)
  obtain ⟨v,c,d,f⟩ := weak k h
  have z : index v = index s := d.trans (by rw [show index t = _ from u,Ordinal.add_sub_cancel_of_le l])
  obtain rfl := Level.unique c a.1.1 z
  exact ⟨t,⟨k,(lt k).mpr h⟩,f⟩

def undoY (K : ℕ) (w : List ℕ) := low (K+1) ++ w.drop 5

def undoB (K : ℕ) (f : Forest) := place (K+1) (suffix 3 (unplace f))

theorem tags {w : List ℕ} {f : Forest} (e : EqualRank w f) (a : Window K w) :
    tag w = K ∧ tierB f = K ∧ w.take 2 = low K := by
  obtain ⟨_,_,rfl,rfl,d⟩ := e
  exact ⟨Power.tier a,Level.tier ((Power.window_iff d).mp a),Tier.header a⟩

theorem undo (e : EqualRank p.1 p.2) (h : Fits K p.1) :
    undoY K (addY K p.1) = p.1 ∧ undoB K (addB K p.2) = p.2 := by
  constructor
  · rw [undoY,addY,show (5:ℕ) = (stop K).length from rfl,List.drop_left,← (tags e h.1).2.2]
    exact List.take_append_drop 2 _
  rw [undoB,addB,putB,Level.recover,show (3:ℕ) = (front K).cols.length from rfl,suffix_plus]
  exact (wide (p:=p) e h.1).2.2.2.1.symm

theorem size (e : EqualRank p.1 p.2) (h : Fits K p.1) :
    massY (add K p).1 = massY p.1+3 ∧ massB (add K p).2 = massB p.2+3 := by
  obtain ⟨a,b,_⟩ := tags e h.1
  obtain ⟨d,u⟩ := sound e h
  obtain ⟨c,f,_⟩ := tags d u.1.1
  obtain ⟨l,_,z,_⟩ := wide (p:=p) e h.1
  unfold massY massB;rw [a,b,c,f,add,addY,addB,putB];dsimp only
  rw [List.length_append,List.length_drop,sizeB,plus_cols,show (front K).cols.length = 3 from rfl,
    show (stop K).length = 5 from rfl];omega

end R5Global.Layers.Jump

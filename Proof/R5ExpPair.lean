import R5ExpAdd

/-! 同时拼接两个高位主项，前者充当指数首项，后者给出指数余项。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global.Exponents
open R5Series
open R5Series.Figure (Data tierB)
open R5Global.Level (place unplace slice)
open R5Global.Power (Window liftY Can tag)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5Translator (EqualRank)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K : ℕ} {s t v : GeneratedExpr} {p q : Data} {x y : Cut}

def Fits (u v : List ℕ) := Can u ∧ Window (tag u) v ∧ v < liftY u ++ [3]
instance (u v : List ℕ) : Decidable (Fits u v) := by unfold Fits Window Atom;infer_instance

def putY (u v : List ℕ) := liftY u ++ v.drop 2

def putB (K : ℕ) (a b : Forest) := place K (plus a (unplace b))

def put (p q : Data) : Data := (putY p.1 q.1,putB (tag p.1) p.2 q.2)

theorem joint (a : Window K s.val.val) (b : Window K t.val.val)
    (e : rho s = R x) (f : rho t = R y) (l : index t < rho s * ω) :
    ∃ v : GeneratedExpr, ∃ z : Cut, v.val.val = putY s.val.val t.val.val ∧
      z.val.val = putB K x.val.val y.val.val ∧ rho v = R z ∧ Window K v.val.val ∧
      index v = rho s + index t := by
  obtain ⟨v,c,r,u⟩ := weak a b l
  obtain ⟨y',m,_,d⟩ := Level.paired b f
  obtain ⟨z,h⟩ := (Ordinary.matched e a.1).ordinary
  obtain ⟨o,g,t0⟩ := h.add (c:=y') (by rw [h.rank,← e,m];exact l)
  have eq : R o = index v := by rw [t0,← e,m,r]
  obtain ⟨w,j,k,_⟩ := Level.ordinary (K:=K) (x:=o) (eq.trans_lt (Level.bounded c))
  refine ⟨v,w,u,by rw [j,g,putB,d],?_,c,r⟩
  rw [← R5Series.core,(slice c).rank,k,eq]

theorem sound (a : EqualRank p.1 p.2) (b : EqualRank q.1 q.2) (l : Fits p.1 q.1) :
    EqualRank (put p q).1 (put p q).2 ∧ Window (tag p.1) (put p q).1 ∧
      [1,tag p.1+4,2,tag p.1+6] ≤ (put p q).1 := by
  obtain ⟨s,x,u,v,e⟩ := a
  obtain ⟨t,y,r,w,f⟩ := b
  unfold put;dsimp only
  rw [← u,← r] at l
  rw [← u,← v,← r,← w]
  obtain ⟨z,c,d,g,i,h,j⟩ := joint l.1 l.2.1 e f ((less l.1 l.2.1).mp l.2.2)
  rw [← d,← g]
  exact ⟨⟨_,_,rfl,rfl,i⟩,h,(Level.threshold h).mp
    ((Power.test.mp l.1).2.1.trans ((self_le_add_right _ _).trans_eq j.symm))⟩

theorem sizeB (K : ℕ) (x : Forest) : (place K x).cols.length = x.cols.length+2 := by
  have z : (stamp K).2.cols.length = 2 := rfl
  cases x with
  | node cs => simp [place,BTBMS.Scan.shift,BTBMS.Tree.map,BTBMS.Tree.cols,BTBMS.Scan.treeMapCols_eq_map,Nat.add_comm];exact z

theorem wide (a : EqualRank p.1 p.2) (w : Window K p.1) :
    2 ≤ p.1.length ∧ 2 ≤ p.2.cols.length ∧ (unplace p.2).cols.length+2 = p.2.cols.length ∧
      p.2 = place K (unplace p.2) ∧ tierB p.2 = K := by
  refine ⟨Power.lengthY a w,?_⟩
  obtain ⟨s,x,e,f,r⟩ := a
  rw [← e] at w
  have b := (Power.window_iff r).mp w
  obtain ⟨y,_,u,z,_⟩ := Level.all b
  rw [← f,Level.tier b,z,u,sizeB]
  exact ⟨by omega,rfl,rfl,rfl⟩

theorem sizes (a : EqualRank p.1 p.2) (b : EqualRank q.1 q.2) (l : Fits p.1 q.1) :
    (put p q).1.length = p.1.length + q.1.length ∧
    (put p q).2.cols.length = p.2.cols.length + q.2.cols.length := by
  obtain ⟨m,_⟩ := wide (p:=p) a l.1
  obtain ⟨n,_,z,_⟩ := wide (p:=q) b l.2.1
  simp only [put,putY,liftY,List.length_append,List.length_take,List.length_drop,List.length_map,
    List.length_cons,List.length_nil,putB,sizeB,plus_cols]
  constructor <;> omega

theorem stamp_rank (K : ℕ) : EqualRank (stamp K).1 (stamp K).2 := Power.rank _ (Power.seed K)

theorem stamp_window (K : ℕ) : Window K (stamp K).1 := by
  have e : tag (stamp K).1 = K := by change K+4-4 = K;omega
  have h := Power.seed_window K;unfold Can at h;rw [e] at h;exact h

theorem only (a : EqualRank p.1 p.2) (h : Can p.1) :
    Fits p.1 (stamp (tag p.1)).1 ∧ put p (stamp (tag p.1)) = Power.lift p := by
  have e : (stamp (tag p.1)).1 = p.1.take 2 := by
    obtain ⟨s,x,u,_,_⟩ := a
    rw [← u] at h ⊢
    obtain ⟨_,v⟩ := Power.span h
    exact (Power.header v).2.symm
  have l : Fits p.1 (stamp (tag p.1)).1 := by
    refine ⟨h,stamp_window _,?_⟩
    rw [e,liftY,List.append_assoc,List.append_assoc]
    conv => lhs; rw [← List.append_nil (p.1.take 2)]
    exact List.Lex.append_left (· < ·) .nil _
  refine ⟨l,Prod.ext (by change liftY p.1 ++ [] = liftY p.1;rw [List.append_nil]) ?_⟩
  exact (((sound a (stamp_rank _) l).1.identify (Power.sound a h).1).mp
    (by change liftY p.1 ++ [] = liftY p.1;rw [List.append_nil]))

end R5Global.Exponents

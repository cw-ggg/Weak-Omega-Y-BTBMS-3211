import R5ELimitAll
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Global.Layers.ELimit
open Eps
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

open Higher (Hit)
open Beyond (lift_up extract)

def paste (f : Forest) : Forest := .node (f.cols ++ [[(2,.empty),(2,.empty)],[(f.cols.length,.empty)]])

def prev (f : Forest) : Forest := .node f.cols.dropLast.dropLast

theorem recover (f : Forest) : prev (paste f) = f := by
  cases f; simp only [prev,paste,BTBMS.Tree.cols,show ∀ a b : BTBMS.Column, [a,b] = [a] ++ [b] from fun _ _ => rfl,← List.append_assoc,List.dropLast_concat]

theorem up_peak (K : ℕ) (p : Data) : Beyond.up K (peak p) = (p.1 ++ [4,5],paste (Beyond.up K p).2) := by
  obtain ⟨w,⟨l⟩⟩ := p
  simp [peak,Beyond.up,place,paste,BTBMS.Scan.shift,BTBMS.Tree.map,BTBMS.Tree.cols,
    BTBMS.Scan.treeMapCols_eq_map]
  refine ⟨rfl,?_⟩
  change [(l.length+2,BTBMS.Tree.empty)] = [(2+l.length,BTBMS.Tree.empty)]
  rw [Nat.add_comm]

theorem size (a : Inner K p) (c : LastY p.1) (l : p.2 < (stamp K).2) :
    massY (Beyond.up K p).1 < massY (Beyond.up K (peak p)).1 ∧ massB (Beyond.up K p).2 < massB (Beyond.up K (peak p)).2 := by
  have b := valid a c l
  rw [(Beyond.size a).1,(Beyond.size a).2,(Beyond.size b).1,(Beyond.size b).2,Figure.Nest.Floor.wide,Figure.Nest.Floor.wide]
  simp [peak,BTBMS.Tree.cols]

def Pass (w : List ℕ) (f : Forest) := Check (tag w) w ∧ LastY w ∧ unplace f < (stamp (tag w)).2
instance (w : List ℕ) (f : Forest) : Decidable (Pass w f) := by unfold Pass;infer_instance

def Action (H : Data → Prop) (q : Data) := ∃ K p, Inner K p ∧ LastY p.1 ∧ p.2 < (stamp K).2 ∧
    H (Beyond.up K p) ∧ q = Beyond.up K (peak p)
variable (g : Translation)

theorem pass : Hit g p ∧ Pass p.1 p.2 ↔ Action (Hit g) (p.1 ++ [4,5],paste p.2) := by
  constructor
  · rintro ⟨h,d,c,l⟩
    obtain ⟨a,f⟩ := extract (p:=p) (g.sound h) d
    exact ⟨_,_,a,c,l,by rw [← f];exact h,by rw [up_peak,← f];rfl⟩
  rintro ⟨k,q,a,b,c,h,e⟩
  rw [up_peak] at e
  have m := Prod.mk.inj e
  have f := congrArg prev m.2;rw [recover,recover] at f
  have r : p = Beyond.up k q := Prod.ext (List.append_cancel_right m.1) f
  rw [r];refine ⟨h,?_⟩
  obtain ⟨_,v,z,_⟩ := lift_up a
  rw [Pass,Beyond.up,Level.recover,z];exact ⟨v,b,c⟩

def readY (w : List ℕ) : Option Forest := do
  let s := w.dropLast.dropLast
  if s ++ [4,5] = w then
    let f ← g.toOrdinary s
    if Pass s f then some (paste f) else none
  else none

def readB (f : Forest) : Option (List ℕ) := do
  let x := prev f
  if paste x = f then
    let w ← g.toWeak x
    if Pass w x then some (w ++ [4,5]) else none
  else none

theorem back (w : List ℕ) : (w ++ [4,5]).dropLast.dropLast = w := by
  rw [show [4,5] = [4] ++ [5] from rfl,← List.append_assoc,List.dropLast_concat,List.dropLast_concat]

theorem fwd : readY g w = some f ↔ Action (Hit g) (w,f) := by
  constructor
  · simp only [readY,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,or_false]
    rintro ⟨d,x,u,v,rfl⟩
    exact (congrArg (fun z => (z,paste x)) d) ▸ (pass g (p:=(w.dropLast.dropLast,x))).mp ⟨u,v⟩
  rintro ⟨k,p,a,b,c,h,e⟩
  rw [up_peak] at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have t := (pass g (p:=Beyond.up k p)).mpr ⟨_,_,a,b,c,h,(up_peak k p).symm⟩
  have m : g.toOrdinary p.1 = some (Beyond.up k p).2 := t.1
  unfold readY;rw [back];simp only [if_true,m,Option.bind_some,bind];exact if_pos t.2

theorem rev : readB g f = some w ↔ Action (Hit g) (w,f) := by
  constructor
  · simp only [readB,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,or_false]
    rintro ⟨d,x,u,v,rfl⟩
    exact (congrArg (fun z => (x ++ [4,5],z)) d) ▸ (pass g (p:=(x,prev f))).mp ⟨(g.inverse _ _).mpr u,v⟩
  rintro ⟨k,p,a,b,c,h,e⟩
  rw [up_peak] at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have t := (pass g (p:=Beyond.up k p)).mpr ⟨_,_,a,b,c,h,(up_peak k p).symm⟩
  have m := (g.inverse _ _).mp t.1
  unfold readB;rw [recover];simp only [if_true,m,Option.bind_some,bind,if_pos t.2];rfl

def step : Translation where
  toOrdinary := readY g
  toWeak := readB g
  inverse _ _ := (fwd g).trans (rev g).symm
  sound := by
    intro w f e
    obtain ⟨_,_,a,b,c,_,u⟩ := (fwd g).mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
    exact (lift_up (valid a b c)).1

end R5Global.Layers.ELimit

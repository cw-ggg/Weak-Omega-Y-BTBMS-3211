import R5Eps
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

open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Global.Level (Slice)
open R5PointAnchor (child)

def peak (p : Data) : Data := (p.1 ++ [4,5],.node (p.2.cols ++ [[(0,.empty),(0,.empty)],[(p.2.cols.length,.empty)]]))

theorem cols (p : Data) : Figure.cols (peak p) = Figure.cols p ++ [duo,R5PointAnchor.bare (width p+1)] := by
  rw [peak,Figure.cols,R4Validity.columns,BTBMS.Tree.cols,List.map_append,← R4Validity.columns,Figure.Nest.Floor.wide]
  simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl

def OnY (K : ℕ) (p : Data) := ∃ t : GeneratedExpr, t.val.val = (peak p).1 ∧ Slice K (board t)

def OnB (p : Data) := ∃ y : Cut, y.val.val = (peak p).2

theorem codeB : y.val.val = (peak p).2 ↔ (R5PointAnchor.code y).columns =
    Figure.cols p ++ [duo,R5PointAnchor.bare (width p+1)] := by
  rw [← cols];exact ⟨fun e => by rw [R5PointAnchor.code,e];rfl,fun h => Figure.All.cols_inj (p:=([],y.val.val)) (q:=peak p) h⟩

structure Cap (K : ℕ) (p : Data) : Prop where
  left : OnY K p
  right : OnB p

theorem shiftSup (a : Ordinal.{0}) : (⨆ n, stage a (n+1)) = ceilingE a := by
  apply le_antisymm (Ordinal.iSup_le fun n => (Eps.strict a (n+1)).le)
  exact Ordinal.iSup_le fun n => (epsilonAbove_lt _).le.trans (Ordinal.le_iSup (fun n => stage a (n+1)) n)

theorem children (h : At K p a) (l : ceilingE a ≤ J K) (e : peak p = raw t y) :
    (board t).Peak (p.1.length+1) G p.1.length ∧ (board t).n = p.1.length+1+1 ∧
    R5PointAnchor.Live (R5PointAnchor.code y) ∧
    ∀ n, tower p (n+1) = raw (OmegaY.PTO.child t n) (child y n) := by
  obtain ⟨u,z,b,c,_,_⟩ := h.all l 1
  have w : u.val.val = p.1 ++ [4] := (congrArg Prod.fst b).symm
  have m : len u.val = p.1.length+1 := by rw [len,w,List.length_append];rfl
  have v : 2 < p.1.length := by obtain ⟨_,_,rfl,i,_⟩ := h;exact (Figure.Gate.Zero.lower i.1).1
  have d : 0 < p.1.length := by omega
  have k : board u G 0 p.1.length := by
    obtain ⟨f,_,_⟩ := Figure.Gate.Zero.slice c.1
    exact (f.attached le_rfl (by decide) v.le (by rw [board,code_n,m];omega)).mpr ⟨rfl,rfl⟩
  have g : Figure.Nest.Floor.single (raw u z) = raw t y := by
    rw [← b,← e];simp [Figure.Nest.Floor.single,show tower p 1 = four p from rfl,four,peak,BTBMS.Tree.cols]
  obtain ⟨r,f,o⟩ := Figure.Nest.Floor.weak g m d k
  have zc : (R5PointAnchor.code z).columns = Figure.cols p ++ [duo] := by
    change Figure.cols (raw u z) = _;rw [← b,tower_b];rfl
  have zw : (R5PointAnchor.code z).columns.length = width p+1 := by rw [zc,List.length_append];rfl
  have col := Figure.Nest.Floor.ordinary_col g zw
  refine ⟨r,o,⟨_,_,_,_,col⟩,fun n => ?_⟩
  have j := Figure.Nest.Floor.echo r d (s:=u.val) f.symm (fun n => (OmegaY.PTO.child t n).val) (native t o r) n
  rw [w,List.getLast?_concat,Option.getD_some,List.append_assoc,List.cons_append,List.nil_append,← List.replicate_succ] at j
  refine Prod.ext (by rw [tower_y];exact j.symm) (Figure.All.cols_inj (p:=tower p (n+1)) (q:=raw _ _) ?_)
  rw [tower_b];change _ = (R5PointAnchor.code (child y n)).columns
  rw [Figure.Nest.Floor.ordinary_copy (r:=0) (m:=0) col zw (by rw [zc];exact List.getElem?_concat_length) n,zc,List.append_assoc,List.replicate_succ];rfl

theorem Cap.rank (c : Cap K p) (h : At K p a) (l : ceilingE a < J K) : At K (peak p) (ceilingE a) := by
  obtain ⟨t,e,d⟩ := c.left
  obtain ⟨y,f⟩ := c.right
  have r : peak p = raw t y := Prod.ext e.symm f.symm
  obtain ⟨k,m,b,u⟩ := children h l.le r
  have z (n : ℕ) : Inner K (raw (OmegaY.PTO.child t n) (child y n)) ∧ R (child y n) = stage a (n+1) := by
    obtain ⟨_,_,i,j,o,_⟩ := h.all l.le (n+1)
    obtain ⟨rfl,rfl⟩ := Figure.Nest.raw_inj (i.symm.trans (u n));exact ⟨j,o⟩
  have g : R y = ceilingE a := by
    rw [R5PointAnchor.rank_limit b,← shiftSup];exact congrArg iSup (funext (fun n => (z n).2))
  have v : 2 < p.1.length := by obtain ⟨_,_,rfl,i,_⟩ := h;exact (Figure.Gate.Zero.lower i.1).1
  have i : wt 2 (board t) = R y := by
    rw [wt_limit k m v.le,R5PointAnchor.rank_limit b]
    apply congrArg iSup;funext n;rw [← native t m k];exact (Figure.Gate.Zero.slice (z n).1.1).2.1
  have j : Base (R y) := .inr (by rw [g];exact (Eps.limit a).2.1)
  exact ⟨_,_,r,Beyond.inner_of ⟨_,_,rfl,j.pos,by rw [← core,d.rank,i]⟩ (g.trans_lt l),g,.inr (Eps.limit a).2.1⟩

end R5Global.Layers.ELimit

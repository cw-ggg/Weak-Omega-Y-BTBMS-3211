import R5ELimitWeak
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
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

open TBMS.Native TBMSY.BTBMS.NER.Raw
open TBMSY.BTBMS.NER hiding seam
open R5PointAnchor (child band seam seam_first of_path gen)
variable {i : ℕ} {c : Column} {z : Cut}

theorem first (a : ((code x).snoc c).columns <+: (code y).columns)
    {v : Expr} (e : (Column.snoc .nil i v).entries <+: c.entries) : ∃ z, code z = (code x).snoc (bare i) := by
  have k := R4Prefix.columns (gen y) a
  obtain ⟨z,q,_⟩ := of_path ((R4Prefix.head_bare (R4Prefix.generated (gen y) k) e).trans k)
  exact ⟨_,q⟩

theorem fromColumn (m : 0 < i) (b : (code x).columns[i]? = some duo)
    (l : (code x).columns[i+1]? = some c) {v : Expr}
    (h : (Column.snoc .nil (i+1) v).entries <+: c.entries)
    (a : code z = (code x).snoc (bare (i+1))) (e : p.2 = x.val.val) : OnB p := by
  have rep := Grid.bare_repetition (cs:=(code x).columns) (y:=z) (u:=i)
    (by rw [a,Expr.columns]) b m m
  obtain ⟨t,d⟩ := Figure.Gate.Fall.front_column rep
  let j := (code x).columns.length-i
  let f := raiseColumn (i+1) j c
  have v0 := (List.getElem?_eq_some_iff.mp l).1
  have k : ((code t).snoc f).columns <+: (code (child z 1)).columns := by
    rw [rep.2,rep.1,Grid.splice,List.drop_eq_getElem_cons v0,(List.getElem?_eq_some_iff.mp l).2,List.map_cons,Expr.columns,d]
    exact ⟨_,by rw [List.append_assoc];rfl⟩
  have u : (Column.snoc .nil ((code x).columns.length+1) (TBMSY.BTBMS.NER.Raw.raise (i+1) j v)).entries <+: f.entries := by
    unfold f;rw [raised_entries]
    have g := h.map (Raw.raised (i+1) j)
    rw [Column.entries,Column.entries,List.nil_append,List.map_singleton,Raw.raised,Socket.bump_succ,
      TBMSY.BTBMS.NER.bump,if_neg (lt_irrefl _),show i+j = (code x).columns.length by unfold j;omega] at g
    exact g
  obtain ⟨y,o⟩ := first k u
  refine ⟨y,codeB.mpr ?_⟩
  rw [o,Expr.columns,d,List.append_assoc,width,Figure.cols,e];rfl

theorem bandCap (k n : ℕ) : OnB (raw s (Ord.V k (n+1))) := by
  let y := child (Ord.V k (n+2)) 2
  have e : ((code (Ord.V k (n+1))).snoc (seam (n+2) 1)).columns <+: (code y).columns := by
    unfold y;rw [Ord.Vcols,Ord.codeV,Expr.columns,Expr.columns,List.append_assoc]
    have a : seam (n+2) 0 = band 3 (n+2) := by
      rw [seam,show 2-(n+2)=0 by omega,List.replicate_zero,List.append_nil];rfl
    change _ <+: _ ++ [seam (n+2) 0,seam (n+2) 1];rw [a];exact List.prefix_refl _
  obtain ⟨z,r⟩ := first e (seam_first (n+1) 1)
  have g := gen z;rw [r] at g
  have m : (bare 3).entries <+: (band 3 (n+2)).entries := by rw [R5PointAnchor.band_entries,List.replicate_succ];exact ⟨_,rfl⟩
  have l : (code (Ord.V k (n+1))).columns[3]? = some (band 3 (n+2)) := by rw [Ord.codeV,Expr.columns,Ord.Jcols];rfl
  have t := Ordinary.carry (by decide : 0 < 4) l g m
  obtain ⟨_,v,_⟩ := of_path (x:=z) (by rw [r];exact t : R4Prefix.Path ((code (Ord.V k (n+1))).snoc (bare 3)) (code z))
  exact fromColumn (by decide : 0 < 2) (by rw [Ord.codeV,Expr.columns,Ord.Jcols];rfl) l m v rfl
open Powers in
theorem heightCap (k : ℕ) : OnB (raw s (Ord.peak (k+1))) := by
  let b := triple (k+1)
  let c := flagged atFour
  let d := Column.snoc .nil 4 (.snoc .nil (bare 5))
  have u := twice_height k
  have v := u.head (show Raw.Step (b.snoc (c.snoc 3 atFour)) _ from
    ⟨by simp,1,LetterHeight.special b .nil 2 atFour 2 (by decide)⟩)
  have w := v.head (show Raw.Step (b.snoc (c.snoc 3 .nil)) _ from
    ⟨by simp,1,by rw [Raw.fs,Raw.run];rfl⟩)
  have t := w.head (show Raw.Step ((b.snoc c).snoc d) _ from
    ⟨by simp,2,by
      simp [Raw.fs,Raw.run,locate,splice,b,c,triple,flagged,bare,duo,TBMS.Native.one,Expr.columns,Column.entries,
        Expr.ofColumns,Ord.slot,retain];rw [replace,fixed0];rfl⟩)
  have a := (R4Prefix.head_bare (x:=.snoc .nil (bare 5)) (c:=.nil) (p:=4)
    (R4Prefix.generated (gen _) t) (List.prefix_refl _)).trans t
  have o := a.head (show Raw.Step ((b.snoc c).snoc (.snoc .nil 3 (.snoc .nil (bare 5)))) _ from
    ⟨by simp,1,by
      simp [Raw.fs,Raw.run,locate,splice,b,c,triple,flagged,bare,duo,TBMS.Native.one,Expr.columns,Column.entries,
        Expr.ofColumns,Ord.slot,retain];rw [replace,fixed0];rfl⟩)
  obtain ⟨y,f,_⟩ := of_path ((R4Prefix.head_bare (x:=.snoc .nil (bare 5)) (c:=.nil) (p:=3)
    (R4Prefix.generated (gen _) o) (List.prefix_refl _)).trans o)
  exact fromColumn (x:=Ord.peak (k+1)) (by decide : 0 < 2) (by rw [Ord.code_peak,Expr.columns,Ord.Jcols];rfl)
    (c:=c) (by rw [Ord.code_peak,Expr.columns,Ord.Jcols];rfl) (v:=atFour) (List.prefix_refl _) (z:=y)
    (by rw [f,Ord.code_peak,Ord.codeJ,Ord.node_eq];rfl) rfl

theorem eightCap (K : ℕ) : Cap (K+1) (Powers.key .eight (K+1)) := by
  change Cap _ (Powers.shift K (Beyond.eightAt K))
  rw [Beyond.eight_raw]
  exact ⟨high (n:=8) (by omega) (by omega) (eight_peak (K+1))
    (OmegaY.Normalization.Scale.Addr.tip_left _ (by decide : 2 < 4) _ _).le,bandCap (s:=eight (K+1)) (K+1) 1⟩

theorem nineCap (K : ℕ) : Cap (K+1) (Powers.key .nine (K+1)) := by
  change Cap _ (Powers.shift K (Beyond.nineAt K))
  rw [Beyond.nine_raw]
  exact ⟨high (n:=9) (by omega) (by omega) (nine_peak (K+1))
    (OmegaY.Normalization.Scale.Addr.tip_left _ (by decide : 2 < 4) _ _).le,heightCap (s:=R5Series.nine (K+1)) K⟩

theorem eightLimit (K : ℕ) : At (K+1) (peak (Powers.key .eight (K+1))) (ceilingE (Higher.M K)) := by
  have g := limits (K:=K) (a:=Higher.M K) (.inl rfl)
  exact (eightCap K).rank (At.key (Powers.at_eight K) g.2.1) (g.2.2.1.trans (ltJ _))

theorem nineLimit (K : ℕ) : At (K+1) (peak (Powers.key .nine (K+1))) (ceilingE (Beyond.N K)) := by
  have g := limits (K:=K) (a:=Beyond.N K) (.inr rfl)
  exact (nineCap K).rank (At.key (Powers.at_nine K) g.2.1) (g.2.2.1.trans (ltJ _))

end R5Global.Layers.ELimit

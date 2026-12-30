import R5ELimitIter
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

open Level (root)

def Mark (w : List ℕ) := let v := w.dropLast.dropLast
  2 < v.length ∧ LastY v ∧ w = v ++ [4,5]

def MarkB (K : ℕ) (f : Forest) := 0 < (prev f).cols.length ∧ LastB (prev f) ∧ (prev f) < (stamp K).2 ∧
    f = (peak ([],prev f)).2

instance (w : List ℕ) : Decidable (Mark w) := by unfold Mark;dsimp;infer_instance
instance (K : ℕ) (f : Forest) : Decidable (MarkB K f) := by unfold MarkB;infer_instance

theorem mark (b : Inner K p) (h : LastY p.1) : Mark (peak p).1 := by
  change Mark (p.1 ++ [4,5]);unfold Mark;rw [back];exact ⟨(Figure.Gate.Zero.lower b.1).1,h,rfl⟩

theorem marked (a : Inner K (raw s x)) (h : Mark s.val.val) :
    ∃ t y, Inner K (raw t y) ∧ LastY t.val.val ∧ y.val.val < (stamp K).2 ∧
      raw s x = peak (raw t y) ∧ R x = ceilingE (R y) := by
  obtain ⟨l,d,e⟩ := h
  let w := s.val.val.dropLast.dropLast
  have c : w.length ≤ s.val.val.length := by unfold w;simp;omega
  obtain ⟨t,y,b,f,z⟩ := Figure.Gate.Zero.prefix_short a.1 l c
  change t.val.val = s.val.val.take w.length at f
  change s.val.val = w ++ [4,5] at e
  rw [e,List.take_left] at f
  have v : LastY t.val.val := f.symm ▸ (show LastY w from d)
  have i := (Beyond.inner b).mpr (z.trans_lt ((Beyond.inner a.1).mp a))
  obtain ⟨_,q,r⟩ := door (cert i v.1)
  have j0 := r.eq ▸ (cert i v.1).top
  have m : R q < R x := (Figure.Nest.rank_lt _ _).mpr ((j0.lt a.1.1).mp (by
    have u := congrArg Prod.fst r.eq
    change t.val.val ++ [4] = _ at u
    rw [← u,f];change w ++ [4] < s.val.val;rw [e];exact List.Lex.append_left _ (.cons .nil) _))
  have j : epsilonAbove (R y) < J K := r.rank.symm.trans_lt (m.trans ((Beyond.inner a.1).mp a))
  have k : R y < root K := by
    rw [J,entry_rank (by omega)] at j
    exact lt_of_not_ge fun g => j.not_ge (epsilonAbove_le (g.trans_lt (epsilonAbove_lt _)) (epsilonAbove_fixed _))
  obtain ⟨_,_,u,g,r0,_⟩ := address i v (below k)
  have p : raw s x = peak (raw t y) := by
    have m0 : (raw s x).1 = (peak (raw t y)).1 := by change s.val.val = t.val.val ++ [4,5];rw [f,e]
    rw [u] at m0 ⊢;exact Prod.ext m0 ((a.1.1.equal g.1.1).mp m0)
  obtain ⟨rfl,rfl⟩ := Figure.Nest.raw_inj (p.trans u)
  exact ⟨_,_,i,v,(Figure.Nest.rank_lt _ _).mp (k.trans_eq (base_eq K).symm),p,r0⟩

theorem unpeak (p : Data) : prev (peak p).2 = p.2 := by
  obtain ⟨_,⟨_⟩⟩ := p
  simp only [prev,peak,BTBMS.Tree.cols,show ∀ a b : BTBMS.Column, [a,b] = [a] ++ [b] from fun _ _ => rfl,
    ← List.append_assoc,List.dropLast_concat]

theorem markB (b : Inner K (raw t y)) (d : LastY t.val.val) (l : y.val.val < (stamp K).2) :
    MarkB K (peak (raw t y)).2 := by
  rw [MarkB,unpeak]
  have z := b.1.1.positive;rw [Figure.Nest.Floor.wide] at z
  exact ⟨z,(last_iff b).mp d,l,rfl⟩

theorem mark_iff (a : Inner K (raw s x)) : Mark s.val.val ↔ MarkB K x.val.val := by
  constructor
  · intro h
    obtain ⟨_,_,b,d,l,e,_⟩ := marked a h
    change MarkB K (raw s x).2;rw [e];exact markB b d l
  rintro ⟨n,d,l,e⟩
  have f : R4Validity.enc x.val.val = ((R4Validity.enc (prev x.val.val)).snoc duo).snoc
      (bare ((prev x.val.val).cols.length+1)) := by
    apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
    have u := congrArg (fun v => (R4Validity.enc v).columns) e
    change _ = Figure.cols (peak ([],prev x.val.val)) at u
    rw [u,cols,Figure.Nest.Floor.wide,TBMS.Native.Expr.columns,TBMS.Native.Expr.columns,List.append_assoc];rfl
  obtain ⟨y,k,w⟩ := R5PointAnchor.of_path (x:=x) (b:=R4Validity.enc (prev x.val.val))
    (R4Prefix.columns (R5PointAnchor.gen x) (by rw [code,f,TBMS.Native.Expr.columns,TBMS.Native.Expr.columns,List.append_assoc];exact ⟨_,rfl⟩))
  have u := R4Validity.enc_injective k
  rw [← u] at n d l
  have j : 0 < R y := Ordinary.positive (Level.clean.mp d.1)
  obtain ⟨t,b,_⟩ := Figure.Gate.represent j (w.trans_lt ((Figure.Nest.rank_lt _ _).mpr a.1.2))
  have i := (Beyond.inner b).mpr (w.trans_lt ((Beyond.inner a.1).mp a))
  have z := (last_iff i).mpr d
  have q := valid i z l
  have m : (raw s x).2 = (peak (raw t y)).2 := by rw [← u] at e;exact e
  change Mark (raw s x).1;rw [(a.1.1.equal q.1.1).mpr m];exact mark i z

theorem double (m : Inner K (raw s x)) (h : Limit (R x)) : ¬ Mark s.val.val ↔ Double (R x) := by
  constructor
  · intro d;by_contra k
    obtain ⟨a,t,l,u⟩ := previous h k
    obtain ⟨v,y,rfl,f⟩ := Short.exists K t.base.pos (l.trans ((Figure.Nest.rank_lt _ _).mpr m.1.2))
    have r := (Beyond.inner m.1).mp m
    have j := (Beyond.inner f).mpr (l.trans r)
    have z := (start j).mpr t
    obtain ⟨w,q,e,b,r0,_⟩ := address j z (u.trans_lt r)
    obtain rfl := Figure.Gate.Anchor.eq_rank (r0.trans u)
    have i : (raw s q).1 = (raw w q).1 := (m.1.1.equal b.1.1).mpr rfl
    exact d (by change Mark (raw s q).1;rw [i,← e];exact mark j z)
  intro d k
  obtain ⟨_,_,_,_,_,_,r⟩ := marked m k
  exact (d.2 _ ((gt _).trans_eq r.symm)).ne r.symm

end R5Global.Layers.ELimit

import R5SeriesFigureZeroTotal

/-! 正父号单出口之后，沿先前公开的父列下降。弱词长度和普通宽度各自处理。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Series.Figure.Gate.Fall
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code bare)
open R5WReselectReview (Cut)
open R5Global.Level (Slice)
open R5Global.Power (down real_down pre)
open Grid (Trace Stamp dbl)
open Layer (Points)
noncomputable section
variable {K j r a u v m z : ℕ} {A B : Table} {x : Cut} {cs : List TBMS.Native.Column}
  {P : Points} {h : Addr} {c : TBMS.Native.Column}

structure Over (K : ℕ) (A B : Table) : Prop where
  slice : Slice K A
  size : A.n = B.n+1
  front : A.take B.n = B

theorem Over.lower (s : Over K A B) (p : A.Peak B.n h a) (l : 2 ≤ a) : Over K p.down B :=
  ⟨⟨real_down s.slice.real s.size p,by rw [pre p (l.trans p.left.le),s.slice.base],
    down s.slice.attached p l⟩,p.down_n,(pre p le_rfl).trans s.front⟩

theorem Over.same (s : Over K A B) (w : a < B.n) : ∀ {h i}, B h i a ↔ A h i a := by
  intro h i
  exact (congrArg (fun D : Table => D h i a) s.front.symm).to_iff.trans (take_same _ _ w)

def Single (K : ℕ) (B : Table) (cs : List TBMS.Native.Column) (a u : ℕ) :=
  ∃ A : Table, ∃ x : Cut, Over K A B ∧ A.Peak B.n G a ∧ (code x).columns = cs ++ [R5PointAnchor.bare (u+1)]

def Double (K : ℕ) (B : Table) (cs : List TBMS.Native.Column) (r m v z : ℕ) :=
  ∃ A : Table, ∃ x : Cut, Over K A B ∧ Stamp A B.n r m ∧ (code x).columns = cs ++ [dbl v z]

theorem front_column (f : Grid.repeatable cs u c x) : ∃ t : Cut, (code t).columns = cs ++ [c] := by
  let b := TBMS.Native.Expr.ofColumns (cs ++ [c])
  have k : b.columns = cs ++ [c] := TBMSY.Band.list_columns _
  have y : b.columns <+: (code (child x 1)).columns := by
    rw [k,f.2,Grid.splice];exact List.prefix_append _ _
  obtain ⟨t,m,_⟩ := R5PointAnchor.of_path (R4Prefix.columns (R5PointAnchor.gen _) y)
  exact ⟨t,by rw [m,k]⟩

theorem Single.pop (s : Single K B cs a u) (t : Trace B cs P) (w : P a u) (l : 2 < a) :
    ∃ r m v z, P r v ∧ P m z ∧ r < a ∧ Double K B cs r m v z := by
  obtain ⟨A,x,k,p,e⟩ := s
  obtain ⟨_,_,r,m,v,z,f,d,h,b,u1,u2⟩ := ((t.info w).2.2).resolve_left (fun g => l.ne' g.1)
  obtain ⟨y,c⟩ := front_column (Grid.bare_repetition e b u1 u2)
  exact ⟨_,_,_,_,d,h,Table.lt f.low,_,_,k.lower p l.le,Stamp.pop p (f.same (k.same p.left)),c⟩

theorem Double.reduce (s : Double K B cs r a v u) (t : Trace B cs P) (w : P a u) (l : 2 < a) :
    ∃ m z, P m z ∧ m < a ∧ Double K B cs r m v z := by
  obtain ⟨A,x,k,p,e⟩ := s
  obtain ⟨_,_,i,m,j,z,f,_,h,b,_,u2⟩ := ((t.info w).2.2).resolve_left (fun g => l.ne' g.1)
  obtain ⟨y,c⟩ := front_column (Grid.dbl_repetition e b u2)
  exact ⟨_,_,h,Table.lt f.high,_,_,k.lower p.peak l.le,p.reduce (f.same (k.same p.peak.left)),c⟩

theorem Double.drop (s : Double K B cs r 2 v 0) : Single K B cs r v := by
  obtain ⟨A,x,k,p,e⟩ := s
  obtain ⟨y,rfl⟩ := k.slice.real
  have f : Digit.Base y.val := fun {_ _} b => (k.slice.cross (by decide : 0 < 1) (Table.lt b) le_rfl b).1
  obtain ⟨z,b⟩ := All.erase_ordinary (x:=x) (j:=cs.length) (by rw [e,List.length_append];rfl)
    (r:=v) (m:=0) (by rw [e,List.getElem?_concat_length])
  rw [e,List.take_left] at b
  exact ⟨_,_,k.lower p.peak le_rfl,All.bottom f p,b⟩

theorem Double.flatten (s : Double K B cs r a v u) (t : Trace B cs P) (w : P a u) :
    Double K B cs r 2 v 0 ∧ P 2 0 := by
  induction a using Nat.strong_induction_on generalizing u with
  | h a ih =>
    rcases (t.info w).2.2 with ⟨rfl,rfl⟩|⟨l,_⟩
    · exact ⟨s,w⟩
    obtain ⟨m,_,b,h,d⟩ := s.reduce t w l
    exact ih m h d b

theorem Single.flatten (s : Single K B cs a u) (t : Trace B cs P) (w : P a u) (l : 2 < a) :
    Double K B cs 2 2 0 0 ∧ P 2 0 := by
  induction a using Nat.strong_induction_on generalizing u with
  | h a ih =>
    obtain ⟨r,m,v,z,d,h,b,k⟩ := s.pop t w l
    obtain ⟨f,q⟩ := k.flatten t h
    rcases (t.info d).2.2 with ⟨rfl,rfl⟩|⟨o,_⟩
    · exact ⟨f,q⟩
    exact ih _ b f.drop d o

end
end R5Series.Figure.Gate.Fall

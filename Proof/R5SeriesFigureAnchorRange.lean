import R5SeriesFigureAnchorSucc

/-! 目标在两个相邻像之间时，两侧一定各有下一个原始符号，而且同时跌破出口的界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Series.Figure.Gate
open R5PointAnchor (code child bare)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Translator (EqualRank)
open Affine (num)
open TBMS.Native (columnCmp)
variable {K j r i h : ℕ} {p q s t : Data}

structure Rest (r h : ℕ) (s p : Data) : Prop where
  left : p.1.take s.1.length = s.1
  right : (cols p).take (width s) = cols s
  word : s.1.length < p.1.length
  digit : num p.1 s.1.length < h
  width : Figure.width s < Figure.width p
  col : ∃ c, (cols p)[Figure.width s]? = some c ∧ columnCmp c (bare (r+1)) = .lt

theorem between (b : EqualRank s.1 s.2) (e : EqualRank p.1 p.2) (u : EqualRank t.1 t.2)
    (l : s.2 < p.2) (d : p.2 < t.2) (a : t.1 = s.1 ++ [h])
    (f : cols t = cols s ++ [bare (r+1)]) : Rest r h s p := by
  have l' := (lt b e).mpr l
  have d' := (lt e u).mpr d
  have v : p.1.take s.1.length = s.1 := by
    have m := All.take_le d'.le s.1.length
    have k := All.take_le l'.le s.1.length
    rw [a,List.take_left] at m;rw [List.take_length] at k
    exact m.antisymm k
  have w : s.1.length < p.1.length := lt_of_not_ge fun z => l'.ne (v.symm.trans (List.take_of_length_le z))
  have y : t.1.length = s.1.length+1 := by rw [a,List.length_append];rfl
  have k := All.deficit (t:=t.1) w (by omega) (by rw [a,List.take_left,v]) d'.le
    (by rw [← y,List.take_length];intro m;exact d'.not_ge (m ▸ pre_le p.1 t.1.length))
  rw [a] at k
  have eqn : num (s.1 ++ [h]) s.1.length = h := by rw [num,List.getElem?_concat_length];rfl
  rw [eqn] at k
  have q : (cut t (width s)).2 = s.2 := by
    apply All.cols_inj (p:=cut t (width s)) (q:=s)
    rw [cols_cut,f,Figure.width,List.take_left]
  have g : (cut p (width s)).2 = s.2 := ((All.cut_le d.le _).trans_eq q).antisymm
    ((All.full s le_rfl).symm.trans_le (All.cut_le l.le _))
  have z : (cols p).take (width s) = cols s := by
    rw [← cols_cut];exact congrArg (fun x => (R4Validity.enc x).columns) g
  have ww : width s < width p := lt_of_not_ge fun x => l.ne (g.symm.trans (All.full p x))
  let c := (cols p)[width s]'ww
  have m : (cols p)[width s]? = some c := List.getElem?_eq_getElem ww
  exact ⟨v,z,w,k,ww,c,m,last (by rw [f,Figure.width,List.take_left];exact z) m
    (by rw [f,Figure.width,List.getElem?_concat_length])
    (by rw [f,Figure.width,List.length_append];rfl) ((All.prior_iff _ _).mpr d)⟩

theorem Window.sectional (a : Window K j r p q) (e : EqualRank p.1 p.2) (g : 0 < r) :
    Occupied K j r q p ∨ ∃ s, Occupied K j r q s ∧ Rest r (num q.1 (r+2)+1) s p := by
  obtain ⟨y,x,rfl,u⟩ := anchor a.roof g
  obtain ⟨lo,hi⟩ := a.ord e
  obtain ⟨t,et⟩ : ∃ t : Cut, t.val.val = p.2 := by obtain ⟨_,t,_,b,_⟩ := e;exact ⟨_,b⟩
  rw [flat,if_pos g,← et] at lo
  rw [← et] at hi
  obtain ⟨z,l,d,b,c,v⟩ := u.minimal ((Nest.rank_lt _ _).mpr hi) lo
  rcases v with rfl|⟨k,w,f,i,o,m,i0⟩
  · obtain ⟨v,s,h,_⟩ := u.put d l c
    have h' : EqualRank (raw v b).1 (raw v b).2 := ⟨_,_,rfl,rfl,h.rank⟩
    have eq : raw v b = p := Prod.ext ((h'.identify e).mpr et) et
    exact .inl (eq ▸ s)
  obtain ⟨v,t',s,h,n,b'⟩ := u.sequential d l c f o i0
  right
  exact ⟨_,s,between (s.matched a.roof g).rank e (t:=raw t' b) h
    (((Nest.rank_lt _ _).mp m).trans_eq et) (et.symm.trans_lt ((Nest.rank_lt _ _).mp k)) n b'⟩

end R5Series.Figure.Gate

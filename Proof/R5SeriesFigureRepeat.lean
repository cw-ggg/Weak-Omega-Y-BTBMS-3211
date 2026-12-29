import R5SeriesFigureTranslate
import R5SeriesFigureDecode

/-! 第二父号为 0 的普通双头在弱侧形成重复块。先证相邻两个下标之间的列平移。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5Series.Figure.Affine
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (Expr)
open Grid (Stamp)
open OneY.Normalization (push)
variable {A : Table} {d e x a j r n i : ℕ} {p : Data} {s t : Expr}

theorem copy (q : Stamp A x r 2) (z0 : 2 < r) (c : Cross A 2 1) (b : Linked A 2 A.n)
    (hs : code s = term q.peak n) (ht : code t = term q.peak (n+1)) (u : 2 ≤ i) (w : i < len s) :
    num s.val i + num t.val x = num t.val (i-2+x) + num s.val 2 := by
  rcases u.eq_or_lt with rfl|z
  · rw [Nat.sub_self,Nat.zero_add,Nat.add_comm]
  have l := q.peak.left
  have c' : Cross (term q.peak n) 2 x := fun ⦃_ _ _⦄ u v y =>
    ⟨(c.next q.peak le_rfl n u v y).1,by omega⟩
  have d' : Cross (term q.peak (n+1)) x 2 := by
    intro g j k u v y
    rcases lt_or_ge j 2 with a|a
    · exact ⟨(c.next q.peak le_rfl _ a (l.le.trans v) y).1,by decide⟩
    exact ⟨(q.basic.bound a (first_link q.peak v u y a)).1,by decide⟩
  have f : Maps 2 x (code s) (code t) (code s).n := by
    rw [hs,ht]
    intro g j k s b y
    rw [mv_shift l.le s,mv_shift l.le (s.trans (lt y).le),mv_slide c' y s l.le]
    exact (periodic q.peak n).carry b y
  have g : Maps x 2 (code t) (code s) (code t).n := by
    rw [hs,ht]
    intro g i j s b y
    have t := s.trans (lt y).le
    apply (periodic q.peak n).reflect
    · rw [term_n] at b ⊢;unfold border at *;rw [Nat.succ_mul] at b;unfold mv;split <;> omega
    rw [mv_unshift l.le s,mv_unshift l.le t,mv_slide_rev d' y s l.le]
    exact y
  have s' : q.peak.down G 2 x := by
    have e := q.basic
    exact (q.peak.right_iff le_rfl).mpr ⟨Table.trans (b z0 ((lt e.site).trans q.peak.bound))
      ((q.peak.right_iff e.lower).mp e.site).1 le_rfl,Grid.GH⟩
  have h : code s G 2 i := by
    rw [← code_n,hs] at w
    rw [hs]
    exact links q.peak (by decide) s' (fun {_} u v => b u (v.trans q.peak.bound)) n z w
  have o := translate (by rw [hs];exact c') (by rw [ht];exact d') f g (by decide) (by omega) h
  rw [mv,if_neg u.not_gt] at o;exact o

theorem parent_copy (l : Last j p) (n : ℕ) (u : 2 ≤ i) (w : i < (next p n).1.length) :
    num (next p n).1 i + num (next p (n+1)).1 (j+2) =
    num (next p (n+1)).1 (i-2+(j+2)) + num (next p n).1 2 := by
  obtain ⟨K,b⟩ := l.path
  obtain ⟨y,x,rfl,v⟩ := b.good
  have a := l.wide
  have q := l.len
  change (R5PointAnchor.code x).columns.length = j+1 at q
  obtain ⟨r,m,h,t,u',e⟩ := v.atCol (j:=j) (by omega) (by omega)
  have f := l.mark
  change (R5PointAnchor.code x).columns[j]? = _ at f
  rw [e] at f
  cases f
  have len : (board y).n = j+2+1 := by rw [v.len,q]
  obtain ⟨_,t,_⟩ := v.trace
  rw [raw_next] at w
  rw [raw_next,raw_next]
  exact copy (s:=(OmegaY.PTO.child y n).val) (t:=(OmegaY.PTO.child y (n+1)).val)
    h (by omega) v.cross t.chain (native y len h.peak n) (native y len h.peak (n+1)) u w

theorem size (l : Last j p) (n : ℕ) : (next p n).1.length = (n+1)*j+2 := by
  cases n with
  | zero =>
    obtain ⟨_,b⟩ := l.path
    rw [l.zero,cut,List.length_take,b.good.len,l.len,Nat.zero_add,one_mul];omega
  | succ n => exact (l.weak n).1

theorem header (l : Last j p) (n : ℕ) : (next p n).1.take (j+2) = p.1.take (j+2) := by
  cases n with
  | zero => rw [l.zero,cut,List.take_take,min_self]
  | succ n =>
    have t := size l (n+1)
    rw [Nat.succ_mul] at t
    have r : ((next p (n+1)).1.take (j+2)).length = j+2 := by rw [List.length_take];omega
    have z := congrArg (List.take (j+2)) (l.weak n).2
    rw [undoY,List.take_append_of_le_length r.ge] at z
    rw [List.take_of_length_le r.le] at z;exact z

theorem two (l : Last j p) (n : ℕ) : num (next p n).1 2 = 2 := by
  have e := l.wide
  obtain ⟨K,b⟩ := l.path
  rw [← num_take _ (by omega : 2 < j+2),header l, num_take _ (by omega : 2 < j+2),
    ← num_take _ (by decide : 2 < 5),Digit.char_header b];rfl

theorem shifted_root (l : Last j p) (n : ℕ) : num p.1 (j+2) = num (next p (n+1)).1 (j+2) + 1 := by
  have t := size l (n+1)
  rw [Nat.succ_mul] at t
  have u : ((next p (n+1)).1.take (j+2)).length = j+2 := by rw [List.length_take];omega
  have z := congrArg (fun s => num s (j+2)) (l.weak n).2
  change num (undoY _ _) _ = num _ _ at z
  rw [undoY,num,List.getElem?_append_right u.le,u,Nat.sub_self] at z
  exact z.symm

end R5Series.Figure.Affine

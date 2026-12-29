import R5SeriesFigurePlus

/-! 从普通双头的第二父号直接读取差分。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5Series.Figure.Digit
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (Expr)
open Grid (Stamp)

def parent (x : BTBMS.Forest) (j : ℕ) := top ([],x) j

def height (x : BTBMS.Forest) : ℕ → ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ f j => if j=0 then 0 else f (parent x j)+1)

def jump (x : BTBMS.Forest) (i : ℕ) := height x i (parent x i)+2

variable {u i j m K f : ℕ} {s : Expr} {x : BTBMS.Forest} {p : Data}

theorem hzero (x : BTBMS.Forest) (f : ℕ) : height x f 0 = 0 := by cases f <;> rfl

theorem hsucc (x : BTBMS.Forest) (f : ℕ) (u : 0 < m) :
    height x (f+1) m = height x f (parent x m)+1 := by
  change (if m=0 then 0 else _)=_; rw [if_neg u.ne'];rfl

theorem parent_eq (p : Data) (j : ℕ) : parent p.2 j = top p j := rfl

theorem down {h : Addr} (w : len s = u+1+1) (q : (code s).Peak (u+1) h m) :
    ∃ t : Expr, len t = u+1+1 ∧ code t = q.down ∧ s.val[u]? = t.val[u]? ∧
      s.val[u+1]? = t.val[u+1]?.map (·+1) := by
  obtain ⟨n,e⟩ := split_word w
  let b := s.val.take (u+1)
  have l : b.length = u+1 := by unfold b;rw [List.length_take];unfold len at w;omega
  change s.val = b ++ [n+1] at e
  cases n with
  | zero =>
    have z := at_one e
    rw [l] at z;exact (z q.bit).elim
  | succ n =>
    let t := snoc (OmegaY.Expansion.Dynamics.take s (u+1))
      (show 0 < b.length by omega) n
    have r : t.val = b ++ [n+1] := rfl
    obtain ⟨a,k,z,v⟩ := lower_code (front:=b) (last:=n+1+1) e (by omega) r
    have q0 : (code s).Peak b.length h m := by rw [l];exact q
    obtain ⟨rfl,rfl⟩ := z.unique q0
    refine ⟨t,by unfold len;rw [r,List.length_append,l];rfl,?_,?_,?_⟩
    · rw [← v];congr 1
    · rw [e,r,List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
    rw [e,r,List.getElem?_append_right l.le,List.getElem?_append_right l.le,l,Nat.sub_self];rfl

def Branch (s : Expr) (x : BTBMS.Forest) (u : ℕ) := ∀ {i : ℕ}, 2 ≤ i → i+2 ≤ u →
  ∃ r, Stamp (code s) (i+2) r (parent x i+2) ∧ Public (parent x i)

theorem Branch.same {t : Expr} (b : Branch s x u) (g : Same (code t) (code s) (u+1)) :
    Branch t x u := by
  intro i v h
  obtain ⟨r,a,l⟩ := b v h
  exact ⟨r,a.same (g (by omega : i+2 < u+1)).symm,l⟩

def Base (s : Expr) := ∀ ⦃g i⦄, code s g i 2 → g = G

theorem root_step (a : Base s) (q : Stamp (code s) (u+1) u 2) :
    q.peak.down.Peak (u+1) G u := by
  refine ⟨q.basic.site,?_⟩
  intro g i l
  have b := lt l
  refine ⟨?_,fun _ => by omega⟩
  rcases lt_or_ge i 2 with v|v
  · exact (a ((q.peak.left_iff v).mp l)).le
  exact (q.basic.bound v l).1.le

theorem Branch.of_reach {y : OmegaY.Expansion.Dynamics.GeneratedExpr} {z : R5WReselectReview.Cut}
    (a : Reach K (raw y z)) (v : Shape K (board y) (R5PointAnchor.code z).columns)
    (l : 3 ≤ i) (w : i < width (raw y z)) :
    Stamp (board y) (i+2) (i+1) (parent z.val.val i+2) ∧ Public (parent z.val.val i) ∧
      Branch y.val z.val.val (i+1) ∧ Base y.val := by
  obtain ⟨r,m,c,_,b,e⟩ := v.atCol (j:=i) (by omega) w
  have h := a.adjacent l w
  change (R5PointAnchor.code z).columns[i]? = some (Grid.dbl (i-1) (parent z.val.val i)) at h
  have o : r = i-1 ∧ m = parent z.val.val i := by
    simpa [Grid.dbl,R5PointAnchor.bare] using e.symm.trans h
  obtain ⟨rfl,d⟩ := o
  rw [show i-1+2=i+1 by omega,d] at c
  rw [d] at b
  refine ⟨c,b,?_,fun {_ _} e => (v.cross (lt e) le_rfl e).1⟩
  intro j r g
  obtain ⟨k,m,f,_,y',e⟩ := v.atCol r (by change j < width (raw y z);omega)
  have t : parent z.val.val j = m := top_dbl (p:=raw y z) e
  rw [t];exact ⟨_,f,y'⟩

end R5Series.Figure.Digit

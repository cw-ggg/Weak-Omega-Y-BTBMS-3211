import R5SeriesFigureStemsStrict

/-! 允许第一父号越过任意多列。末数等于第一父号处的值再加第二父号链长和二。 -/
set_option autoImplicit false
set_option maxHeartbeats 880000
namespace R5Series.Figure.All
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open Grid (Stamp dbl)
open Digit (height hzero hsucc jump Branch Base parent parent_eq)
open Affine (num num_take)
variable {s : Expr} {p q : Data} {K j i n f r m d u : ℕ} {x : BTBMS.Forest}

def first (x : BTBMS.Forest) (i : ℕ) := match (cols ([],x))[i]? with
  | some (.snoc (.snoc _ (r+1) _) _ _) => r
  | _ => 0

theorem left_dbl (e : (cols p)[i]? = some (dbl r m)) : first p.2 i = r := by
  rw [first,show cols ([],p.2) = cols p from rfl,e];rfl

theorem bottom (a : Base s) (q : Stamp (code s) i u 2) : q.peak.down.Peak i G u := by
  refine ⟨q.basic.site,?_⟩
  intro g j l
  rcases lt_or_ge j 2 with v|v
  · have := q.order;exact ⟨(a ((q.peak.left_iff v).mp l)).le,fun _ => by omega⟩
  exact ⟨(q.basic.bound v l).1.le,fun _ => (q.basic.bound v l).2⟩

theorem initial (w : len s = i+1) (q : Stamp (code s) i u 2) (b : Base s) :
    num s.val i = num s.val u + 2 := by
  obtain ⟨t,w',e,g,h⟩ := Affine.reduce w q.peak
  have v := q.order
  rw [h,Affine.base w' (by omega : 0 < u) (by rw [e];exact bottom b q),g _ (lt q.low)]

theorem distance (w : len s = i+1+1) (q : Stamp (code s) (i+1) u (m+2))
    (a : Public m) (v : Branch s x i) (b : Base s) (l : m ≤ f) :
    num s.val (i+1) = num s.val u + (height x f m + 2) := by
  induction f generalizing s m with
  | zero =>
    obtain rfl : m=0 := by omega
    rw [hzero];exact initial w q b
  | succ f ih =>
    rcases a with rfl|a
    · rw [hzero];exact initial w q b
    obtain ⟨t,w',e,g,h⟩ := Affine.reduce w q.peak
    have d : m+2 ≤ i := Nat.le_of_lt_succ (lt q.high)
    obtain ⟨r,z,o⟩ := v a d
    have q' := q.reduce z
    have e' : Same (code t) (code s) (i+1) := by rw [e];exact q.peak.down_same
    rw [← e] at q'
    have r' := lt z.high
    have b' : Base t := fun {_ _} h => b ((e' (by omega : 2 < i+1)).mp h)
    have ih' := ih w' q' o (v.same e') b' (by omega)
    rw [h,ih',g _ (lt q.low),hsucc _ _ (by omega : 0 < m)]
    omega

theorem column (g : Good K p) (l : 2 ≤ i) (w : i < width p) :
    let r := first p.2 i
    let m := parent p.2 i
    r < i ∧ Public r ∧ Public m ∧ m ≤ r ∧ (cols p)[i]? = some (dbl r m) := by
  obtain ⟨y,z,rfl,t⟩ := g
  obtain ⟨r,m,u,a,b,e⟩ := t.atCol l w
  have f : (cols (raw y z))[i]? = _ := e
  have h := lt u.low
  have d := u.order
  dsimp only
  rw [left_dbl f,parent_eq,top_dbl f];exact ⟨by omega,a,b,by omega,f⟩

theorem formula (a : Good K p) (l : 2 ≤ i) (w : i < width p) :
    num p.1 (i+2) = num p.1 (first p.2 i+2)+jump p.2 i := by
  have g := a.len
  obtain ⟨y,z,rfl,v⟩ := a
  obtain ⟨r,m,c,_,b,e⟩ := v.atCol l w
  have t : Branch y.val z.val.val (i+1) := by
    intro j r h
    obtain ⟨k,m,f,_,y',e⟩ := v.atCol r (by change j < width (raw y z);omega)
    rw [show parent z.val.val j = m from top_dbl (p:=raw y z) e];exact ⟨_,f,y'⟩
  have h : Base y.val := fun {_ _} e => (v.cross (lt e) le_rfl e).1
  let s := OmegaY.Expansion.Dynamics.take y.val (i+2+1)
  have u : len s = i+1+1+1 := by
    change (y.val.val.take (i+2+1)).length = _
    change y.val.val.length = _ at g
    rw [List.length_take];omega
  have f : Same (code s) (board y) (i+2+1) := by
    unfold s;rw [code_take];exact take_same _ _
  have k := c.same (f (Nat.lt_succ_self (i+2))).symm
  have t' : Branch s z.val.val (i+1) := t.same (f.restrict (by omega))
  have c' : Base s := fun {_ _} v => h ((f (by omega : 2 < i+2+1)).mp v)
  have w' := lt c.high
  have l' := lt c.low
  have d := distance u k b t' c' (by omega : m ≤ i)
  change num (y.val.val.take (i+2+1)) (i+2) = num (y.val.val.take (i+2+1)) (r+2)+_ at d
  rw [num_take _ (by omega : i+2 < i+2+1),num_take _ (by omega : r+2 < i+2+1)] at d
  rw [left_dbl (p:=raw y z) e,jump,parent_eq,top_dbl (p:=raw y z) e];exact d

def digits (K : ℕ) (x : BTBMS.Forest) : ℕ → List ℕ := Nat.rec (motive:=fun _ => List ℕ)
  (R5PointWeak.A (K+4)) (fun j s => s ++ [num s (first x (3+j)+2)+jump x (3+j)])

def decode (x : BTBMS.Forest) := digits (tierB x) x (x.cols.length-3)

theorem digits_eq (a : Good K p) (w : 3+i ≤ width p) :
    digits K p.2 i = p.1.take (3+i+2) := by
  induction i with
  | zero =>
    obtain ⟨y,z,rfl,v⟩ := a
    have t : OmegaY.Expansion.Dynamics.take y.val 5 = (R5PointWeak.Seam.entry (K+2)).val := by
      apply code_injective;rw [code_take];exact v.beginY
    exact ((congrArg Subtype.val t).trans (R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2))).symm
  | succ i ih =>
    have l := (column a (i:=3+i) (by omega) (by omega)).1
    have h := a.len
    change digits K p.2 i ++ [num (digits K p.2 i) (first p.2 (3+i)+2)+jump p.2 (3+i)] = _
    rw [ih (by omega),num_take _ (by omega),← formula a (by omega) (by omega),
      show 3+(i+1)+2 = 3+i+2+1 by omega, List.take_succ_eq_append_getElem (show 3+i+2 < p.1.length by omega),num,List.getElem?_eq_getElem (by omega)];rfl

theorem decode_eq (a : Good K p) : decode p.2 = p.1 := by
  have l := a.wide
  rw [decode,a.tier.2,← Nest.Floor.wide,digits_eq a (by omega),Nat.add_sub_of_le l,← a.len,List.take_length]

end R5Series.Figure.All

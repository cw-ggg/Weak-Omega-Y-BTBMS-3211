import R5ZFeeTreePlain
import R5ZFeeTreeExample
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Example
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer Cert
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section
open R5ZStableEntryY
open Classical
variable {A : Table} {s : Expr} {i m x y : ℕ}

local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b

def selected (i : ℕ) := (grid i).filter fun a => (grid i).all fun b =>
  decide (b.1 = a.1 → b.2 ≤ a.2)

def paid (i : ℕ) := ((selected i).filter (fun a => decide (a.1 ≤ secondRow))) ++
    ((selected i).filter (fun a => decide (secondRow < a.1))).reverse

def parent (i : ℕ) := [0,0,1,2,3,2,5,6,6][i]?.getD 0

def high (i : ℕ) := [0,0,0,1,2,1,1,2,2][i]?.getD 0

def rank (i : ℕ) := [0,0,0,0,1,0,1,2,2][i]?.getD 0

theorem paid_mem (b : A.bit = Cert.bit grid) (a : Row) : a ∈ paid i ↔ Pays (col A i) a.1 a.2 := by
  have e : a ∈ paid i ↔ a ∈ selected i := by
    simp only [paid,List.mem_append,List.mem_filter,List.mem_reverse,decide_eq_true_eq,←and_or_left]
    exact and_iff_left (le_or_gt _ _)
  rw [e,selected,List.mem_filter,List.all_eq_true]
  refine ⟨fun t => ⟨?_,?_⟩,fun t => ⟨?_,?_⟩⟩
  · rw [col,b];exact t.1
  · intro x y
    rw [col,b] at y
    exact of_decide_eq_true (t.2 (a.1,x) y) rfl
  · have e := t.1;rw [col,b] at e;exact e
  · rintro ⟨g,x⟩ u
    refine decide_eq_true fun eq => t.2 ?_
    change g = _ at eq;subst g
    rw [col,b];exact u

theorem computed (b : A.bit = Cert.bit grid) (l : i < 9) : FeeStar.rows A i = paid i := by
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  have y : ∀ j ∈ List.range 9, (paid j).Pairwise (fun a b => a.1 < b.1) := by decide +kernel
  exact (rows_asc _ _).eq_of_mem_iff (y _ (List.mem_range.mpr l)) fun a => mem_rows.trans (paid_mem b a).symm

theorem shape (l : 2 < i) (t : i < 9) :
    (publicRow,2) ∈ grid i ∧ (paid i).map Prod.snd = List.replicate (high i+2) (parent i) := by
  have p : ∀ j ∈ List.range' 3 6, (publicRow,2) ∈ grid j ∧
      (paid j).map Prod.snd = List.replicate (high j+2) (parent j) := by decide +kernel
  exact p _ (List.mem_range'_1.mpr (by omega))

theorem plain (b : A.bit = Cert.bit grid) (z : A.n = 9) : Plain A := by
  constructor
  · intro g x j u
    have e := Table.bound u
    rw [b] at u
    have t : ∀ j ∈ List.range 9, ∀ a ∈ grid j, a.1.deg = 0 := by decide +kernel
    exact t _ (List.mem_range.mpr (by omega)) (g,x) u
  intro i l k
  obtain ⟨c,r⟩ := shape l (by omega : i < 9)
  refine ⟨by rw [b];exact c,parent i,?_⟩
  intro g x p
  have y : x ∈ (paid i).map Prod.snd := List.mem_map_of_mem ((paid_mem b (g,x)).mpr p)
  rw [r,List.mem_replicate] at y;exact y.2

def pathCount (j : ℕ) := ((List.range j).filter fun x => (grid j).any fun a => a.2 == x).length

theorem depth_value (b : A.bit = Cert.bit grid) (j : ℕ) : depth A j = pathCount j := by
  unfold depth path pathCount
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,List.any_eq_true]
  refine ⟨fun ⟨g,u⟩ => ⟨(g,x),by rw [b] at u;exact u,by simp⟩,?_⟩
  rintro ⟨⟨g,y⟩,u,v⟩
  obtain rfl : y = x := of_decide_eq_true (by simpa using v)
  exact ⟨g,by rw [b];exact u⟩

theorem head (b : A.bit = Cert.bit grid) (z : A.n = 9) (o : A.Ordered) (a : Anchors A)
    (l : 2 < i) (k : i < 9) : headAt A i = bareHead (rank i) (high i-1) := by
  have p : ∀ j ∈ List.range' 3 6, pathCount (parent j) = rank j + 2 ∧ 0 < high j := by decide +kernel
  obtain ⟨w,h⟩ := p i (List.mem_range'_1.mpr (by omega))
  obtain ⟨m,n,t,y⟩ := bare_shape a o ((plain b z).bare a o) l (by omega : i < A.n)
  rw [levels,←rows_parents,computed b k,(shape l k).2,List.map_replicate,depth_value b,w,List.replicate_inj] at t
  obtain rfl : m = rank i := by omega
  rwa [show high i-1 = n by omega]

theorem direct (b : A.bit = Cert.bit grid) (l : 2 < i) (k : i < 9) (d : OY.Direct A m i) : m = parent i := by
  have t : ∀ j ∈ List.range' 3 6, (ground,parent j) ∈ grid j ∧ ∀ a ∈ grid j, a.2 ≤ parent j := by decide +kernel
  obtain ⟨u,v⟩ := t i (List.mem_range'_1.mpr (by omega))
  obtain ⟨g,h⟩ := d.1
  rw [b] at h
  exact le_antisymm (v (g,m) h) (d.2 ⟨ground,by rw [b];exact u⟩)

def heads (x : ℕ) := (List.range' x (ystop word x-x)).map (fun i => bareHead (rank i) (high i-1))

theorem list_eq (e : s.val = word) (b : (code s).bit = Cert.bit grid) (l : 2 < x) (k : x < 9) :
    exposed (code s) x = heads x := by
  have z : len s = 9 := by rw [len,e];rfl
  have v := (code_n _).trans z
  have o := code_order s
  have t := inside (s:=s) (by omega : x < len s)
  rw [(plain b v).exposed_eq o l (by omega),tape,heads,←e,←end_at (ystop_range (by omega : x < len s))]
  apply List.map_congr_left
  intro i h
  have := List.mem_range'_1.mp h
  exact head b v o (relative (by rw [e];rfl)) (by omega) (by omega)

theorem displayed (e : s.val = word) (b : (code s).bit = Cert.bit grid) : Displayed (code s) := by
  have z : len s = 9 := by rw [len,e];rfl
  have v := (code_n _).trans z
  intro x y m a p q w
  have l := a.trans_lt p.1.left
  have l' := a.trans_lt q.1.left
  have u := (Table.bound p.1.choose_spec).trans_eq v
  have u' := (Table.bound q.1.choose_spec).trans_eq v
  have d := (direct b l u p).symm.trans (direct b l' u' q)
  have eq := end_at (ystop_range (s:=s) (by omega : x < len s))
  rw [e,w] at eq
  rw [list_eq e b l u,list_eq e b l' u']
  have t : ∀ i ∈ List.range' 3 6, ystop word i < 9 → parent i = parent (ystop word i) →
      (i = 3 ∧ ystop word i = 5) ∨ (i = 7 ∧ ystop word i = 8) := by decide +kernel
  rw [eq] at u' d ⊢
  rcases t x (List.mem_range'_1.mpr (by omega)) u' d with ⟨rfl,_⟩|⟨rfl,_⟩
  · change [bareHead 0 0,bareHead 1 0,bareHead 2 1,bareHead 2 1] ≤ [bareHead 0 0,bareHead 1 1]
    exact List.cons_le_cons _ (le_of_lt (.rel (bare_step (by decide +kernel))))
  exact le_rfl

theorem from_charges : ∃ s : Expr, s.val = word ∧ Plain (code s) ∧ Displayed (code s) ∧
    FirstFrom (code s) 2 5 1 6 ∧ Review s 5 1 6 publicRow := by
  obtain ⟨s,e,b,r⟩ := real
  have z : (code s).n = 9 := by rw [code_n,len,e];rfl
  have a : s.val.take 3 = [1,2,4] := by rw [e];rfl
  have h := plain b z
  have d := displayed e b
  have f := fail b (code_order _) z r
  have u := plain_order (relative a) (code_order _) h d
  have y := (has (entry 5 publicRow)).mp (show entry 5 publicRow ∈ records (code s) (5+1)
      by rw [r _ (by decide)];decide +kernel)
  have top : SlotMax (code s) (5+1) 5 publicRow := ⟨y.bit,fun ⦃_⦄ k => y.top k⟩
  have p : publicAt (code s) 5 := .inr (by rw [b,Cert.bit];decide +kernel)
  exact ⟨s,e,h,d,f,review a f top public_lt p (scan_iff.mpr u)⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Example

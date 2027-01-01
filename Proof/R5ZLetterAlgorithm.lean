import R5ZLetterCells

/-! 用程序各格的最高标和末位前驱代替分列图中的 Slide。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {A B C : Table} {x a i : ℕ} {J : Addr} {s t : Expr} {d : Word}

structure RowSplit (A B : Table) (a : ℕ) (J : Addr) (x : ℕ) : Prop where
  cut : a < x
  left : A.n = x+1
  width : B.n = x+1+1
  ordered : B.Ordered
  same : B.Same A (a+1)
  init : Slot B a (a+1) (some J)
  early : ∀ {k i}, i < a → (B k i (a+1) ↔ B k i a)
  lower : ∃ h i g j, ∃ p : A.Peak x h i, ∃ q : B.Peak (x+1) g j, Cells p.down q.down a x

theorem RowSplit.unique (u : RowSplit A B a J x) (v : RowSplit A C a J x) : B = C := by
  have b := u.same.trans v.same.symm
  have e : Same B C (a+1+1) := by
    apply b.column
    intro k i l
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|t
    · exact slot_cmp u.init v.init b l
    exact (u.early t).trans ((b (Nat.lt_succ_self _)).trans (v.early t).symm)
  obtain ⟨_,_,_,_,p,q,f⟩ := u.lower
  obtain ⟨_,_,_,_,p',q',g⟩ := v.lower
  obtain ⟨rfl,rfl⟩ := p.unique p'
  have y := u.cut
  have z := (q.down_same.restrict (by omega : a+1+1 ≤ x+1)).trans
    (e.trans (q'.down_same.symm.restrict (by omega)))
  exact q.no_merge q' u.width v.width u.ordered v.ordered
    ((f.same g z y).eq q.down_n q'.down_n)

theorem Split.rows (u : Split A B a J x)
    (f : ∀ {h i g j} (p : A.Peak x h i) (q : B.Peak (x+1) g j),
      p.down.Slide q.down a 1 (x+1) → Slot q.down a (a+1) (some J) → Cells p.down q.down a x) :
    RowSplit A B a J x := by
  obtain ⟨_,_,_,_,p,q,m⟩ := u.lower
  have r : q.down J a (a+1) ↔ B J a (a+1) := q.down_same (Nat.succ_lt_succ u.cut)
  refine ⟨u.cut,u.left,u.width,u.ordered,u.same,⟨u.link,fun _ v => u.cap v⟩,
    fun t => u.early t,_,_,_,_,p,q,f p q m ?_⟩
  exact ⟨r.mpr u.link,fun _ v => u.cap ((q.down_same (Nat.succ_lt_succ u.cut)).mp v)⟩

theorem Split.root_rows (u : Split A B 0 G x) : RowSplit A B 0 G x :=
  u.rows (fun _ _ m k => root_cells m k)

theorem Split.cap_rows (u : Split (code s) B 1 second x) (h : AllHigh s) :
    RowSplit (code s) B 1 second x := by
  apply u.rows
  intro _ _ _ _ p q m k
  have z := u.cut
  have v := (h.pre (by decide : 1 < 2)).mpr (base_peak 0).bit
  have y := one_link h.upper v
  have l := h.cross.active p le_rfl (y z p.bound)
  apply cap_cells m k ((q.down_same (by omega : 1 < x+1)).mpr
    ((u.same (by decide : 1 < 2)).mpr v)) (h.cross.down p l)
  intro j b t
  rcases t.eq_or_lt with rfl|f
  · exact one_down h.upper v p l
  exact (p.down_same f).mpr (y b (f.trans p.bound))

def DirectStrong (s t : Expr) := if 2 ∈ s.val then t.val = fromTwo s.val else
  ∃ x, RowSplit (code s) (code t) 0 G x

def DirectCap (s : Expr) (d : Word) := ∃ (t : Expr) (x : ℕ),
  RowSplit (code s) (code t) 1 second x ∧ d = t.val.drop 2

theorem direct_strong (e : Epsilon s) : DirectStrong s t ↔ OpenStrong s t := by
  unfold DirectStrong OpenStrong
  split
  · rfl
  next m =>
    refine ⟨?_,fun ⟨x,b⟩ => ⟨x,b.root_rows⟩⟩
    rintro ⟨x,b⟩
    obtain ⟨r,⟨j,q⟩,_⟩ := open_exists ⟨e.wide,e.single.2,m⟩
    obtain rfl := Nat.succ.inj (b.left.symm.trans q.left)
    rw [code_injective (b.unique q.root_rows)]
    exact ⟨_,q⟩

theorem direct_cap (u : AllHigh s) : DirectCap s d ↔ Cap s d := by
  refine ⟨?_,fun ⟨v,x,b,y⟩ => ⟨v,x,b.cap_rows u,y⟩⟩
  rintro ⟨v,x,b,rfl⟩
  obtain ⟨_,⟨r,j,q,rfl⟩,_⟩ := cap_total u
  obtain rfl := Nat.succ.inj (b.left.symm.trans q.left)
  rw [code_injective (b.unique (q.cap_rows u))]
  exact ⟨_,_,q,rfl⟩

theorem RowSplit.digits (u : RowSplit (code s) (code t) a J x) :
    ∃ (m n : ℕ) (r v : Expr),
      s.val = s.val.take x ++ [m+2] ∧ r.val = s.val.take x ++ [m+1] ∧
      Cells (code r) (code v) a x ∧
      v.val = t.val.take (x+1) ++ [n+1] ∧ t.val = t.val.take (x+1) ++ [n+2] := by
  obtain ⟨_,_,_,_,p,q,h⟩ := u.lower
  obtain ⟨r,m,b,z,f⟩ := R5Global.last_peak ((code_n _).symm.trans u.left) p
  obtain ⟨v,n,c,y,e⟩ := R5Global.last_peak ((code_n _).symm.trans u.width) q
  rw [b,c] at h
  exact ⟨m,n,r,v,f,z,h,y,e⟩
end R5Z.Letter

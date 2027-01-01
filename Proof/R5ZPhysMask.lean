import R5ZPhysSeries

/-! 保护扫描的有效性。整列完成以后才记入有效表，进入内价时不激活宿主。 -/
set_option autoImplicit false
namespace R5Z.Phys.Protect
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT R5Z.Guard

structure Scope where
  z : ℕ
  live : ℕ → Bool

structure Port where
  x : ℕ
  front : List Key
  upper : Key
  early : Early x (front ++ [upper])
  sorted : Noninc (front ++ [upper])
  high : two < front ++ [upper]

def Port.s (g : Port) := g.front ++ [g.upper]

def Port.lo (g : Port) := (floorLast g.x (0,g.upper)).2

def Port.start (g : Port) : Scope := ⟨g.x+1,(· == g.x)⟩

def Port.gate (g : Port) (m : Scope) : Gate Key :=
  ⟨g.front,g.lo,g.upper,fun _ => m.live,g.sorted⟩

def Scope.good (m : Scope) (x : ℕ) := x < m.z ∧ ∀ p, m.live p = true → x ≤ p ∧ p < m.z

def Scope.inner (m : Scope) : Scope := ⟨m.z+1,m.live⟩

def unpack (l : Fees Forest) : Column := l.map ofLex

def fires (g : Port) (m : Scope) (l : Fees Forest) : Bool :=
  (List.range l.length).any fun i =>
    match l[i]? with
    | none => false
    | some u => m.live (ofLex u).1 && decide (g.s < due (priceRow m.z (unpack l)) i)

def advance (g : Port) (m : Scope) (l : Fees Forest) : Scope :=
  ⟨m.z+1,fun p => if p = m.z then fires g m l else m.live p⟩

variable {g : Port} {m : Scope} {F : Forest} {p e : ℕ} {Y : Fees Forest} {k : Key}

theorem Port.first (g : Port) : g.start.good g.x := by
  simp [start,Scope.good]

theorem Scope.deeper (h : m.good g.x) : m.inner.good g.x :=
  ⟨h.1.trans (Nat.lt_succ_self _),fun p a => ⟨(h.2 p a).1,(h.2 p a).2.trans (Nat.lt_succ_self _)⟩⟩

theorem advance_good (h : m.good g.x) (L : Fees Forest) : (advance g m L).good g.x := by
  refine ⟨h.1.trans (Nat.lt_succ_self _),fun p a => ?_⟩
  by_cases e : p = m.z
  · subst p;exact ⟨h.1.le,Nat.lt_succ_self _⟩
  rw [advance] at a
  exact (Scope.deeper h).2 p (by simpa [e,Scope.inner] using a)

theorem fires_iff : fires g m Y = true ↔ ∃ i u, Y[i]? = some u ∧ m.live (ofLex u).1 = true ∧
    g.s < due (priceRow m.z (unpack Y)) i := by
  rw [fires,List.any_eq_true]
  constructor
  · rintro ⟨i,h,t⟩
    have v := List.mem_range.mp h
    rw [List.getElem?_eq_getElem v] at t
    refine ⟨i,_,List.getElem?_eq_getElem v,?_⟩;simpa using t
  rintro ⟨i,u,t,y,z⟩
  exact ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp t).1,by simp [t,y,z]⟩

theorem remounted {x : ℕ} (l : x ≤ m.z) (e : ∃ H, k = relKey x H) :
    relKey m.z (mount m.z k) = k := by
  obtain ⟨H,rfl⟩ := e;exact key_remount l H

theorem Port.real_lo (g : Port) (l : g.x < m.z) : relKey m.z (mount m.z g.lo) = g.lo := by
  rw [lo,floorLast];split
  · exact remounted (x := g.x+1) l (floor_relative _ _)
  exact remounted (x := g.x) l.le (g.early _ (by simp))

theorem Port.real_hi (g : Port) (l : g.x < m.z) : relKey m.z (mount m.z g.upper) = g.upper :=
  remounted (x := g.x) l.le (g.early _ (by simp))

end R5Z.Phys.Protect

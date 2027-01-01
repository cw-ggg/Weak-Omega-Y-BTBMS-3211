import R5ZHistPrefixBound
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

/-- (6.1) 右式，先退保留段的空隙，再按首遇与首截的实际次序比较。 -/
theorem rawBound (sound : Sound (A ++ [b])) (o : Current A b D)
    (d : Draw A.length b s D P R V) (x : g.x = A.length) (e : g.s = s)
    (y : j.x = A.length+1+P.length) (f : j.s = s)
    (raw : beta j (forest (top (A.length+1+P.length) s R)) ≤ shift A.length (1+P.length) (forest P))
    (fin : Closes (A ++ [b]) (project A.length V) G) : beta g G ≤ forest P := by
  obtain ⟨i,t,r⟩ := raisePort g 1
  have key : KeyOK A.length s := by rw [← x,← e];exact ⟨g.sorted,g.high,g.early⟩
  have gap := insertion sound key.2.2 key.1 key.2.1
  have se := o.closed
  rw [← HistRun.unpack D] at se
  apply projectBound (g := g) (w := A.length) x.symm.le t r (by rw [e];exact key.2.2)
    ⟨gap.size.le,gap.len,gap.active⟩ (d.formed o.fit.1) (d.closed sound key.2.2 o.closed) (.inr fin)
    (by rw [d.first];exact high_closed se (by simp) s)
  have q : i.x = A.length+1 := by rw [t,x]
  have a := betaShift (w := A.length+1) (g := i) (d := P.length) q.symm.le
    (j := j) (by rw [y,q]) (by rw [f,r,e]) (q ▸ i.early) V
  have b' := gap_comp P.length (Nat.le_succ A.length) le_rfl (forest P)
  rw [show A.length.succ-A.length = 1 by omega,show A.length.succ+P.length-A.length=1+P.length by omega] at b'
  rw [← d.high,HistRun.unpack,a,← b'] at raw
  exact le_of_not_gt fun z => raw.not_gt ((shift_lt_shift _ _).mpr z)

theorem rawGuarded (sound : Sound (A ++ [b])) (o : Current A b D) (raw : Raw A b D s) : Guarded A b D s := by
  intro P R V d g x t
  obtain ⟨f,j,y,r,u⟩ := raw _ _ _ d
  exact ⟨f g x t,fun _ cl => rawBound sound o d x t y r u cl⟩

theorem rawShielded (sound : Sound (A ++ [b])) (o : Current A b D) (raw : Raw A b D s) : Shielded A b D s := by
  intro P R V d g x t
  obtain ⟨fixed,bound⟩ := rawGuarded sound o raw _ _ _ d g x t
  have se := o.closed
  rw [← HistRun.unpack D] at se
  exact ⟨fixed,fun _ _ cl y => (Closes.le_iff y (by rw [d.first];exact high_closed se (by simp) s)).mpr (bound _ cl)⟩

theorem rawRead (sound : Sound (A ++ [b])) (o : Current A b D) (shape : Nested (A.length+1) D)
    (names : Borders A.length D) (k : KeyOK A.length s) (raw : Raw A b D s) : CanRead A b s D :=
  can_read o shape names k (rawGuarded sound o raw)

theorem rawAttempt (h : Host A b) (o : Current A b D) (shape : Nested (A.length+1) D)
    (names : Borders A.length D) (k : KeyOK A.length s) (raw : Raw A b D s) :
    ∃ r, attempt A b D s = some r := attempt_exists h o k (rawRead h.sound o shape names k raw)

/-- 只给 (6.1) 的两式、匹配和非严格增长，得保护补全的等式。 -/
theorem rawProtect (sound : Sound (A ++ [b])) (o : Current A b D) (raw : Raw A b D s)
    (d : Draw A.length b s D P R V) (x : g.x = A.length) (u : g.s = s)
    (cl : Closes (A ++ [b]) (project A.length V) G) (grow : forest P ≤ G) :
    Protected g (A ++ [b]) G (forest P) := by
  obtain ⟨fixed,cap⟩ := rawGuarded sound o raw _ _ _ d g x u
  exact squeeze fixed (cap _ cl) grow

/-- 严格增长强迫实际试读产生一笔真写回，正文正是给定投影补全。 -/
theorem rawWrite (h : Host A b) (o : Current A b D) (shape : Nested (A.length+1) D)
    (names : Borders A.length D) (k : KeyOK A.length s) (raw : Raw A b D s)
    (d : Draw A.length b s D P R V) (cl : Closes (A ++ [b]) (project A.length V) G)
    (grow : forest P < G) : ∃ t, attempt A b D s = some (some t) ∧ Write A b t ∧ t.new = G := by
  obtain ⟨r,eq⟩ := rawAttempt h o shape names k raw
  have tick := attempted eq
  cases r with
  | none =>
    cases tick with
    | skip miss => exact (miss d.matched).elim
    | flat y c low =>
      obtain ⟨rfl,rfl,rfl⟩ := d.same y
      exact (grow.not_ge ((close_same cl c).trans_le low)).elim
  | some t =>
    obtain ⟨rfl,rfl,w⟩ := tick_write tick
    obtain ⟨rfl,rfl,rfl⟩ := d.same w.read
    exact ⟨t,eq,w,close_same w.close cl⟩
end R5Z.HistPrefix

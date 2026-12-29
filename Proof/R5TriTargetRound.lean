import R5TriTargetCore

/-! A finite schedule is chosen before the complete diagram is opened. -/
set_option autoImplicit false
namespace R5TriTarget
open IBLP IBLP.WF030 IBLP.Shift YNext.TreeBook YNext.TreeBook.Table.Ledger
open OmegaY (Row)
variable {K i j n : ℕ} {A B E : Frame} {X Y : Diagram}
  {C : Frame → Diagram → Prop} {T : Frame → Diagram → ℕ → Prop}

/-- A vertical cut includes the whole Forward scan. Only later repairs are counted separately. -/
inductive Schedule (K : ℕ) : Frame → Frame → ℕ → Prop
  | nil (A : Frame) : Schedule K A A 0
  | push {A : Frame} {c : ℕ} {a : Row} {l : ℕ} : Push A K c a l → Schedule K A (extend A c a l) 1
  | splice {A H : Frame} {c u : ℕ} {b : Row} : Align A H K c u b b → Schedule K A (paste A H c u b) 1
  | join {A B E : Frame} {i j : ℕ} : Schedule K A B i → Schedule K B E j → Schedule K A E (i+j)

theorem edits (e : Edits K n A B) : ∃ i, Schedule K A B i := by
  induction e with
  | refl _ => exact ⟨_, .nil _⟩
  | step _ p => exact ⟨_, .push p⟩
  | thenDo _ _ h g =>
    obtain ⟨_,u⟩ := h
    obtain ⟨_,v⟩ := g
    exact ⟨_, .join u v⟩

theorem stroke {c u : ℕ} {b : Row} (e : Stroke A B K c u b) : ∃ i, Schedule K A B (1+i) := by
  obtain ⟨i,t⟩ := edits e.edit
  exact ⟨i, .join (.splice e.align) t⟩

theorem travel (e : Travel K A B) : ∃ i, Schedule K A B i := by
  induction e with
  | refl _ => exact ⟨_, .nil _⟩
  | step p => obtain ⟨_,t⟩ := stroke p; exact ⟨_,t⟩
  | thenDo _ _ h g =>
    obtain ⟨_,u⟩ := h
    obtain ⟨_,v⟩ := g
    exact ⟨_, .join u v⟩

/-- The last release always leaves a nonempty proper prefix of a strict frame. -/
theorem schedule (e : Down K B A) :
    ∃ H n i, Schedule K A H i ∧ 0 < i ∧ Strict H K ∧ 0 < n ∧ n < H.width ∧ B = shorten H n := by
  obtain ⟨W,Z,⟨p⟩,q,t⟩ := e
  obtain ⟨H,c,S,sz,⟨v⟩,rfl,lt⟩ := t.nonempty
  obtain ⟨i,a⟩ := edits p
  obtain ⟨j,b⟩ := travel q
  obtain ⟨k,d⟩ := stroke v
  exact ⟨H,Z.width,_,.join (.join a b) d,by omega,v.target,by omega,lt,rfl⟩

theorem Schedule.run (e : Schedule K A B i) (g : Local K C T) {m : ℕ}
    (p : IBLP.Path D X) (hm : 1 ≤ m) (t : T A X (m+i)) :
    ∃ Y, IBLP.Path X Y ∧ T B Y m := by
  induction e generalizing X m with
  | nil => exact ⟨_,.here _,t⟩
  | push h => exact g.push p h hm t
  | splice h => exact g.splice p h hm t
  | @join A B E i j _ _ u v =>
    rw [show m + (i+j) = m+j+i by omega] at t
    obtain ⟨Y,q,h⟩ := u p (show 1 ≤ m+j by omega) t
    obtain ⟨Z,r,k⟩ := v (p.trans q) hm h
    exact ⟨Z,q.trans r,k⟩

theorem path_le_rank (p : IBLP.Path D X) (q : IBLP.Path X Y) : R Y ≤ R X := by
  rcases pathCases q with rfl|d
  · exact le_rfl
  exact (des_lt (sound030.ofPath p) d).le

theorem Local.closure (g : Local K C T) : Closure K C := by
  intro A B X p h e
  obtain ⟨H,n,i,s,_,a,b,c,rfl⟩ := schedule e
  obtain ⟨Y,q,t⟩ := g.load p h (2+i) (by omega)
  obtain ⟨Z,r,v⟩ := s.run g (p.trans q) (by decide : 1 ≤ 2) t
  obtain ⟨U,l,d,w⟩ := g.close (p.trans (q.trans r)) a b c v
  exact ⟨U,q.trans (r.trans l),d.trans_le (path_le_rank p (q.trans r)),w⟩

end R5TriTarget

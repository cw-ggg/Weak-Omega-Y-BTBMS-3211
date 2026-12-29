import R5TriTargetDomain
import R5TriTargetLimit
import R5TriStart
import R5TriSeedFull
import R5TriFrameLoad

/-! Only the two physical cuts remain. All other fields are native theorems. -/
set_option autoImplicit false
namespace R5TriTarget
open IBLP IBLP.WF030 IBLP.Shift YNext.TreeBook R5TriFrame OmegaY.PTO
open OmegaY (Row)
variable {K m i : ℕ} {A B : Frame} {X : Diagram}

/-- Fixed initial graph, with the actual Full predicate. -/
theorem physical_root (K : ℕ) (k : 0 < K) : Root K 0 (Full K) := by
  obtain ⟨X,_,p,h⟩ := R5TriStart.seed K k
  exact ⟨X,p,R5TriSeed.full h⟩

theorem initial_work (K : ℕ) (k : 0 < K) (m : ℕ) (hm : 2 ≤ m) :
    ∃ X, IBLP.Path (op (F K) 8) X ∧ Work K (initial K 0) X m := by
  obtain ⟨X,p,h⟩ := physical_root K k
  obtain ⟨Y,q,w⟩ := load ((branch K 0).trans p) h m hm
  exact ⟨Y,p.trans q,w⟩

/-- Both actions need only preserve Work on the five-band domain.
The final truncation makes the descent strict, and two tails are kept in reserve. -/
structure Cuts (K : ℕ) : Prop where
  push : ∀ ⦃A X m c a l⦄, Zone K A → Push A K c a l → 2 ≤ m → Work K A X (m+1) →
    ∃ Y, IBLP.Path X Y ∧ Work K (extend A c a l) Y m
  paste : ∀ ⦃A H X m c u⦄ ⦃b : Row⦄, Zone K A → Align A H K c u b b → 2 ≤ m →
    Work K A X (m+1) → ∃ Y, IBLP.Path X Y ∧ Work K (YNext.TreeBook.paste A H c u b) Y m

theorem Cuts.run (g : Cuts K) (e : Schedule K A B i) (z : Zone K A) (hm : 2 ≤ m)
    (h : Work K A X (m+i)) : ∃ Y, IBLP.Path X Y ∧ Work K B Y m := by
  induction e generalizing X m with
  | nil => exact ⟨_,.here _,h⟩
  | push p => exact g.push z p hm h
  | splice p => exact g.paste z p hm h
  | @join A B E i j e _ u v =>
    rw [show m + (i+j) = m+j+i by omega] at h
    obtain ⟨Y,q,t⟩ := u z (show 2 ≤ m+j by omega) h
    obtain ⟨Z,r,w⟩ := v (e.preserves z) hm t
    exact ⟨Z,q.trans r,w⟩

def Complete (K : ℕ) (A : Frame) (X : Diagram) := Zone K A ∧ Full K A X

theorem complete_root (K : ℕ) (k : 0 < K) : Root K 0 (Complete K) := by
  obtain ⟨X,p,h⟩ := physical_root K k
  exact ⟨X,p,Zone.start K,h⟩

theorem Cuts.closure (g : Cuts K) : Closure K (Complete K) := by
  rintro A B X p ⟨z,h⟩ e
  have w := (z.release e).1
  obtain ⟨H,n,i,s,_,a,b,c,rfl⟩ := schedule e
  obtain ⟨Y,q,t⟩ := load p h (2+i) (by omega)
  obtain ⟨Z,r,v⟩ := g.run s z (by decide : 2 ≤ 2) t
  obtain ⟨U,l,d,f⟩ := close (p.trans (q.trans r)) a b c v
  exact ⟨U,q.trans (r.trans l),d.trans_le (path_le_rank p (q.trans r)),w,f⟩

theorem Cuts.interval (g : Cuts K) (k : 0 < K) :
    b K ≤ R (op (F K) 8) ∧ R (op (F K) 8) < R (F K) ∧ R (F K) < b (K+2) :=
  (complete_root K k).interval g.closure k

theorem physical (g : ∀ K, 0 < K → Cuts K) : omegaType = R (fromLimit 0 [3,0,1,1,1]) := by
  rw [address]
  exact by_closure fun n => ⟨n+1,_,Nat.lt_succ_self n,(g _ (by omega)).closure,
    complete_root _ (by omega)⟩

/-- Exact signatures of Local.push and Local.splice after instantiating Work. -/
structure Actions (K : ℕ) : Prop where
  push : ∀ ⦃A X m c a l⦄, IBLP.Path D X → Push A K c a l → 1 ≤ m → Work K A X (m+1) →
    ∃ Y, IBLP.Path X Y ∧ Work K (extend A c a l) Y m
  splice : ∀ ⦃A H X m c u⦄ ⦃b : Row⦄, IBLP.Path D X → Align A H K c u b b →
    1 ≤ m → Work K A X (m+1) → ∃ Y, IBLP.Path X Y ∧ Work K (paste A H c u b) Y m

theorem Actions.localProof (g : Actions K) : Local K (Full K) (Work K) :=
  ⟨fun _ _ => load,g.push,g.splice,fun _ _ _ => close⟩

theorem Actions.realized (g : Actions K) (k : 0 < K) : Realized K :=
  ⟨_,_,g.localProof,physical_root K k⟩

theorem Actions.cuts (g : Actions K) : Cuts K where
  push _ _ _ _ _ _ _ p hm w := g.push w.choose_spec.1.path p (by omega) w
  paste _ _ _ _ _ _ _ _ p hm w := g.splice w.choose_spec.1.path p (by omega) w

end R5TriTarget

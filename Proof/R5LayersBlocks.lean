import R5LayersFive

/-! 两种真实复制的偶列与奇列有相同裸峰。结合父列分支律恢复整个内部关系。 -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace R5Global.Layers
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Global.Level (Slice)
open R5Global.Exponents (Shift Twins)
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {K j x i a n k r d : ℕ} {h : Addr}

structure Point (A : Table) (x a k : ℕ) : Prop where
  peak : A.Peak x (bare a k) a
  no : ∀ {g i}, a < i → ¬ A g i x

theorem Point.copy (p : A.Peak (a+2) h a) (u : Point p.down x a k) (l : x ≤ a+2)
    (m : x + r*2 < border (a+2) a n) (b : r ≤ n) :
    Point (term p n) (x+r*2) (a+r*2) k := by
  have q := u.peak.left
  have v := (tiles p n).block r b
  rw [Nat.add_sub_cancel_left] at v
  have f := (v.restrict (Nat.succ_le_succ l)).peak (Single.push q _) u.peak
  have e : push a (r*2) x = x+r*2 := push_right q.le
  simp only [e,bare,Addr.map,push_at] at f
  refine ⟨f.transport (fun {_ _} => (take_same _ _ m).symm),?_⟩
  intro g i t y
  have w := lt y
  have eq : i = push a (r*2) (a+1) := by rw [push_right (Nat.le_succ _)];omega
  have c := (take_bit.mp y).2
  rw [eq,← e] at c
  have o : a+1 < x := v.strict.lt_iff_lt.mp (lt c)
  obtain ⟨_,_,s,_⟩ := v.back (Nat.lt_succ_of_le l) o (.last v.strict _) c
  exact u.no (Nat.lt_succ_self _) s

theorem Point.send (s : Slice K A) {L : ℕ} (t : Slice L B) (p : Point A j a k) (q : Point B j a k)
    (u : Maps 2 2 A B j) (l : 2 ≤ i) (z : A h i j) : B h i j := by
  have v := p.peak
  have w := q.peak
  have r := (v.high z).1
  rcases lt_trichotomy i a with m|m|m
  · have y := (branch v.bit m r).mp z
    have b := u l v.left y
    rw [Twins.addr s l y,Twins.move l,Twins.move (l.trans m.le)] at b
    exact Table.trans b w.bit r
  · subst i
    apply lower w.bit _ r
    rcases lt_or_ge h.q 2 with b|b
    · rw [((s.cross (by decide : 0 < 2)) b (l.trans v.left.le) (root z)).1]
      exact Loc.of_bit ((t.attached le_rfl (by decide) l (w.left.trans w.bound)).mpr ⟨rfl,rfl⟩)
    have o := Maps.atLoc (s.cross (by decide)) u l z b
    rw [Twins.move l,Twins.addr s l z] at o;exact o
  exact (p.no m z).elim

def Pattern (K : ℕ) (A : Table) := ∀ {j}, 3 ≤ j → j < A.n →
  (∃ r, j = 3+r*2 ∧ Point A j (2+r*2) (K+2)) ∨
  (∃ r, j = 4+r*2 ∧ Point A j (2+r*2) 0)

theorem maps {L M : ℕ} (s : Slice L A) (t : Slice M B) (f : Pattern K A) (g : Pattern K B)
    (e : A.n = B.n) : Maps 2 2 A B A.n := by
  intro h i j l c z
  induction j using Nat.strongRecOn generalizing i h with
  | ind j ih =>
    have u : Maps 2 2 A B j := fun ⦃_ _ _⦄ m b x => ih _ b m (b.trans c) x
    have y := lt z
    rw [Twins.addr s l z,Twins.move l,Twins.move (l.trans y.le)]
    rcases f (by omega : 3 ≤ j) c with ⟨r,a,p⟩|⟨r,a,p⟩ <;>
      rcases g (by omega : 3 ≤ j) (c.trans_eq e) with ⟨b,d,q⟩|⟨b,d,q⟩ <;>
      first | omega | (obtain rfl : r = b := (by omega);exact p.send s t q u l z)

end
end R5Global.Layers

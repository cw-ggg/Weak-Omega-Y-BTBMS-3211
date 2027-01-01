import R5ZFeeStarMove
/-! 旧低位按同一真实发出者读价，末低位区分实树内、紧后同胞与试片已完。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY Fee OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {x q d i n j : ℕ} {g h H : Addr}
  {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
  {R : Sheet α} {T : Sheet β} {f : α → β}
local notation "μ" => push q d

def origin (q d i : ℕ) := if q < i then i+d else i

/-- 仅问真实主发出者。已越组的整件不读私料，旧发出者只查覆盖 q 的一棵。 -/
structure Sources (R : Sheet α) (T : Sheet β) (f : α → β) (A : Table) (q d : ℕ) : Prop where
  rename : Relabel f
  names : ∀ j, T.name (push q d j) = f (R.name j)
  owner : ∀ ⦃i⦄ ⦃l H : Addr⦄, Direct A l.q i → main A i l = some H → ¬ Continued A i H →
    (Inside A i q ∨ q < i) → (T.plus (origin q d i) ↔ R.plus i) ∧
      (¬ R.plus i → T.packet (origin q d i) = f (R.packet i))

namespace Sources
variable (p : Sources R T f A q d)
include p

theorem issue (r : Direct A h.q i) (t : Inside A i q ∨ q < i) (k : g.q = μ h.q)
    {u : Addr → Addr} (e : main B (origin q d i) g = (main A i h).map u)
    (deg : ∀ H, (u H).deg = H.deg)
    (con : ∀ H, Continued B (origin q d i) (u H) ↔ Continued A i H) :
    T.issue B (origin q d i) g = letter f (R.issue A i h) := by
  rw [Sheet.issue,Sheet.issue,e]
  cases m : main A i h with
  | none => exact (p.rename.pure _).symm
  | some H =>
    simp only [Option.map_some,deg,k,p.names]
    by_cases a : Continued A i H
    · rw [if_pos (Or.inl ((con H).mpr a)),if_pos (Or.inl a)];rfl
    obtain ⟨b,c⟩ := p.owner r m a t
    by_cases z : R.plus i
    · simp only [b,z,or_true,if_true];rfl
    rw [if_neg (not_or.mpr ⟨mt (con H).mp a,mt b.mp z⟩),if_neg (not_or.mpr ⟨a,z⟩),c z];rfl

theorem late (s : A.Slide B q d n) (l : i < n) (r : Direct A h.q i) (a : q < i)
    (v : h ≠ .sky) (z : h.deg = 0) :
    T.issue B (i+d) (h.map (μ)) = letter f (R.issue A i h) := by
  have t : origin q d i = i+d := if_pos a
  rw [← t]
  exact p.issue r (.inr a) (Addr.q_map v) (u:=Addr.map (μ))
    (t.symm ▸ main_move s l a v z) (fun _ => Addr.deg_map) (by rw [t];exact continues s l a)

theorem early (w : Window A B q d g) (a : h.q < q) :
    T.old B q h = letter f (R.old A q h) := by
  rw [Sheet.old,Sheet.old,same_cover w.same w.last.earlier]
  cases e : cover A h.q q with
  | none => exact (p.rename.pure _).symm
  | some i =>
    obtain ⟨r,t⟩ := cover_some.mp e
    have y : i ≤ q := t.elim Eq.le (fun b => b.left.le)
    have l := y.trans_lt w.last.earlier
    have k : origin q d i = i := if_neg y.not_gt
    have c := p.issue (B:=B) (g:=h) r (.inl t) (push_left a).symm (u:=id)
      (by rw [k,same_main w.same l,Option.map_id];rfl) (fun _ => rfl)
      (by rw [k];intro H;exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => (w.same l).symm)
    rwa [k] at c

theorem old_price (w : Window A B q d g) (c : CopyAt A B q d x) (l : x ≤ q+d)
    (v : h ≠ .sky) (f' : h.Valid) (z : h.deg = 0) :
    T.old B (x+d) (h.map (μ)) = letter f (R.old A x h) := by
  rcases lt_or_ge h.q q with a|a
  · have t : B.BelowCol q (x+d) := (show B.BelowCol q (q+d) from ⟨_,w.top.bit⟩).trans c.moved
    rw [map_left f' (by rw [Addr.size_eq v];exact a),T.old_eq a (.inr t),
      R.old_eq a (.inr c.root),p.early w a]
  have k := Nat.lt_succ_of_le l
  have u := c.root.left
  rw [Sheet.old,Sheet.old,Addr.q_map v]
  cases e : cover A h.q x with
  | none =>
    have y := cover_none.mpr (mt (below w.slide k u h.q).mp (cover_none.mp e))
    rw [y];exact (p.rename.pure _).symm
  | some i =>
    obtain ⟨r,t⟩ := cover_some.mp e
    have b := a.trans_lt r.1.left
    have y : i < q+d+1 := (t.elim Eq.le (fun v => v.left.le)).trans_lt k
    have m : Inside B (i+d) (x+d) := by
      rcases t with rfl|t
      · exact .inl rfl
      have j := (below w.slide k u i).mpr t
      rw [push_right b.le] at j;exact .inr j
    rw [cover_some.mpr ⟨(direct w.slide y b _).mpr r,m⟩]
    exact p.late w.slide y r b v z
end Sources
end R5Z.Failure.FeeStar

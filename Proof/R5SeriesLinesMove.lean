import R5SeriesRows

/-! 复制根的首列只使用更早的行，因而其后各列的实地址恰按列号搬移。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Rows
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OneY.Normalization (push pull)
open Grid (Roll)
noncomputable section

structure Clean (A : Table) (a d : ℕ) : Prop where
  early : ∀ {h i}, A h i (a+d) → h.q < a

variable {A B : Table} {e r x n a i j k d m : ℕ} {h g : Addr} {f t : ℕ → ℕ}

theorem Clean.take (q : Clean A a d) (x : ℕ) : Clean (A.take x) a d := ⟨fun s => q.early (take_bit.mp s).2⟩

theorem Clean.of_lines (p : A.Peak x h a) (s : Lines A a n f) (b : Lines p.down x n f)
    (u : ℕ) : Clean (term p (u+1)) a (x-a) := by
  constructor
  intro h i t
  rw [Nat.add_sub_of_le p.left.le] at t
  obtain ⟨k,w,rfl⟩ := b.cover (((tiles p _).start (Nat.lt_succ_self x)).mp (take_bit.mp t).2)
  exact lt (s.active w)

theorem no_slot (s : Roll A B a d) (c : Clean B a d) (l : a+d ≤ j) (v : B h i j) :
    h.q < a ∨ a+d ≤ h.q := by
  rcases lt_or_ge h.q a with z|z
  · exact .inl z
  refine .inr (le_of_not_gt fun k => ?_)
  rcases l.eq_or_lt with rfl|l
  · exact z.not_gt (c.early v)
  have w := bound v
  rw [s.length] at w
  have o : Group (push a d) a h.q := by
    refine ⟨by rw [push_at];omega,?_⟩
    intro i u;rw [push_left u];omega
  have b := root v
  rw [← show push a d (j-d) = j by rw [push_right (by omega)];omega] at b
  have q := (s.move.back (by omega) (by omega) o b).1
  rw [push_at] at q
  exact z.not_gt (c.early (q.resolve_left fun u => k.ne u.1))

theorem recover (s : Roll A B a d) (c : Clean B a d) (l : a+d ≤ j) (v : B h i j) :
    (h.map (pull a d)).map (push a d) = h := by
  induction h generalizing i j with
  | sky => rfl
  | tip P q k ih =>
    have u : q < a ∨ a+d ≤ q := no_slot s c l v
    rw [Addr.map_tip,Addr.map_tip]
    rcases u with u|u
    · rw [pull_left u,push_left u,Addr.map_map]
      have e := (valid v).2.1
      rw [Addr.fixed (valid v).1 (fun i t => by
        have g : i < a := t.trans_le ((show P.size ≤ q from e).trans u.le)
        rw [Function.comp_apply,pull_left g,push_left g])]
    rw [pull_right u,push_right (by omega : a ≤ q-d),Nat.sub_add_cancel (by omega)]
    rcases (loc v).prefix with rfl|t'
    · rfl
    rw [ih u t']

theorem Lines.move (q : Lines A e n f) (s : Roll A B a d) (c : Clean B a d) (l : a < e) :
    Lines B (e+d) n (push a d ∘ f) := by
  have w := bound q.start.1
  have z := s.base
  refine ⟨q.two,by rw [Function.comp_apply,q.zero,push_left (by omega)],
    by rw [Function.comp_apply,q.one,push_left z],fun j b => s.move.strict (q.sorted j b),?_,?_⟩
  · intro i u
    have t := s.move.carry w (q.active u)
    rw [push_right l.le] at t;exact t
  intro h i v
  have r := root v
  have r' := recover s c (by omega) v
  have p : push a d (pull a d h.q) = h.q := by
    rcases no_slot s c (by omega) v with u|u
    · rw [pull_left u,push_left u]
    rw [pull_right u,push_right (by omega)];omega
  have u : A (h.map (pull a d)) (pull a d h.q) e := by
    apply s.move.reflect w
    rw [r',p,push_right l.le];exact r
  obtain ⟨k,b,x⟩ := q.cover u
  rw [x] at r';exact ⟨k,b,r'.symm⟩

end
end R5Series.Rows

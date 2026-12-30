import R5SeriesFigureRunBlock

/-! 同一母项可连续走任意给定深度。第一下标只控制保证的深度，其余下标彼此独立。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Series.Figure.Nest
variable {K j i m n : ℕ} {p q : Data}

def track (p : Data) (u : List ℕ) := u.foldl next p

theorem track_cons (p : Data) (n : ℕ) (u : List ℕ) : track p (n::u) = track (next p n) u := rfl

def Free (K : ℕ) : ℕ → Data → Prop :=
  Nat.rec (motive:=fun _ => Data → Prop) (Block K true)
    (fun _ f p => Moving K p ∧ ∀ n, f (next p n))

namespace Free

theorem succ : Free K (m+1) p ↔ Moving K p ∧ ∀ n, Free K m (next p n) := Iff.rfl

theorem block (a : Free K n p) : Block K true p := by
  cases n with
  | zero => exact a
  | succ n => exact (succ.mp a).1.block

theorem power (a : Free K n p) (l : p.2 < (Power.row K m).2) :
    Free K n (Power.join (2+m) (Power.row K m) p) := by
  induction n generalizing p with
  | zero => exact Block.raise a l
  | succ n ih =>
    obtain ⟨w,t⟩ := succ.mp a
    refine succ.mpr ⟨.raise w l,fun i => ?_⟩
    rw [Power.join_next w.block.inner l w.active i (t i).block.inner]
    exact ih (t i) ((w.active.less i).trans l)

theorem row (K m : ℕ) : Free K (m+1) (Power.row K m) := by
  induction m with
  | zero => exact succ.mpr ⟨.row _,fun n => Block.power_children K 0 n⟩
  | succ m ih =>
    refine succ.mpr ⟨.row _,fun n => ?_⟩
    induction n with
    | zero => rw [Power.lower];exact ih
    | succ n t => rw [Power.successor];exact t.power ((Power.active K (m+1)).less n)

theorem outer (a : Free K n q) (b : Last j p) (r : tierY p.1 = K) (l : q.2 < p.2) :
    Free K n (plug j p q) := by
  induction n generalizing q with
  | zero => exact Block.attach b r a l
  | succ n ih =>
    obtain ⟨w,t⟩ := succ.mp a
    refine succ.mpr ⟨.attach b r w l,fun i => ?_⟩
    rw [plug_next b r w.block.inner l w.active i (t i).block.inner]
    exact ih (t i) ((w.active.less i).trans l)

theorem walk (a : Free K n q) (b : Last j p) (r : tierY p.1 = K) (l : q.2 < p.2)
    (u : List ℕ) (d : u.length ≤ n) : track (plug j p q) u = plug j p (track q u) ∧
      Block K false (track (plug j p q) u) ∧ (track (plug j p q) u).2 < p.2 := by
  induction u generalizing n q with
  | nil => exact ⟨rfl,.attach b r a.block l,(inner_insert b r a.block.inner l).2⟩
  | cons i u ih =>
    cases n with
    | zero => simp at d
    | succ n =>
      obtain ⟨w,t⟩ := succ.mp a
      rw [track_cons,track_cons,plug_next b r w.block.inner l w.active i (t i).block.inner]
      exact ih (t i) ((w.active.less i).trans l) (Nat.le_of_succ_le_succ d)

end Free

def source (j : ℕ) (p : Data) := plug j p (Power.cap (tierY p.1))

theorem source_start (b : Last j p) : Block (tierY p.1) false (source j p) :=
  .attach b rfl .cap (Power.cap_less b rfl)

theorem source_step (b : Last j p) (m : ℕ) :
    next (source j p) m = plug j p (Power.row (tierY p.1) m) := by
  have w := Moving.cap (K:=tierY p.1)
  rw [source,plug_next b rfl w.block.inner (Power.cap_less b rfl) w.active m (w.descend m).inner,
    Power.cap_child]

theorem interval (b : Last j p) (m : ℕ) (u : List ℕ) (d : u.length ≤ m+1) :
    let q := track (source j p) (m::u)
    q = plug j p (track (Power.row (tierY p.1) m) u) ∧
      Block (tierY p.1) false q ∧ q.2 < p.2 := by
  dsimp only
  rw [track_cons,source_step b]
  exact (Free.row _ _).walk b rfl (Power.row_less b rfl m) u d

theorem arbitrary_depth (b : Last j p) (m : ℕ) (u : List ℕ) (d : u.length ≤ m+1) :
    let q := track (source j p) (m::u)
    R5Translator.blocks.toOrdinary q.1 = some q.2 ∧ R5Translator.blocks.toWeak q.2 = some q.1 ∧
      R5Translator.EqualRank q.1 q.2 := Block.pair (interval b m u d).2.1

end R5Series.Figure.Nest

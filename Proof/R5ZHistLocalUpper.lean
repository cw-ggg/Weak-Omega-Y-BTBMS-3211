import R5ZHistRunActual
/-! 一列在实际首欠额得到的完整回复是紧后实列的上限。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

def full (z : ℕ) (c : Column) (i : ℕ) := headColumn z (z+1) c (due (priceRow z c) i)

def Upper (A : Stack) (c : Column) (T : Stack) :=
  Public (A ++ [c]) A.length → ∀ i, mark (priceRow A.length c) = some i →
  ∀ a, T.head? = some a → single a ≤ single (full A.length c i)

def Ceilings (A R : Stack) := ∀ P c T, R = P ++ c::T → Upper (A ++ P) c T

theorem ceilings_cons : Ceilings A (c::T) ↔ Upper A c T ∧ Ceilings (A ++ [c]) T := by
  constructor
  · intro h
    refine ⟨by simpa using h [] c T rfl,fun P a R e => ?_⟩
    simpa using h (c::P) a R (by rw [e];rfl)
  rintro ⟨u,h⟩ P a R e
  cases P with
  | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj e; simpa using u
  | cons d P =>
    obtain ⟨rfl,k⟩ := List.cons.inj e
    simpa using h P a R k

theorem ceilings_drop (h : Ceilings A (P ++ R)) : Ceilings (A ++ P) R := by
  intro U a T e
  rw [List.append_assoc]
  exact h (P ++ U) a T (by rw [e,List.append_assoc])

theorem ceilings_take (h : Ceilings A (P ++ R)) : Ceilings A P := by
  intro U a T e pub i m c y
  obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp y
  exact h _ _ _ (by rw [e,List.append_assoc,List.cons_append]) pub i m c rfl

theorem full_move (l : w ≤ z) (d : ℕ) (c : Column) (i : ℕ) :
    full (z+d) (move w d c) i = move w d (full z c i) := by
  apply (price_eq (z+d+1) _ _).mp
  have e := moved_inner d (l.trans (Nat.le_succ _)) (full z c i)
  rw [show z.succ+d=z+d+1 by omega] at e
  unfold PhysBT.row full at e
  unfold full
  rw [head_relative (by omega) _ (due_early _),e,head_relative (by omega) _ (due_early _)]
  have k := moved_inner d l c
  unfold PhysBT.row at k
  rw [k,moved_due,reply,moved_rest,← show shiftVal w d z=z+d by rw [shiftVal,if_pos l],moved_bill,reply]
  rw [moved,List.map_append]

theorem upper_move (g : Gap w d A B) :
    Upper B (move w d c) (T.map (move w d)) ↔ Upper A c T := by
  have p : Public (A ++ [c]) A.length ↔ Public (B ++ [move w d c]) B.length := by
    simpa [Active] using g.active [] c
  have e := moved_inner d g.start c
  unfold PhysBT.row at e
  rw [Upper,Upper,← p,g.len,e,moved_mark,List.head?_map]
  constructor
  · intro u h i m a y
    have r := u h i m (move w d a) (by rw [y];rfl)
    rw [full_move g.start,single_moved] at r;exact r
  intro u h i m a y
  obtain ⟨a,k,rfl⟩ := Option.map_eq_some_iff.mp y
  rw [full_move g.start,single_moved];exact u h i m _ k

theorem ceilings_move (g : Gap w d A B) : Ceilings B (R.map (move w d)) ↔ Ceilings A R := by
  constructor
  · intro h P c T e
    exact (upper_move (g.append P)).mp (h _ _ _ (by rw [e,List.map_append,List.map_cons]))
  intro h P c T e
  obtain ⟨U,a,V,k,rfl,rfl,rfl⟩ := split_map e
  exact (upper_move (g.append U)).mpr (h _ _ _ k)

theorem cancel_front {S T : Row Key} (R : Row Key) :
    tokens (R ++ S) ≤ tokens (R ++ T) ↔ tokens S ≤ tokens T := by
  induction R with
  | nil => rfl
  | cons a R ih =>
    rw [List.cons_append,List.cons_append,tokens_cons,tokens_cons,← ih]
    exact ⟨fun h => ((cons_cases h).resolve_left (lt_irrefl _)).2,List.cons_le_cons _⟩

theorem upper_checks (h : Upper A c D.cols) (pub : Public (A ++ [c]) A.length) (ear : Earlier A.length c)
    (ord : Rows (A.length+1) D) : ActualCap A.length c D ∧ Receipt A.length c D := by
  constructor
  · intro i m a y
    exact (first_mono (reply_earlier ear (due_early _)) (h pub i m _ y)).trans_eq
      (reply_first ear _ (due_early _))
  intro i m a y f
  have u := (price_le (A.length+1) _ _).mp (h pub i m a y)
  rw [full,head_relative (by omega) _ (due_early _),reply,← f] at u
  obtain ⟨T,rfl⟩ := first_of y
  have r := ord _ _ _ (here _ [] _ _)
  obtain ⟨L,k,_⟩ := split_bill r.1 r.2
  rw [k] at u
  rw [k,← show (bill A.length (firstBill A.length a)).length = (firstBill A.length a).length from List.length_map _,List.drop_left]
  exact (cancel_front _).mp u

theorem upper_of_checks (h : ActualCap A.length c D) (k : Receipt A.length c D)
    (ord : Rows (A.length+1) D) : Upper A c D.cols := by
  intro _ i m a y
  rw [price_le (A.length+1),full,head_relative (by omega) _ (due_early _)]
  exact top_row h k ord m y

theorem crown_public (h : Host A b) (e : Early A.length s) (n : Noninc s) (k : two < s) :
    Public (receive A b s) (A ++ [b]).length := by
  have l : A.length < (A ++ [b]).length := by simp
  refine .next l ?_ ((Agree.refl _).public_tail l h.active _)
  have y := (head_paid (Nat.le_succ _) b e n (t := two) (by simp [Noninc,two]) (by simp [two])).2
  rw [if_pos k] at y
  rw [receive,PhysBT.read,read_prefix (List.prefix_refl _),List.length_append,List.length_singleton,
    PhysBT.send,if_neg (lt_irrefl _)]
  exact y

theorem read_ceilings (h : Host A b) (g : Draw A.length b s D P R V) (e : Early A.length s)
    (old : Ceilings (A ++ [b]) D.cols) :
    Ceilings (A ++ [b]) (headColumn A.length (A.length+1) b s :: V.cols) := by
  have y := gap_insert h.sound (by simp) P
  rw [List.length_append,List.length_singleton] at y
  apply (ceilings_move y).mp
  rw [List.map_cons,crown_shift h.ear e,← PhysBT.shift_cols,g.high]
  rw [g.layout] at old
  exact ceilings_take (R := bottom (A.length+1+P.length) s R)
    (by rw [List.cons_append,divide];exact ceilings_drop old)

end R5Z.HistLocal

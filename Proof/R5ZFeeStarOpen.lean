import R5ZFeeStarEnd
/-! 当前组的非首低位都在紧后次以下。只须在末棵核实新开价。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY OY.Projection Fee OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {x q d i n j t k : ℕ} {g h H P G : Addr} {a b : Row}
  {α : Type} [LinearOrder α] [OrderBot α] {M : Sheet α}
local notation "μ" => push q d

theorem below_level (v : G.Valid) (i : q ≤ G.q) (j : G.q < q+d)
    (r : Round (μ) G (P.tip q 0)) (z : G.deg = 0) (e : G ≠ P.tip q 0)
    (s : (P.tip q (t+1)).Valid) (l : G < P.tip q (t+1)) :
    0 < Level G ∧ Level G ≤ t+1 := by
  cases G with
  | sky => exact (r.cap.not_gt (Addr.lt_sky (by simp))).elim
  | tip T k m =>
    change m = 0 at z;subst m
    change q ≤ k at i
    change k < q+d at j
    rcases le_or_gt T.size q with y|y
    · have u : Round (μ) (T.tip k 0) (T.tip q 0) := by
        have z := Round.gap (pushMono q d)
          (fun n (a : n < q) => (push_left (d:=d) a).trans_lt (a.trans_le i))
          (j.trans_eq (push_at q d).symm) (show (T.tip q 0).Valid from ⟨v.1,y,v.2.2⟩) 0
        rwa [map_left v.1 y] at z
      obtain rfl := (Addr.tip.inj (r.unique u)).1
      have t' := i.lt_of_ne (by rintro rfl;exact e rfl)
      exact ((Addr.tip_left _ t' _ _).not_ge l.le).elim
    have ne : T ≠ .sky := by rintro rfl;exact (Nat.not_lt_zero _ y)
    have pos := (Addr.permits_iff ne).mp v.2.2
    have lt : q < k := y.trans_le v.2.1
    refine ⟨pos,?_⟩
    change T.deg ≤ _
    have up : T ≤ P.tip q (t+1) := le_of_not_gt fun b => (Addr.lt_tip s lt b 0).not_ge l.le
    rcases up.eq_or_lt with u|u
    · rw [u];exact le_rfl
    have cap := u.trans (Addr.tip_left P (lt.trans j) (t+1) 0)
    have r' : Round (μ) T (P.tip q 0) := by
      refine ⟨r.valid,?_,fun f e => (r.least f e).trans (Addr.tip_lt _ _ _),fun _ => ⟨by simp,rfl⟩⟩
      rw [Addr.map_tip,push_at,map_left s.1 s.2.1];exact cap.le
    have h := v.2.1
    rw [Addr.size_eq ne] at h y
    exact ((bounds v.1 (by omega) (by omega) r').band t u).trans (Nat.le_succ _)

theorem Window.active_level (w : Window A B q d (P.tip q t)) (r : GroupAt A B x q d a b P G)
    (z : G.deg = 0) (e : G ≠ P.tip q 0) : 0 < Level G ∧ Level G ≤ t+1 := by
  have k := r.cap
  rw [r.low] at k
  have u := Table.loc w.top.bit
  by_cases y : P.permits (t+1)
  · have s : Loc B q (P.tip q (t+1)) := by
      rcases u.prefix with p|p
      · rw [p];exact Loc.head _ _ _
      exact Loc.after p y
    exact below_level (Table.valid r.gap) r.start (Table.lt r.gap) k z e s.valid
      (w.last.gap w.ord s (fun b => (Addr.tip_right P q (Nat.lt_succ_self t)).not_ge (w.top.high b))
        r.start r.gap)
  have p : P ≠ .sky := fun a => y (by rw [a];exact trivial)
  obtain ⟨l,f⟩ := r.bounds.parent p
  exact ⟨l,f.trans (le_of_not_gt (mt (Addr.permits_iff p).mpr y))⟩

theorem Window.final_floor (w : Window A B q d (P.tip q t)) (r : GroupAt A B x q d a b P G)
    (l : x ≤ q+d) (endB : B.n = q+d+d+1) (s : M.Siblings B) (u : Scope B (q+d) j (q+d+d)) :
    ∃ v ∈ posted M B (x+d) (move q d b), M.issue B j (P.tip (q+d) 0) ≤ v := by
  obtain ⟨i,H,m,p,_,e⟩ := w.current_main r l M
  rw [e]
  refine ⟨_,List.mem_cons_self,?_⟩
  rcases lt_trichotomy i j with y|y|y
  · exact s m u.1 y
  · rw [y]
  have b := Table.bound (main_some.mp p).1.1.1
  exact (u.1.1.left.not_ge (m.2 (interval w.ord u.2 y (by omega)))).elim

theorem Window.current_open (w : Window A B q d (P.tip q t)) (r : GroupAt A B x q d a b P G)
    (l : x ≤ q+d) (endB : B.n = q+d+d+1) (s : M.Siblings B) (u : Scope B (q+d) j (q+d+d))
    (c : M.Accepted B) (c' : CopyAt A B q d x) (m : t ≤ k) (v : M.old B (q+d) (P.tip q 0) ≤ lowFee k (M.name q))
    (y : lowFee k (M.name (q+d)) ≤ M.issue B j (P.tip (q+d) 0)) (read : α → List ℕ) :
    Current read B q d t M.name (posted M B (x+d)) P G a.2 (move q d b) := by
  obtain ⟨b',p,z⟩ := w.final_floor r l endB s u
  refine .inl ⟨k,m,?_,_,p,y.trans z⟩
  intro H a' t'
  have n := not_last c' r.actual r.new_root
  change ¬ LastPaid B (x+d) a.2 G at n
  have b := (Table.lt r.gap)
  rw [posted,if_neg n,Sheet.nominal,if_pos H,List.mem_singleton] at t'
  subst a'
  rw [M.old_eq b (.inr c'.moved)]
  by_cases eq : G = P.tip q 0
  · rw [eq];exact v
  obtain ⟨pos,lt⟩ := w.active_level r H eq
  exact old_band c _ pos (by omega)

def testAfter (u v : α) := if u < v then ([0] : List ℕ) else []

omit [OrderBot α] in
theorem test_mono (u : α) : Monotone (testAfter u) := by
  intro a b t
  by_cases l : u < a
  · rw [testAfter,if_pos l,testAfter,if_pos (l.trans_le t)]
  rw [testAfter,if_neg l];exact nilLe _

theorem Window.current_private (w : Window A B q d (P.tip q t)) (r : GroupAt A B x q d a b P G)
    (l : x ≤ q+d) (endB : B.n = q+d+d+1) (s : M.Siblings B) (u : Scope B (q+d) j (q+d+d))
    (c : CopyAt A B q d x) (ceil : ∀ ⦃g i⦄, q ≤ i → B g i (q+d) → g ≤ P.tip q 0)
    {v : α} (e : M.old B (q+d) (P.tip q 0) = lowFee k v)
    {v' : α} (rise : v < v') (y : lowFee k v' ≤ M.issue B j (P.tip (q+d) 0)) :
    Current (testAfter v) B q d t M.name (posted M B (x+d)) P G a.2 (move q d b) := by
  obtain ⟨b',p,z⟩ := w.final_floor r l endB s u
  refine .inr (.inr ⟨ceil,k,v,v',b',?_,?_,p,y.trans z⟩)
  · simp [testAfter,rise]
  rw [low_base r c M c.moved,e]
end R5Z.Failure.FeeStar

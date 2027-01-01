import R5ZFeeMixedNames
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m : ℕ} {h g : Addr}

abbrev Index := Lex (ℕ × List ℕ)
def stamp (A : Table) (i : ℕ) : Index :=
  toLex (depth A i,((parents A i).drop 1).map (positionOf A))

theorem stamp_move (t : Retain A B (push x d) n) (z : 2 < x) (b : i < n) :
    stamp B (push x d i) = stamp A i := by
  rw [stamp,stamp,depth_move t b,parent_move t b,← List.map_drop,List.map_map]
  congr 2
  apply List.map_congr_left
  intro k w
  exact name_move t z ((ancestor (List.mem_of_mem_drop w)).left.trans b)

theorem unpack (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 i)
    (e : parents A i = r::y::(parents A i).drop 2) :
    ((ofLex (stamp A i)).2.map (unrank A r)) = (parents A i).drop 1 := by
  rw [stamp,ofLex_toLex,List.map_map]
  exact map_self fun _ w => ((names s o z e).2.2 _ w).2

theorem stamp_lt (s : Anchors A) (o : A.Ordered) (a : A publicRow 2 i)
    (t : Anchors B) (p : B.Ordered) (b : B publicRow 2 i) (e : A.Same B i)
    (l : parents A i < parents B i) : stamp A i < stamp B i := by
  obtain ⟨r,y,u⟩ := parts s o a
  obtain ⟨m,x,v⟩ := parts t p b
  have k := ground_direct (names s o a u).1
  have j := ground_direct (names t p b v).1
  have h := k.1.left
  apply Prod.Lex.lt_iff.mpr
  simp only [stamp,ofLex_toLex,depth_succ k,depth_succ j,←depth_same e j.1.left]
  rw [u,v] at l
  rcases List.cons_lt_cons_iff.mp l with c|⟨rfl,c⟩
  · exact .inl (Nat.succ_lt_succ (depth_lt (interval o (.inr k.1) c j.1.left.le)))
  right
  refine ⟨rfl,?_⟩
  have w : unrank B r = unrank A r := by unfold unrank;rw [same_path e h]
  have q := unpack t p b v
  rw [w] at q
  change (ofLex (stamp A i)).2 < (ofLex (stamp B i)).2
  rw [← (list_strict (unrank_strict A r)).lt_iff_lt,unpack s o a u,q,u,v]
  exact c

theorem over_stamp (s : Anchors A) (o : A.Ordered) (z : 2 < x) (e : col A x = col A (x+d))
    (h : A.Over x d i) (u : A publicRow 2 i) (v : A publicRow 2 (i+d)) :
    (∀ j, x ≤ j → j < i → stamp A j = stamp A (j+d)) ∧ stamp A i < stamp A (i+d) := by
  obtain ⟨C,k',p',t⟩ := h.failed
  have l := h.start
  obtain ⟨B,m⟩ := move_last h.prior l
  have k := m.slide
  have p := m.pre
  have eq := slide_same k k' l.le ((p.trans p'.symm).restrict (by omega))
  have g : OY.Exit B x d := fun ⦃_ _⦄ a b => vacant e a ((p (by omega : x+d < i+d)).mp b)
  have r := retain_of_exit k g
  refine ⟨fun j a b => ?_,?_⟩
  · have y := stamp_move (retain_of_exit h.prior (vacant e)) z b
    rw [push_right a] at y;exact y.symm
  have y := stamp_move r z (Nat.lt_succ_self _)
  have w := r.carry (Nat.lt_succ_self _) u
  rw [push_right l.le] at y w
  rw [public_fixed z,push_left z] at w
  rw [←y]
  exact stamp_lt (s.same p.symm (by omega)) (m.ordered o o) w s o v p (parents_lt p (eq.symm.short t))
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed

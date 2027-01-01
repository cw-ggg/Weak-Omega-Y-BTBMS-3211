import R5ZRaiseImageBTOriginal

/-! 可见双裸的换名不变性据 ../raised-bt-stable/R5ZStableBTRename.lean 改写。 -/
set_option maxHeartbeats 1800000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaiseDescBT R5ZRenameBT
open R5ZRaisedBT (twice)
open R5ZBTMaterial (paint paintAll push paint_ne paint_nil)
variable {cs ds : List Column} {c : Column} {s t : Forward} {n p r : ℕ}
  {f : ℕ → ℕ} {R : Forest → Forest → Prop} {es : Slots}

theorem empty_same {x y : Forest} (h : Same f x.cols y.cols) : x = Tree.empty ↔ y = Tree.empty := by
  cases x;cases y;simpa only [Tree.empty,Tree.node.injEq,Tree.cols] using h.empty.symm

theorem pair_same (a : Link s t f) (l : Live s 0) (k : f 0 = 0)
    (v : ∀ e ∈ es, Live s e.1) (h : ∀ e ∈ es, Same (extend s t f) e.2.1.cols e.2.2.cols) :
    (∃ p, src es = pair p) ↔ ∃ p, dst f es = pair p := by
  rcases es with _|⟨e,_|⟨j,_|⟨b,bs⟩⟩⟩ <;> simp [pair,bare,lowRoot,src,dst]
  have w := (live_cmp a (v j (.tail _ (.head _))) l).eq
  rw [k] at w
  rw [w,empty_same (h e (.head _)),empty_same (h j (.tail _ (.head _)))]

theorem clear_keep (h : port c = none) : ClearPairs (c::cs) ↔
    (¬ ∃ p, c = pair p) ∧ (∀ e ∈ c, ClearPairs e.2.cols) ∧ ClearPairs cs := by
  constructor
  · intro u;cases u with
    | skip => contradiction
    | keep g a b => exact ⟨by rintro ⟨p,rfl⟩;contradiction,a,b⟩
  rintro ⟨z,a,b⟩
  refine .keep ?_ a b
  cases g : trigger true c with
  | none => rfl
  | some p =>
    rcases trigger_iff.mp g with rfl|⟨_,rfl⟩
    · contradiction
    exact (z ⟨_,rfl⟩).elim

theorem clear_skip (p : ℕ) (cs : List Column) : ClearPairs (bare p::cs) ↔ ClearPairs (cs.dropWhile (stays p)) :=
  ⟨skip_clear,.skip⟩

theorem aligned_clear (u : Align R s t f n cs ds) (a : Link s t f) (l : Live s 0) (k : f 0 = 0) :
    ClearPairs cs ↔ ClearPairs ds := by
  induction u with
  | nil => rfl
  | @gap s t f n cs ds p xs ys j _ x y _ ih =>
    rw [clear_skip,clear_skip,(split_paint j.lt _ x).2,(split_paint (a.live j).lt _ y).2]
    exact ih (a.skip _ _) (l.append _) k
  | @keep s t f n cs ds es q r v j _ ir it =>
    have g : extend s t f 0 = 0 := by rw [extend,if_pos l.lt,k]
    rw [clear_keep q,clear_keep r,pair_same a l k v (fun e m => (j e m).same),it (a.push _) (l.append _) g]
    simp only [src,dst,List.forall_mem_map]
    exact and_congr Iff.rfl (and_congr (forall_congr' fun e => forall_congr' fun m =>
      ir e m (a.push _) (l.append _) g) Iff.rfl)


theorem shifted_clear (m : ∀ C ∈ cs, ∃ D, C = Tree.mapCol Nat.succ D) : ClearPairs cs := by
  induction cs using (measure mass).wf.induction with
  | h cs ih =>
    cases cs with
    | nil => exact .nil
    | cons C cs =>
      obtain ⟨D,rfl⟩ := m _ (.head _)
      cases h : port (Tree.mapCol Nat.succ D) with
      | none =>
        apply (clear_keep h).mpr
        refine ⟨?_,?_,ih _ (rest_lt _ _) (fun _ j => m _ (.tail _ j))⟩
        · rintro ⟨p,e⟩
          have j : (0,Tree.empty) ∈ Tree.mapCol Nat.succ D := by rw [e];exact .tail _ (.head _)
          simp [treeMapCol_eq_map] at j
        intro e j;apply ih _ (inner_lt j cs)
        rw [treeMapCol_eq_map] at j
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp j
        intro a t;rw [ker_map_cols] at t
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp t;exact ⟨_,rfl⟩
      | some p =>
        rw [port_iff.mp h];apply ClearPairs.skip
        apply ih (cs.dropWhile (stays p)) (lt_of_le_of_lt (by have := segment_mass p cs;omega) (rest_lt (Tree.mapCol Nat.succ D) cs))
        exact fun _ j => m _ (.tail _ ((List.dropWhile_sublist _).subset j))

theorem clear_body (Y : Forest) : ClearPairs (rebuildHead Y).cols.tail := by
  apply shifted_clear
  intro C m
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m;exact ⟨a,rfl⟩
end R5ZRaiseImageBT

import R5ZStableBTLast

/-! 普通保序换名保留稳定判据和下降秩。 -/
set_option maxHeartbeats 1800000
namespace R5ZStableBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaiseDescBT R5ZRenameBT
open R5ZRaisedBT (twice)
open R5ZBTMaterial (paint paintAll push paint_ne paint_nil)
variable {cs ds : List Column} {c : Column} {s t : Forward} {n p r : ℕ}
  {f : ℕ → ℕ} {R : Forest → Forest → Prop} {es : Slots}

theorem aligned_vis (u : Align R s t f n cs ds) (a : Link s t f) : vis cs = vis ds := by
  induction u with
  | nil => rfl
  | @gap s t f n cs ds p xs ys l _ x y _ ih =>
    rw [weak,weak,(split_paint l.lt _ x).2,(split_paint (a.live l).lt _ y).2,ih (a.skip _ _)]
  | @keep s t f n cs ds es q r _ _ _ ir it =>
    rw [keep q,keep r,it (a.push _)]
    have z : rowSize (src es) = rowSize (dst f es) := by
      rw [rowSize,rowSize,src,dst,List.map_map,List.map_map]
      congr 1;apply List.map_congr_left
      exact fun e m => ir e m (a.push _)
    rw [z]

theorem twice_paint (h : 1 < r) (p : ℕ) (xs : List Column) : twice 1 ∉ paintAll r p xs := by
  intro m;obtain ⟨c,_,k⟩ := List.mem_map.mp m
  cases c with
  | nil => simp [paint_nil,bare,twice] at k
  | cons e c =>
    rw [R5ZBTMaterial.paint_cons] at k
    have : e.1+r = 1 := congrArg Prod.fst (List.cons.inj k).1;omega

theorem aligned_twice (u : Align R s t f n cs ds) (a : Link s t f) (l : Live s 1) (k : f 1 = 1) :
    twice 1 ∈ cs ↔ twice 1 ∈ ds := by
  induction u with
  | nil => rfl
  | @gap s t f n cs ds p xs ys _ _ _ _ _ ih =>
    have j : 1 < t.length := by simpa only [k] using (a.live l).lt
    have ne (p) : twice 1 ≠ bare p := by simp [twice,bare]
    simp only [List.mem_cons,ne,List.mem_append,twice_paint l.lt,twice_paint j,false_or]
    exact ih (a.skip _ _) (l.append _) k
  | @keep s t f n cs ds es _ _ v j _ _ it =>
    rw [List.mem_cons,List.mem_cons,eq_comm (a:=twice 1),eq_comm (a:=twice 1)]
    exact or_congr (literal a v (fun e m => (j e m).same) [1,1] (by intro i m;simp at m;subst i;exact ⟨l,k⟩))
      (it (a.push _) (l.append _) (by rw [extend,if_pos l.lt,k]))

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

variable {d e : Forest} {S : List Forest} {g : R5ZRenameBT.Map}

theorem aligned_stable (r : TailAlign S g cs ds) :
    (cs ≠ [] ∧ twice 1 ∉ cs ∧ ¬ Fix cs ∧ ClearPairs cs) ↔
    (ds ≠ [] ∧ twice 1 ∉ ds ∧ ¬ Fix ds ∧ ClearPairs ds) := by
  have a := root_link.push 1
  rw [ne_eq,← r.same.empty,aligned_twice r a ⟨1,rfl⟩ rfl,aligned_last r a ⟨1,rfl⟩ rfl,
    aligned_clear r a ⟨0,rfl⟩ rfl]

theorem rename_stable (u : DoubleBlock d) (r : R5ZRenameBT.Result S g d e) : Stable d ↔ Stable e :=
  aligned_stable (tail_align u r)

theorem rename_rank (u : DoubleBlock d) (r : R5ZRenameBT.Result S g d e) : rank d = rank e := by
  have t := tail_align u r
  unfold rank size
  rw [aligned_vis t (root_link.push 1)]
  have a := aligned_last t (root_link.push 1) ⟨1,rfl⟩ rfl
  split_ifs <;> first | rfl | tauto

theorem rename_test (u : DoubleBlock d) (r : R5ZRenameBT.Result S g d e) :
    stable d = stable e ∧ budget d = budget e := by
  rw [budget_eq,budget_eq,rename_rank u r]
  exact ⟨Bool.eq_iff_iff.mpr (stable_iff.trans ((rename_stable u r).trans stable_iff.symm)),rfl⟩

end R5ZStableBT

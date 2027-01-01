import R5ZRaiseJointBTEmit
import R5ZStableBTSelf
/-! 帽末笔的修正只涉及最后一列的最后一槽。 -/
set_option maxHeartbeats 2400000
namespace R5ZRaiseJointBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut finish
open R5ZRenameBT R5ZRenameBTFull
open R5ZBTMaterial (paintAll)
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {m n p : ℕ}
  {cs ds : List Column} {es : Slots} {x y : Forest}

theorem succ_eq : shiftVal 0 1 = Nat.succ := by funext i;simp [shiftVal]

theorem cap_more (cs : List Column) (h : ds ≠ []) :
    (capBT (.node (cs ++ ds))).cols = colsUp 0 1 cs ++ (capBT (.node ds)).cols := by
  obtain ⟨bs,b,rfl⟩ := (List.eq_nil_or_concat ds).resolve_left h
  rw [List.concat_eq_append,← List.append_assoc,cap_snoc,cap_snoc,Tree.cols,Tree.cols,List.map_append,
    List.append_assoc,colsUp,succ_eq]

theorem cap_gap (l : 0 < n) (p : ℕ) (xs cs : List Column) :
    (capBT (.node (bare p :: (paintAll n p xs ++ cs)))).cols =
    bare (p+1) :: (paintAll (n+1) (p+1) xs ++ (capBT (.node cs)).cols) := by
  have k := paint_up (a:=n) (r:=0) (by omega) p 1 xs
  rw [succ_eq] at k
  by_cases ne : cs = []
  · subst cs;rw [List.append_nil,R5ZStableBT.cap_same]
    · rw [ker_map_cols,Tree.cols,List.map_cons,k];simp only [show (capBT (.node [])).cols = [] from rfl,List.append_nil];rfl
    rw [ker_map_cols,Tree.cols,List.map_cons,k]
    change ¬ R5ZRaiseDescBT.Fix (bare (p+1) :: paintAll (n+1) (p+1) xs)
    simpa only [List.append_nil] using mt (R5ZStableBT.paint_iff (by omega : 1 < n+1) (p+1) xs []).mp
      (by intro a;cases a <;> contradiction)
  rw [← List.cons_append,cap_more _ ne,colsUp,succ_eq,List.map_cons,k,List.cons_append];rfl

theorem keep_iff (i : ∀ e ∈ es, Same f e.2.1.cols e.2.2.cols) (g : ℕ → ℕ) :
    Keep (src es) ↔ Keep (dst g es) := by
  rcases es with _|⟨e,_|⟨a,es⟩⟩ <;> simp [Keep,src,dst]
  exact R5ZRaiseImageBT.empty_same (i _ (.head _))

abbrev Capping (R : Forest → Forest → Prop) (s t : Forward) (f : ℕ → ℕ) (cs ds : List Column) :=
  Link s t f → Live s 0 → f 0 = 0 → ∀ {u v g m}, Move s t f u v g 0 0 1 1 → Live u 0 → g 0 = 0 →
    Align R u v g m (capBT (.node cs)).cols (capBT (.node ds)).cols

theorem cap_end (a : Link s t f) (l : Live s 0) (z : f 0 = 0)
    (h : Move s t f u v g 0 0 1 1) (b : Live u 0) (k : g 0 = 0)
    (x₀ : port (src es) = none) (y₀ : port (dst f es) = none) (r : ∀ e ∈ es, Live s e.1)
    (i : ∀ e ∈ es, Align R (s ++ [some n]) (t ++ [some n]) (extend s t f) (n+1) e.2.1.cols e.2.2.cols)
    (ih : ∀ e ∈ es, Capping R (s ++ [some n]) (t ++ [some n]) (extend s t f) e.2.1.cols e.2.2.cols) :
    Align R u v g m [capCol capBT (src es)] [capCol capBT (dst f es)] := by
  rcases List.eq_nil_or_concat es with rfl|⟨es,⟨p,x,y⟩,rfl⟩
  · exact .keep [] rfl rfl (by simp) (by simp) .nil
  simp only [List.concat_eq_append] at *
  have j : (p,x,y) ∈ es ++ [(p,x,y)] := by simp
  have le : Live s p := r _ j
  have re := fun e w => r e (List.mem_append_left _ w)
  have back := keep_iff (es:=es) (fun _ w => (i _ (List.mem_append_left _ w)).same) f
  have test := and_congr back (fixed_slot a l z le (i _ j).same)
  let q := if Keep (src es) ∧ (p,x) = (0,Tree.empty) then 0 else p+1
  have vl : Live u q := by unfold q;split;exact b;exact h.live p le
  have eq : g q = (if Keep (dst f es) ∧ (f p,y) = (0,Tree.empty) then 0 else f p+1) := by
    dsimp only at test;unfold q;split
    · next t => rw [if_pos (test.mp t),k]
    next t => rw [if_neg (mt test.mpr t)];exact h.agree p le
  let bs := movedSlots 0 0 1 1 es ++ [(q,capBT x,capBT y)]
  have e : capCol capBT (src (es ++ [(p,x,y)])) = src bs := by
    rw [show src (es ++ [(p,x,y)]) = src es ++ [(p,x)] by simp [src],cap_col,← succ_eq,
      source_up es 0 0 1 1];simp only [src,bs,List.map_append,List.map_singleton];rfl
  have d : capCol capBT (dst f (es ++ [(p,x,y)])) = dst g bs := by
    rw [show dst f (es ++ [(p,x,y)]) = dst f es ++ [(f p,y)] by simp [dst],cap_col,← succ_eq,
      target_up h re];simp only [dst,bs,List.map_append,List.map_singleton,eq];rfl
  rw [e,d]
  refine .keep bs (by rw [← e];exact R5ZRaiseDescBT.capPort _ x₀)
    (by rw [← d];exact R5ZRaiseDescBT.capPort _ y₀) ?_ ?_ .nil
  · intro e w
    rcases List.mem_append.mp w with w|w
    · obtain ⟨c,t,rfl⟩ := List.mem_map.mp w;exact h.live _ (re c t)
    obtain rfl := List.mem_singleton.mp w;exact vl
  intro e w
  rcases List.mem_append.mp w with w|w
  · obtain ⟨c,t,rfl⟩ := List.mem_map.mp w
    simp only [shift,ker_map_cols];exact relocate (i _ (List.mem_append_left _ t)) (h.push _ _) _
  obtain rfl := List.mem_singleton.mp w
  have cap := ih _ j (a.push _) (l.append _) (by rw [extend,if_pos l.lt,z])
    (m:=m+1) (h.push _ m) (b.append _) (by rw [extend,if_pos b.lt,k])
  simp only [R5ZPaste.node_cols] at cap;exact cap

theorem cap_one (c : Column) : (capBT (.node [c])).cols = [capCol capBT c] := congrArg Tree.cols (cap_snoc [] c)

theorem cap_exit (e : Exit p cs) : Exit (p+1) (capBT (.node cs)).cols := by
  cases cs with
  | nil => intro _ h;contradiction
  | cons c cs =>
    by_cases eq : cs = []
    · subst cs
      have h : stays (p+1) (capCol capBT c) ≠ true := by
        rw [R5ZRaiseDescBT.capFront];cases c with
        | nil => intro a;contradiction
        | cons a c => exact fun m => (e _ rfl).not_ge (Nat.le_of_succ_le_succ (of_decide_eq_true m))
      rw [cap_one]
      generalize capCol capBT c = u at h ⊢
      intro i j;cases u with
      | nil => contradiction
      | cons b u => obtain rfl := Option.some.inj j;exact lt_of_not_ge (fun l => h (decide_eq_true l))
    rw [show c::cs = [c] ++ cs from rfl,cap_more _ eq]
    intro i j;cases c with
    | nil => contradiction
    | cons b c => obtain rfl := Option.some.inj j;exact Nat.succ_lt_succ (e _ rfl)

theorem cap_align (a : Align R s t f n cs ds) : Capping R s t f cs ds := by
  induction a with
  | nil => intro _ _ _ _ _ _ _ _ _ _;exact .nil
  | @gap s t f n cs ds p xs ys l r i j _ ih =>
    intro w x z u v g m h b k
    rw [cap_gap x.lt,cap_gap (show 0 < t.length by simpa only [z] using (w.live x).lt),← h.left,← h.right]
    have a : g (p+1) = f p+1 := h.agree _ l
    rw [← a]
    refine .gap (h.live _ l) r ?_ ?_ (ih (w.skip _ _) (x.append _) z (h.skip _ _) (b.append _) k)
    · exact cap_exit i
    rw [a];exact cap_exit j
  | @keep s t f n cs ds es i j l r t₀ ir it =>
    intro w x z u v g m h b k
    by_cases eq : cs = []
    · rw [t₀.same.empty.mpr eq,eq,cap_one,cap_one];exact cap_end w x z h b k i j l r ir
    rw [show src es :: cs = [src es] ++ cs from rfl,show dst f es :: ds = [dst f es] ++ ds from rfl,
      cap_more _ eq,cap_more _ (mt t₀.same.empty.mp eq)]
    simp only [colsUp,List.map_singleton,List.singleton_append,source_up es 0 0 1 1,target_up h l]
    refine .keep _ (by rw [← source_up];exact no_port _ i _ _) (by rw [← target_up h l];exact no_port _ j _ _)
      ?_ ?_ (it (w.push _) (x.append _) (by rw [extend,if_pos x.lt,z]) (h.push _ _) (b.append _)
      (by rw [extend,if_pos b.lt,k]))
    · intro e a;obtain ⟨d,j,rfl⟩ := List.mem_map.mp a;exact h.live _ (l _ j)
    intro e a;obtain ⟨d,j,rfl⟩ := List.mem_map.mp a
    simp only [shift,ker_map_cols];exact relocate (r _ j) (h.push _ _) _

theorem lift_align (a : Match R x y) :
    Align R [some 0] [some 0] id 1 (lift x).cols (lift y).cols := by
  have h : Move [some 0] [some 0] id [some 0,some 1] [some 0,some 1]
      (extend [some 0] [some 0] id) 0 0 1 1 := by
    have one (i) (m : Live [some 0] i) : i = 0 := by have : i < 1 := m.lt;omega
    refine ⟨by decide,by decide,rfl,rfl,?_,?_⟩
    · intro i m;rw [one i m];exact ⟨1,rfl⟩
    intro i m;rw [one i m];rfl
  let es : Slots := [(0,.empty,.empty),(0,.empty,.empty)]
  refine .keep es rfl rfl ?_ ?_ (cap_align a root_link ⟨0,rfl⟩ rfl h ⟨0,rfl⟩ rfl)
  · simp [es];exact ⟨0,rfl⟩
  intro e j;simp [es] at j;subst e;exact .nil
end R5ZRaiseJointBT

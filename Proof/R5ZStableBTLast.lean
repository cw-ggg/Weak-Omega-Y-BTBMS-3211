import R5ZStableBTAlign

/-! 最后一笔的两种来源。普通片内部的父号从实际片首开始，故不会误触末笔修正。 -/
set_option maxHeartbeats 1800000
namespace R5ZStableBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaiseDescBT R5ZRenameBT
open R5ZBTMaterial (paint paintAll push paint_ne paint_nil)
variable {cs ds : List Column} {c : Column} {s t : Forward} {n p r : ℕ}
  {f : ℕ → ℕ} {R : Forest → Forest → Prop} {es : Slots}

def EndFix (c : Column) : Prop := tip c = true ∨ ∃ a, c.getLast? = some a ∧ Fix a.2.cols

theorem last_iff (g : cs.getLast? = some c) : Fix cs ↔ EndFix c := by
  constructor
  · intro h
    cases h with
    | atTip k => exact .inl (tip_iff.mpr ⟨_,Option.some.inj (g.symm.trans k)⟩)
    | inner k m t => obtain rfl := Option.some.inj (g.symm.trans k);exact .inr ⟨_,m,t⟩
  rintro (a|⟨⟨p,F⟩,k,t⟩)
  · obtain ⟨p,rfl⟩ := tip_iff.mp a;exact .atTip g
  exact .inner g k t

theorem append_iff (bs : List Column) (h : cs ≠ []) : Fix (bs ++ cs) ↔ Fix cs := by
  obtain ⟨c,g⟩ := Option.isSome_iff_exists.mp
    (Option.isSome_iff_ne_none.mpr (mt List.getLast?_eq_none_iff.mp h))
  exact (last_iff ((List.getLast?_append_of_ne_nil bs h).trans g)).trans (last_iff g).symm

theorem map_end (g : ∀ i, f i ≠ 1) (h : ∀ e ∈ c, ¬ Fix (Tree.map f e.2).cols) :
    ¬ EndFix (Tree.mapCol f c) := by
  rintro (u|⟨e,k,z⟩)
  · obtain ⟨p,q⟩ := tip_iff.mp u
    have m : (1,Tree.empty) ∈ Tree.mapCol f c := by rw [q];simp
    rw [treeMapCol_eq_map] at m
    obtain ⟨x,_,v⟩ := List.mem_map.mp m
    exact g x.1 (congrArg Prod.fst v)
  rw [treeMapCol_eq_map,List.getLast?_map] at k
  obtain ⟨x,l,rfl⟩ := Option.map_eq_some_iff.mp k
  exact h x (List.mem_of_getLast? l) z

theorem map_free (g : ∀ i, f i ≠ 1) (d : Forest) : ¬ Fix (Tree.map f d).cols := by
  induction d using (measure mu).wf.induction with
  | h d ih =>
    rw [ker_map_cols]
    cases k : d.cols.getLast? with
    | none => rw [List.getLast?_eq_none_iff.mp k];intro m;cases m <;> contradiction
    | some c =>
      rw [last_iff (c:=Tree.mapCol f c) (by rw [List.getLast?_map,k];rfl)]
      apply map_end g
      intro a l
      obtain ⟨bs,e⟩ := List.getLast?_eq_some_iff.mp k
      exact ih _ (mu_sub e l)

theorem bare_end (p : ℕ) : ¬ EndFix (bare p) := by
  rintro (a|⟨e,k,t⟩)
  · obtain ⟨_,k⟩ := tip_iff.mp a;simp [bare] at k
  obtain rfl := Option.some.inj (show some (p,Tree.empty) = some e from k)
  cases t <;> contradiction

theorem paint_end (l : 1 < r) (p : ℕ) (c : Column) : ¬ EndFix (paint r p c) := by
  by_cases h : c = []
  · rw [h,paint_nil];exact bare_end p
  have g (i) : push r i ≠ 1 := by simp only [push,shiftVal,zero_le,if_true];omega
  rw [paint_ne h];exact map_end g (fun _ _ => map_free g _)

theorem paint_iff (l : 1 < r) (p : ℕ) (bs cs : List Column) :
    Fix (bare p :: (paintAll r p bs ++ cs)) ↔ Fix cs := by
  by_cases h : cs = []
  · subst cs;rw [List.append_nil]
    refine iff_of_false ?_ (by intro t;cases t <;> contradiction)
    rcases List.eq_nil_or_concat bs with rfl|⟨bs,c,rfl⟩
    · exact mt (last_iff (c:=bare p) rfl).mp (bare_end p)
    rw [List.concat_eq_append,paintAll,List.map_append,List.map_singleton,← List.cons_append]
    exact mt (last_iff List.getLast?_concat).mp (paint_end l _ _)
  rw [← List.cons_append,append_iff _ h]

theorem empty_same {x y : Forest} (h : Same f x.cols y.cols) : x = Tree.empty ↔ y = Tree.empty := by
  cases x;cases y;simpa only [Tree.empty,Tree.node.injEq,Tree.cols] using h.empty.symm

theorem tip_same (a : Link s t f) (l : Live s 1) (k : f 1 = 1)
    (v : ∀ e ∈ es, Live s e.1) (h : ∀ e ∈ es, Same (extend s t f) e.2.1.cols e.2.2.cols) :
    tip (src es) = true ↔ tip (dst f es) = true := by
  rcases es with _|⟨e,_|⟨j,_|⟨b,bs⟩⟩⟩ <;> simp [tip_iff,src,dst]
  have w := (live_cmp a (v j (.tail _ (.head _))) l).eq
  rw [k] at w
  rw [w,empty_same (h e (.head _)),empty_same (h j (.tail _ (.head _)))]

theorem end_same (a : Link s t f) (l : Live s 1) (k : f 1 = 1)
    (v : ∀ e ∈ es, Live s e.1) (h : ∀ e ∈ es, Same (extend s t f) e.2.1.cols e.2.2.cols)
    (ih : ∀ e ∈ es, Fix e.2.1.cols ↔ Fix e.2.2.cols) : EndFix (src es) ↔ EndFix (dst f es) := by
  rw [EndFix,EndFix,tip_same a l k v h,src,dst,List.getLast?_map,List.getLast?_map]
  apply or_congr Iff.rfl
  cases q : es.getLast? with
  | none => simp
  | some e => simp [ih e (List.mem_of_getLast? q)]

theorem aligned_last (u : Align R s t f n cs ds) (a : Link s t f) (l : Live s 1) (k : f 1 = 1) :
    Fix cs ↔ Fix ds := by
  induction u with
  | nil => rfl
  | @gap s t f n cs ds p xs ys _ _ _ _ _ ih =>
    rw [paint_iff l.lt,paint_iff (show 1 < t.length by simpa only [k] using (a.live l).lt)]
    exact ih (a.skip _ _) (l.append _) k
  | @keep s t f n cs ds es _ _ v j w ir it =>
    have g : extend s t f 1 = 1 := by rw [extend,if_pos l.lt,k]
    by_cases m : cs = []
    · have z := w.same.empty.mpr m
      rw [m,z,last_iff (c:=src es) rfl,last_iff (c:=dst f es) rfl]
      exact end_same a l k v (fun e h => (j e h).same) (fun e h => ir e h (a.push _) (l.append _) g)
    rw [show src es :: cs = [src es] ++ cs from rfl,show dst f es :: ds = [dst f es] ++ ds from rfl,
      append_iff _ m,append_iff _ (mt w.same.empty.mp m)]
    exact it (a.push _) (l.append _) g

end R5ZStableBT

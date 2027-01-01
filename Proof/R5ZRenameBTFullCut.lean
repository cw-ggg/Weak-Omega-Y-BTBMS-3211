import R5ZRenameBTFullKey
set_option maxHeartbeats 2000000
namespace R5ZRenameBTFull
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

/-- 真实列和全部同层后文的对应。 -/
structure Place (R : Forest → Forest → Prop) (E F : Forest) (c z : ColAddr)
    (s t : Forward) (f : ℕ → ℕ) (n : ℕ) (es : Slots) : Prop extends Line R s t f n es where
  old : c.num 0 = s.length
  new : z.num 0 = t.length
  source : E.colAt c = some (src es)
  target : F.colAt z = some (dst f es)
  next : Align R (s ++ [some n]) (t ++ [some n]) (extend s t f) (n+1) (follow E c) (follow F z)

theorem cursor_pair {α : Type} {x y a b : α → Key} {l h : List α}
    (t : ∀ e ∈ l, ∀ v ∈ h, Cmp (x e) (y v) (a e) (b v)) :
    cursor (l.map x) (h.map y) = cursor (l.map a) (h.map b) := by
  induction l generalizing h with
  | nil => simp [cursor]
  | cons e l ih =>
    induction h with
    | nil => simp [cursor]
    | cons v h j =>
      have c := t _ (.head _) _ (.head _)
      simp only [List.map_cons,cursor,c.lt,c.eq]
      split
      · exact congrArg Nat.succ (ih (h:=v::h) (fun _ m => t _ (.tail _ m)))
      split
      · exact congrArg Nat.succ (ih (h:=h) (fun _ m _ n => t _ (.tail _ m) _ (.tail _ n)))
      exact j (fun _ m _ n => t _ m _ (.tail _ n))

abbrev cursorAt (E : Forest) (c o : ColAddr) (k : ℕ) :=
  pos (R5Z.Phys.row E o) (query E c k)

theorem cursor_at (ord : Preserves R) (l : Place R E F o w s t f n es)
    (h : Place R E F c z u v g m us) (a : Before s t f u v g) (k : ℕ) :
    cursorAt E c o k = cursorAt F z w k := by
  simp only [cursorAt,pos,query,cutQuery,cursor_nu,R5Z.Phys.row,R5Z.Phys.raw,l.source,l.target,
    h.source,h.target,Option.getD_some,l.old,l.new,h.old,h.new,keys,priceRow,src,dst,
    List.map_map,Function.comp_def,← List.map_take]
  exact cursor_pair (fun _ b _ e => key_cmp ord l.link h.link a (l.high _ b) (h.high _ (List.mem_of_mem_take e)))

theorem columns (ord : Preserves R) (l : Line R s t f n es)
    (h : Line R u v g m us) (a : Before s t f u v g) :
    Cmp (tokens (Tree.mapCol (shiftVal s.length (u.length-s.length)) (src es))) (tokens (src us))
      (tokens (Tree.mapCol (shiftVal t.length (v.length-t.length)) (dst f es))) (tokens (dst g us)) := by
  have e := a.move l.link
  rw [source_up es s.length t.length (u.length-s.length) (v.length-t.length),target_up e l.live]
  apply rows h.link _ h.live
  · intro x k y j
    obtain ⟨w,b,rfl⟩ := List.mem_map.mp k
    exact height_cmp ord l.link h.link a (l.high _ b) (h.high _ j)
  intro x k;obtain ⟨w,b,rfl⟩ := List.mem_map.mp k;exact e.live _ (l.live _ b)

theorem suffix_cmp (ord : Preserves R) (l : Place R E F o w s t f n es)
    (h : Place R E F c z u v g m us) (a : Before s t f u v g) (j k : ℕ) :
    Cmp (suffix E c k) (shift (o.num 0) (c.num 0-o.num 0) (suffix E o j))
      (suffix F z k) (shift (w.num 0) (z.num 0-w.num 0) (suffix F w j)) := by
  have r := relocate l.next ((a.move l.link).push n m) (m+1)
  have t := compare_all ord h.next (h.link.push _) r
  simp only [suffix,R5Z.Phys.raw,l.old,l.new,h.old,h.new,l.source,l.target,h.source,h.target,
    Option.getD_some,ker_shift_node,List.map_cons,src,dst,← List.map_drop]
  exact board_cmp.mpr ((columns ord (l.toLine.drop j) (h.toLine.drop k) a).flip.cons t)
end R5ZRenameBTFull

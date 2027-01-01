import R5ZLiftRenameBTBooks

/-! 依升层读序把新片填回。普通对齐的左栈 u 还允许双裸的第二父号 0。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZLiftRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u : Forward} {f : ℕ → ℕ} {n p : ℕ}
  {cs ds : List Column} {c : Column} {ls vs : List Layer}

structure Stacks (s t u : Forward) (f : ℕ → ℕ) : Prop where
  link : Link s t f
  same : u.length = s.length
  live : ∀ {i}, Live s i → Live u i
  zero : Live u 0
  fix : f 0 = 0
  absent : ¬Live t 0
  pos : 0 < t.length

theorem Stacks.push (a : Stacks s t u f) (n : ℕ) :
    Stacks (s ++ [some n]) (t ++ [some n]) (u ++ [some n]) (extend u t f) := by
  have eq : extend u t f = extend s t f := by unfold extend;rw [a.same]
  refine ⟨by rw [eq];exact a.link.push _,by simp [a.same],?_,a.zero.append _,
    by rw [extend,if_pos a.zero.lt,a.fix],?_,by simp⟩
  · intro i h
    rcases h.split with l|l
    · exact (a.live l).append _
    rw [l,← a.same];exact ⟨n,List.getElem?_concat_length⟩
  intro l;exact a.absent (l.split.resolve_right a.pos.ne)

theorem Stacks.skipBoth (a : Stacks s t u f) (i j : ℕ) :
    Stacks (skip s i) (skip t j) (skip u i) f :=
  ⟨a.link.skip _ _,by simp [skip,a.same],fun l => (a.live (unskip l)).append _,a.zero.append _,
    a.fix,fun l => a.absent (unskip l),by have := a.pos;simp [skip];omega⟩

def Fill (R : Forest → Forest → Prop) (s : Forward) (n : ℕ) (cs : List Column) : Prop :=
  ∀ {t u f}, Stacks s t u f → ∀ {vs}, List.Forall₂ (Piece R) (read true s n cs).2 vs →
    ∃ ds, Align R u t f n cs ds ∧ read true t n ds = ((read true s n cs).1,vs)

theorem divide {as bs : List Layer} (g : List.Forall₂ (Piece R) (as ++ bs) vs) :
    ∃ xs ys, vs = xs ++ ys ∧ List.Forall₂ (Piece R) as xs ∧ List.Forall₂ (Piece R) bs ys := by
  induction as generalizing vs with
  | nil => exact ⟨[],_,rfl,.nil,g⟩
  | cons a as ih =>
    cases g with
    | cons l g =>
      obtain ⟨xs,ys,rfl,w,z⟩ := ih g
      exact ⟨_::xs,ys,rfl,.cons l w,z⟩

theorem fill_row (a : Stacks s t u f) (l : ∀ e ∈ c, Live s e.1)
    (ih : ∀ e ∈ c, Fill R (s ++ [some n]) (n+1) e.2.cols)
    (g : List.Forall₂ (Piece R) (row true s n c).2 vs) :
    ∃ es : Slots, c = src es ∧ MatchRow f c (dst f es) ∧ (∀ e ∈ es, Live s e.1) ∧
      (∀ e ∈ es, Align R (u ++ [some n]) (t ++ [some n]) (extend u t f) (n+1) e.2.1.cols e.2.2.cols) ∧
      row true t n (dst f es) = ((row true s n c).1,vs) := by
  induction c generalizing vs with
  | nil => cases g;exact ⟨[],rfl,⟨by simp [dst],rfl,rfl⟩,by simp,by simp,rfl⟩
  | cons e c rec =>
    obtain ⟨p,⟨cs⟩⟩ := e
    change List.Forall₂ _ ((read true (s ++ [some n]) (n+1) cs).2 ++ (row true s n c).2) vs at g
    obtain ⟨xs,ys,rfl,gx,gy⟩ := divide g
    obtain ⟨ds,b,w⟩ := ih _ (.head _) (a.push n) gx
    obtain ⟨es,e,md,v,k,y⟩ := rec (fun _ r => l _ (.tail _ r)) (fun _ r => ih _ (.tail _ r)) gy
    have lp : Live s p := l _ (.head _)
    have q : extend u t f = extend s t f := by unfold extend;rw [a.same]
    refine ⟨(p,.node cs,.node ds)::es,congrArg (List.cons _) e,
      match_cons (by rw [←q];exact b.same) md,List.forall_mem_cons.mpr ⟨lp,v⟩,
      List.forall_mem_cons.mpr ⟨b,k⟩,?_⟩
    change read true _ _ ds = ((read true _ _ cs).1,_) at w
    let x := read true (t ++ [some n]) (n+1) ds
    let r := read true (s ++ [some n]) (n+1) cs
    change (Row.entry (key t (f p)) x.1 (row true t n (dst f es)).1,x.2 ++ (row true t n (dst f es)).2) =
      (Row.entry (key s p) r.1 (row true s n c).1,xs ++ ys)
    unfold x;rw [a.link.key lp,w,y]

theorem start_piece {v : Layer} (b : R5ZTreeBT.Blocks v) (r p : ℕ) (e : putLayer r p v ≠ []) :
    ∃ d bs, putLayer r p v = d::bs ∧ trigger true d = some p := by
  obtain ⟨ls,z⟩ := v
  cases ls with
  | cons => exact ⟨_,_,rfl,rfl⟩
  | nil =>
    rcases (show R5ZTreeBT.Base z from b.1) with rfl|⟨cs,h⟩
    · exact (e rfl).elim
    rw [put_nil,h];exact ⟨_,_,rfl,rfl⟩

theorem fill_gap (g : trigger true c = some p) (l : Live s p)
    (inv : putLayer s.length p (readLayer true s.length p (c::segment p cs)) = c::segment p cs)
    (safe : Safe true (skip s (c::segment p cs).length) n (cs.dropWhile (stays p)))
    (ih : Fill R (skip s (c::segment p cs).length) n (cs.dropWhile (stays p))) : Fill R s n (c::cs) := by
  intro t u f a vs j
  rw [read_cons,g] at j
  cases j with
  | @cons _ v _ vs h k =>
    have r := (a.link.live l).lt
    have w := h.2.2 (n:=n) (t:=t) (f:=f) (a.live l) r a.zero a.fix
    rw [a.same,inv] at w
    obtain ⟨d,bs,b,bg⟩ := start_piece h.2.1 t.length (f p) (fun e => List.cons_ne_nil _ _ (w.same.empty.mp e))
    rw [b] at w
    have z := a.skipBoth (c::segment p cs).length (d::bs).length
    obtain ⟨ds,al,eq⟩ := ih z k
    have ex := exit_drop p cs
    have ey := shifted_exit z.link (l.append _) ex safe al.same
    have hi := R5ZTreeBT.put_high l.lt h.1
    rw [inv] at hi
    have hj := R5ZTreeBT.put_high r h.2.1
    rw [b] at hj
    obtain ⟨cut,tail⟩ := split_segment (List.forall_mem_cons.mp hj).2 ey
    have val : readLayer true t.length (f p) (d::bs) = v := by
      rw [←b,readLayer,if_pos rfl,R5ZTreeBT.peel_put r h.2.1]
    have full := splice w (fun _ m => of_decide_eq_true (hi _ m))
      (fun _ m => of_decide_eq_true (hj _ m)) ex ey al
    rw [List.cons_append,segment,List.takeWhile_append_dropWhile,List.cons_append] at full
    refine ⟨_,full,?_⟩
    rw [read_cons,bg,read_cons true s n c cs,g]
    dsimp only;rw [cut,tail,eq,a.link.key l,val]

theorem fill (b : Safe true s n cs) : Fill R s n cs := by
  induction b with
  | nil =>
    intro t u f a vs g
    rw [read_nil] at g;cases g;exact ⟨[],.nil,rfl⟩
  | gap e l i g ih => exact fill_gap e l i g ih
  | @keep s n c cs e l _ _ ir it =>
    intro t u f a vs h
    rw [read_cons,e] at h
    dsimp only at h
    obtain ⟨xs,ys,rfl,gx,gy⟩ := divide h
    obtain ⟨es,rfl,md,v,b,y⟩ := fill_row a l ir gx
    obtain ⟨ds,z,w⟩ := it (a.push n) gy
    have p := R5ZStableBT.port_none e
    have q := md.low;rw [p] at q
    have k : trigger true (dst f es) = none := by
      cases j : trigger true (dst f es) with
      | none => rfl
      | some i =>
        rcases trigger_iff.mp j with j|⟨_,j⟩
        · rw [j] at q;contradiction
        have m : (0,Tree.empty) ∈ dst f es := by rw [j];exact .tail _ (.head _)
        obtain ⟨x,m,g⟩ := List.mem_map.mp m
        have t0 : f x.1 = 0 := congrArg Prod.fst g
        exact (a.absent (t0 ▸ a.link.live (v x m))).elim
    refine ⟨_,.keep es p q (fun _ m => a.live (v _ m)) b z,?_⟩
    rw [read_cons,k,read_cons true s n _ cs,e]
    dsimp only
    unfold R5ZZoneBTRun.row at y
    rw [w,y]
end R5ZLiftRenameBT

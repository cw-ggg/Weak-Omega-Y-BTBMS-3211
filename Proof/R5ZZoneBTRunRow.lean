import R5ZZoneBTRunPaint

/-! 沿附高分配新的先序值表，保持首父及单裸判别。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial

variable {s t : Forward} {f : ℕ → ℕ} {n : ℕ} {m : Bool}
  {c : Column} {cs ds : List Column} {vs : List Forest}

def Replay (m : Bool) (s : Forward) (n : ℕ) (cs : List Column) :=
  ∀ (t : Forward) (f : ℕ → ℕ), Link s t f → ∀ vs : List Forest, Good vs →
    vs.length = (read m s n cs).2.length → ∃ ds, Safe false t n ds ∧ Same f cs ds ∧
      read false t n ds = ((read m s n cs).1,vs.map plain)

structure MatchRow (f : ℕ → ℕ) (c d : Column) : Prop where
  empty : d = [] ↔ c = []
  head : first d = (first c).map f
  low : port d = (port c).map f

theorem match_cons {p : ℕ} {c d : Column} (h : Same (extend s t f) cs ds) (r : MatchRow f c d) :
    MatchRow f ((p,.node cs)::c) ((f p,.node ds)::d) := by
  refine ⟨by simp,rfl,?_⟩
  by_cases k : c = []
  · have v := r.empty.mpr k;subst c;subst d
    by_cases e : cs = []
    · have g := h.empty.mpr e;subst cs;subst ds;rfl
    obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil e
    obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil (mt h.empty.mp (by simp))
    rfl
  obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil k
  obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil (mt r.empty.mp (by simp))
  cases cs <;> cases ds <;> rfl

theorem partition {a b : ℕ} (g : Good vs) (e : vs.length = a+b) :
    ∃ xs ys, vs = xs ++ ys ∧ Good xs ∧ Good ys ∧ xs.length = a ∧ ys.length = b := by
  refine ⟨vs.take a,vs.drop a,(List.take_append_drop _ _).symm,
    fun _ m => g _ (List.mem_of_mem_take m),fun _ m => g _ (List.mem_of_mem_drop m),?_,?_⟩
  · rw [List.length_take,e,min_eq_left (by omega)]
  rw [List.length_drop,e];omega

theorem replay_row (a : Link s t f) (l : ∀ e ∈ c, Live s e.1)
    (ih : ∀ e ∈ c, Replay m (s ++ [some n]) (n+1) e.2.cols)
    (g : Good vs) (z : vs.length = (row m s n c).2.length) :
    ∃ d : Column, MatchRow f c d ∧ (∀ e ∈ d, Live t e.1) ∧
      (∀ e ∈ d, Safe false (t ++ [some n]) (n+1) e.2.cols) ∧
      row false t n d = ((row m s n c).1,vs.map plain) := by
  induction c generalizing vs with
  | nil =>
    have y : vs = [] := List.length_eq_zero_iff.mp z
    subst vs;exact ⟨[],⟨by simp,rfl,rfl⟩,by simp,by simp,rfl⟩
  | cons e c rec =>
    obtain ⟨p,⟨cs⟩⟩ := e
    change vs.length = ((read m (s ++ [some n]) (n+1) cs).2 ++ (row m s n c).2).length at z
    rw [List.length_append] at z
    obtain ⟨xs,ys,rfl,gx,gy,lx,ly⟩ := partition g z
    obtain ⟨ds,sd,b,w⟩ := ih _ (.head _) _ _ (a.push n) _ gx lx
    obtain ⟨d,md,u,v,y⟩ := rec (fun _ r => l _ (.tail _ r)) (fun _ r => ih _ (.tail _ r)) gy ly
    have lp : Live s p := l _ (.head _)
    refine ⟨(f p,.node ds)::d,match_cons b md,List.forall_mem_cons.mpr ⟨a.live lp,u⟩,
      List.forall_mem_cons.mpr ⟨sd,v⟩,?_⟩
    change read false _ _ ds = ((read m _ _ cs).1,_) at w
    let x := read false (t ++ [some n]) (n+1) ds
    let q := read m (s ++ [some n]) (n+1) cs
    change (Row.entry (key t (f p)) x.1 (row false t n d).1,x.2 ++ (row false t n d).2) =
      (Row.entry (key s p) q.1 (row m s n c).1,(xs ++ ys).map plain)
    unfold x;rw [a.key lp,w,y,List.map_append]
end R5ZZoneBTRun

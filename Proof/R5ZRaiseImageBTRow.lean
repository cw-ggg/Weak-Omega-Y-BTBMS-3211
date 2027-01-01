import R5ZRaiseImageBTDirectory
set_option maxHeartbeats 2200000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial (paintAll)
open R5ZRaisedBT (Outer)
variable {s t : Forward} {f : ℕ → ℕ} {p n : ℕ}
  {c : Column} {cs ds : List Column} {vs : List Layer}

/-- 升层片装回时，保留槽不能引入旧零。 -/
def NoZero (t : Forward) := ¬ Live t 0

theorem NoZero.push (u : NoZero t) (k : 0 < t.length) : NoZero (t ++ [some n]) := by
  intro l;exact u (l.split.resolve_right (by omega))

def Fill (s : Forward) (n : ℕ) (cs : List Column) :=
  ∀ (t : Forward) (f : ℕ → ℕ), Link s t f → NoZero t → 0 < t.length →
    ∀ vs : List Layer, (∀ l ∈ vs, Solid l) →
    vs.length = (read true s n cs).2.length → ∃ ds, Safe true t n ds ∧ Same f cs ds ∧
      read true t n ds = ((read true s n cs).1,vs)

-- 逐槽划分沿用 R5ZZoneBTRunRow 的顺序。
theorem divide {a b : ℕ} (g : (∀ l ∈ vs, Solid l)) (e : vs.length = a+b) :
    ∃ xs ys, vs = xs ++ ys ∧ (∀ l ∈ xs, Solid l) ∧ (∀ l ∈ ys, Solid l) ∧ xs.length = a ∧ ys.length = b := by
  refine ⟨vs.take a,vs.drop a,(List.take_append_drop _ _).symm,
    fun _ m => g _ (List.mem_of_mem_take m),fun _ m => g _ (List.mem_of_mem_drop m),?_,?_⟩
  · rw [List.length_take,e,min_eq_left (by omega)]
  rw [List.length_drop,e];omega

theorem fill_row (a : Link s t f) (z0 : NoZero t) (k0 : 0 < t.length) (l : ∀ e ∈ c, Live s e.1)
    (ih : ∀ e ∈ c, Fill (s ++ [some n]) (n+1) e.2.cols)
    (g : (∀ l ∈ vs, Solid l)) (z : vs.length = (row true s n c).2.length) :
    ∃ d : Column, MatchRow f c d ∧ (∀ e ∈ d, Live t e.1) ∧
      (∀ e ∈ d, Safe true (t ++ [some n]) (n+1) e.2.cols) ∧
      row true t n d = ((row true s n c).1,vs) := by
  induction c generalizing vs with
  | nil =>
    have y : vs = [] := List.length_eq_zero_iff.mp z
    subst vs;exact ⟨[],⟨by simp,rfl,rfl⟩,by simp,by simp,rfl⟩
  | cons e c rec =>
    obtain ⟨p,⟨cs⟩⟩ := e
    change vs.length = ((read true (s ++ [some n]) (n+1) cs).2 ++ (row true s n c).2).length at z
    rw [List.length_append] at z
    obtain ⟨xs,ys,rfl,gx,gy,lx,ly⟩ := divide g z
    obtain ⟨ds,sd,b,w⟩ := ih _ (.head _) _ _ (a.push n) (z0.push k0) (by simp) _ gx lx
    obtain ⟨d,md,u,v,y⟩ := rec (fun _ r => l _ (.tail _ r)) (fun _ r => ih _ (.tail _ r)) gy ly
    have lp : Live s p := l _ (.head _)
    refine ⟨(f p,.node ds)::d,match_cons b md,List.forall_mem_cons.mpr ⟨a.live lp,u⟩,
      List.forall_mem_cons.mpr ⟨sd,v⟩,?_⟩
    change read true _ _ ds = ((read true _ _ cs).1,_) at w
    let x := read true (t ++ [some n]) (n+1) ds
    let q := read true (s ++ [some n]) (n+1) cs
    change (Row.entry (key t (f p)) x.1 (row true t n d).1,x.2 ++ (row true t n d).2) =
      (Row.entry (key s p) q.1 (row true s n c).1,xs ++ ys)
    unfold x;rw [a.key lp,w,y]
end R5ZRaiseImageBT

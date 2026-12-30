import R5SeriesFigureCycleFamily

/-! 从原始父号直接构造两种偏移的真实上确界及每个新相邻段内的共尾族。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Cycle
open R5WReselectReview (Cut)
open Grid (dbl)
variable {K j r i m : ℕ} {p q s : Data}

theorem tight_iff (a : Roof K j r p) (g : 0 < r) (d : Short K q) (l : q.2 < p.2) :
    Tight j r (pack j r p q) ↔ j = r+1 ∧ q = unit K ∧ All.first p.2 r = 0 := by
  have b := Fall.marked a g d l
  have w := (b.occ.window a g).before b.limit.matched.1.rank
  have h := a.public.2.2
  have e : (cols (pack j r p q))[r]? = (cols p)[r]? := by
    rw [← List.getElem?_take_of_lt h,w,List.getElem?_take_of_lt h]
  constructor
  · intro t
    exact ⟨t.1,tiny a d t,All.left_dbl (m:=0) (e.symm.trans t.2.2)⟩
  rintro ⟨u,rfl,y⟩
  have v : 2 ≤ r := a.public.2.1.resolve_left g.ne'
  obtain ⟨_,_,_,k,z⟩ := All.column a.good v (by rw [a.len];omega)
  rw [y] at k z
  rw [Nat.eq_zero_of_le_zero k] at z
  exact ⟨u,by rw [width_pack a,Nest.Floor.wide (unit K)];rfl,e.trans z⟩

theorem example_tight (K i m : ℕ) : Tight (3+i+m) (2+i) (Wave.start K i m) ↔ i = 0 ∧ m = 0 := by
  have a := Wave.roof K i m
  have g : 0 < 2+i := by omega
  rw [Wave.start,tight_iff a g (short_unit _) (a.lower g)]
  constructor
  · rintro ⟨v,_,h⟩
    obtain rfl : m = 0 := by omega
    refine ⟨?_,rfl⟩
    by_contra k
    rw [Wave.base,Nest.Floor.many_zero,Fall.directBase_eq] at h
    obtain ⟨f,b⟩ := Nest.base_last K i
    have y := All.left_dbl (b.adjacent (i:=2+i) (by omega) (by rw [f.len];omega))
    omega
  rintro ⟨rfl,rfl⟩
  refine ⟨rfl,rfl,?_⟩
  obtain ⟨w,k,_⟩ := All.column a.good (i:=2) le_rfl (by rw [a.len];omega)
  exact k.resolve_right (not_le.mpr w)

def direct (K i m n u k : ℕ) := Fall.sample K (point (Wave.start K i m) (n+1) u) k

theorem examples (K i m n u : ℕ) :
    let s := Wave.start K i m
    let z := limit (3+i+m) (2+i) s
    Success z ∧ (Wave.Success z ↔ i = 0 ∧ m = 0) ∧ (Added z ↔ ¬(i = 0 ∧ m = 0)) ∧
      next z n = iterate s (n+if i = 0 ∧ m = 0 then 0 else 1) ∧
      Success (next z n) ∧ Added (iterate s (n+2)) ∧
      (∀ k, Added (direct K i m n u k)) ∧ StrictMono (fun k => (direct K i m n u k).2) ∧
      ∀ w : Cut, w.val.val < (point s (n+1) (u+1)).2 → ∃ k, w.val.val < (direct K i m n u k).2 := by
  have a := Wave.roof K i m
  have g : 0 < 2+i := by omega
  have d : Shape K true (unit K) := .base (.one _)
  have l := a.lower g
  obtain ⟨f,b,e,_⟩ := limit_exact a g d l
  have t := example_tight K i m
  have c := children (Fall.marked a g d.short l) n
  refine ⟨f,b.trans t,e.trans t.not,?_,?_,added_iter a g d l _,series a g d l n u⟩
  · rw [Wave.start] at t;simpa only [offset,Wave.start,t] using c
  rw [Wave.start,c];exact (Shape.iter a g d l _).pair

end R5Series.Figure.Gate.Cycle

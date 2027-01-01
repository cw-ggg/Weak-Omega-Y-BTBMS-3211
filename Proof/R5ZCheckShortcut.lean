import R5ZCheckChain

/-!
C++ 的正纯链捷径，紧凑 BT 次数表的单侧识别与原生域。
只处理该分支接受的语法，其他输入留给常规入口。
-/
set_option maxHeartbeats 1500000
namespace R5ZCheck.Shortcut
open R5ZCheck.Chain
open BTBMS (Forest)
open R5WReselectReview (point)

abbrev Tiers := Forest × List ℕ
abbrev Plan := List Group × ℕ

/-- 形状里宿主的保留编号每次只增 1。 -/
def shape (z n : ℕ) := Nat.rec (motive := fun _ => ℕ → Forest) (fun _ => .empty)
  (fun _ t j => .node [[(j,.empty),(0,t (j+1))]]) n z

def levels (ds : List ℕ) (e : ℕ) := ds.flatMap (fun d => [d+1,0]) ++ [e]

def compact (p : Plan) : Tiers :=
  (.node [[],[(0,shape 1 (digits p.1).length)]],levels (digits p.1) p.2)

/-- `tiers.cpp` 的展开规则在此语法上的精确图。
第一项是保留号，第二项是展开后的实际零基号。 -/
inductive Height : ℕ → ℕ → Forest → List ℕ → Forest → Prop
  | last (z v e : ℕ) : Height z v .empty [e]
      (.node (List.replicate e [(v,.empty),(v,.empty)]))
  | more {z v d : ℕ} {t x : Forest} {ls : List ℕ} :
      Height (z+1) (v+d+1) t ls x → Height z v
        (.node [[(z,.empty),(0,t)]]) ((d+1) :: 0 :: ls)
        (.node (List.replicate d [(v,.empty),(v,.empty)] ++ [[(v,.empty),(0,x)]]))

def Materializes (t : Tiers) (f : Forest) : Prop :=
  ∃ a x, t.1 = .node [[],[(0,a)]] ∧ f = .node [[],[(0,x)]] ∧ Height 1 1 a t.2 x

theorem height (z v : ℕ) (ds : List ℕ) (e : ℕ) :
    Height z v (shape z ds.length) (levels ds e) (inner v ds e) := by
  induction ds generalizing z v with
  | nil => exact .last z v e
  | cons d ds ih => exact Height.more (ih (z+1) (v+d+1))

theorem unique {z v : ℕ} {a x : Forest} {ls : List ℕ} (h : Height z v a ls x)
    {y : Forest} (k : Height z v a ls y) : x = y := by
  induction h generalizing y with
  | last => cases k;rfl
  | more _ ih =>
    cases k with
    | more w => rw [ih w]

theorem expansion (p : Plan) (x : Forest) : Materializes (compact p) x ↔ x = encode p.1 p.2 := by
  constructor
  · rintro ⟨a,y,r,rfl,k⟩
    have q : a = shape 1 (digits p.1).length := by simpa [compact] using r.symm
    rw [q] at k
    rw [unique k (height 1 1 _ _)]
    rfl
  rintro rfl
  exact ⟨_,_,rfl,rfl,height 1 1 _ _⟩

/-- 合并一段相同的正次数。 -/
def push (u : ℕ) (gs : List Group) : List Group :=
  match gs with
  | [] => [(u,1)]
  | g :: t => if g.1 = u then (u,g.2+1) :: t else (u,1) :: g :: t

def add (u : ℕ) (p : Plan) : Plan :=
  if u = 0 then p else if p.2 = 0 then ([],u) else (push u p.1,p.2)

/-- 从里向外读，最后再检验完整的 0 槽和形状。 -/
def read (ls : List ℕ) : Plan := ls.foldr add ([],0)

theorem read_cons (d : ℕ) (ds : List ℕ) (e : ℕ) :
    read (levels (d :: ds) e) = add (d+1) (read (levels ds e)) := rfl

theorem first_push (d : ℕ) (gs : List Group) (h : ∀ a ∈ gs, a.1 < d+1) :
    push (d+1) gs = (d+1,1) :: gs := by
  cases gs with
  | nil => rfl
  | cons g _ => rw [push,if_neg (h g (.head _)).ne]

theorem repeat_read (d m e : ℕ) (gs : List Group) (h : ∀ a ∈ gs, a.1 < d+1) (ep : 0 < e)
    (r : read (levels (digits gs) e) = (gs,e)) :
    read (levels (List.replicate (m+1) d ++ digits gs) e) = ((d+1,m+1) :: gs,e) := by
  induction m with
  | zero =>
    change read (levels (d :: digits gs) e) = _
    rw [read_cons,r]
    simp [add,ep.ne',first_push d gs h]
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,read_cons,ih]
    simp [add,push,ep.ne']

theorem parse (p : Plan) (h : Legal p.1 p.2) : read (compact p).2 = p := by
  obtain ⟨gs,e⟩ := p
  change read (levels (digits gs) e) = (gs,e)
  change Legal gs e at h
  induction gs with
  | nil =>
    change add e ([],0) = _
    simp [add,h.1.ne']
  | cons g gs ih =>
    obtain ⟨ep,v,w⟩ := h
    obtain ⟨l,t⟩ := List.pairwise_cons.mp v
    have r := ih ⟨ep,t,fun a m => w a (.tail _ m)⟩
    obtain ⟨d,m⟩ := g
    have g := w (d,m) (.head _)
    change e < d ∧ 0 < m at g
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.2.ne'
    exact repeat_read d m e gs l ep r

def readBT (t : Tiers) : Option Plan :=
  let p := read t.2
  if Legal p.1 p.2 ∧ compact p = t then some p else none

theorem readBT_iff (t : Tiers) (p : Plan) :
    readBT t = some p ↔ Legal p.1 p.2 ∧ compact p = t := by
  constructor
  · simp only [readBT]
    split
    · next h => intro e;rw [← Option.some.inj e]; exact h
    simp
  rintro ⟨h,rfl⟩
  simp [readBT,parse p h,h]

/-- 只要紧凑表按这一路读回，展开表唯一且确属普通 3211 严格初段。 -/
theorem native {t : Tiers} {p : Plan} (h : readBT t = some p) :
    ∃ x : Forest, Materializes t x ∧ (∀ y, Materializes t y → y = x) ∧
      R5TriProbe.follow point.val (path p.1 p.2) = some x ∧ BTBMS.IsStd x ∧ x < point.val := by
  obtain ⟨q,rfl⟩ := (readBT_iff _ _).mp h
  exact ⟨encode p.1 p.2,(expansion p _).mpr rfl,fun _ u => (expansion p _).mp u,standard _ _ q⟩

/-- 相同紧凑表不可能反读出两组不同的合法参数。 -/
theorem unique_plan {p q : Plan} (h : Legal p.1 p.2) (k : Legal q.1 q.2)
    (u : compact p = compact q) : p = q := by
  rw [← parse p h,u,parse q k]

end R5ZCheck.Shortcut

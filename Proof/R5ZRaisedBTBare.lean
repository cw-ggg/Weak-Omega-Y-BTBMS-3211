import R5ZRaisedBTDescent
set_option maxHeartbeats 1950000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial (strong_max)
open R5ZPaste (node_cols)
variable {d y : Forest} {cs ds : List Column} {c : Column} {n : ℕ}
  {s t : Forward} {f : ℕ → ℕ} {R : Layer → Forest → Prop}

def NoBare (d : Forest) := ∀ i m, m ∈ visits i d → port m.current = none

def Clear (cs : List Column) := ∀ c ∈ cs, port c = none ∧ ∀ e ∈ c, NoBare e.2

theorem whole_clear (a : Clear d.cols) : NoBare d := by
  intro i m g
  cases i with
  | zero => contradiction
  | succ i =>
    obtain ⟨bs,c,cs,t,b⟩ := visit_iff.mp g
    have z := a c (by rw [t];simp)
    rcases b with ⟨es,p,G,w,m,e,k,rfl⟩|⟨_,rfl⟩
    · exact z.2 (p,G) (by rw [e];simp) i m k
    exact z.1

theorem row_blank (h : (R5ZZoneBTRun.row true s n c).2 = []) :
    ∀ e ∈ c, (read true (s ++ [some n]) (n+1) e.2.cols).2 = [] := by
  induction c with
  | nil => simp
  | cons e c ih =>
    unfold R5ZZoneBTRun.row at h
    rw [gather_cons] at h
    obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp h
    exact List.forall_mem_cons.mpr ⟨a,ih b⟩

def Next (s : Forward) (f : ℕ → ℕ) := ∀ i, Live s i → f i + 1 = i

theorem Next.push (v : Next s f) (k : t.length+1 = s.length) :
    Next (s ++ [some n]) (extend s t f) := by
  intro i l
  rcases l.split with h|rfl
  · rw [extend,if_pos h.lt,v _ h]
  rw [extend,if_neg (lt_irrefl _),k]

theorem Align.blank (a : Align R s t f n cs ds) (h : (read true s n cs).2 = [])
    (v : Next s f) (k : t.length+1 = s.length) :
    Clear cs ∧ Tree.map Nat.succ (.node ds) = .node cs := by
  induction a with
  | nil => exact ⟨fun _ h => (List.not_mem_nil h).elim,rfl⟩
  | gap _ g => rw [read_cons,g] at h;contradiction
  | @keep s t f n cs ds es g _ l _ _ ir it =>
    rw [read_cons,g] at h
    obtain ⟨x,y⟩ := List.append_eq_nil_iff.mp h
    have z := row_blank (s:=s) (n:=n) (c:=src es) x
    have eq : (t ++ [some n]).length+1 = (s ++ [some n]).length := by simp [k]
    have m := it y (v.push k) eq
    have u := fun e (w : e ∈ es) => ir e w (z _ (List.mem_map_of_mem w)) (v.push k) eq
    constructor
    · refine List.forall_mem_cons.mpr ⟨⟨?_,?_⟩,m.1⟩
      · cases q : port (src es) with
        | none => rfl
        | some => rw [port_iff.mp q] at g;contradiction
      intro e w;obtain ⟨a,j,rfl⟩ := List.mem_map.mp w
      exact whole_clear (u a j).1
    have tail := congrArg Tree.cols m.2
    rw [ker_map_cols,Tree.cols,Tree.cols] at tail
    rw [Tree.map,treeMapCols_eq_map,List.map_cons,tail,treeMapCol_eq_map,dst,List.map_map]
    congr 2
    apply List.map_congr_left
    intro a j
    have q := (u a j).2
    rw [node_cols,node_cols] at q
    change (f a.1+1,Tree.map Nat.succ a.2.2) = (a.1,a.2.1)
    rw [v _ (l _ j),q]

theorem blank_best (u : Supplied d) (a : Clear d.cols.tail) : best d = primary d := by
  obtain ⟨db,x,y,h⟩ := R5ZPaste.supplied_iff.mp u
  have no : NoBare d := by
    obtain ⟨cs,g⟩ := db.start
    rw [g,List.tail_cons] at a
    apply whole_clear;rw [g]
    refine List.forall_mem_cons.mpr ⟨⟨rfl,?_⟩,a⟩
    intro e m;simp [doubleRoot,lowRoot] at m;subst e
    exact whole_clear (fun _ m => (List.not_mem_nil m).elim)
  refine le_antisymm ?_ (best_primary db)
  rcases best_cases d with rfl'|⟨m,t,w,k⟩
  · rw [rfl',rootBT,primary,material,rooted,board_le]
    exact List.cons_le_cons _ (le_of_not_gt (List.not_lt_nil _))
  rw [k]
  refine (strong_max db h t w).resolve_left ?_
  rintro ⟨p,f⟩;have b := no _ _ t;rw [f] at b;contradiction

theorem Raised.blank {b : Book} (a : Raised b d y) (h : (lifted d).2 = []) :
    y = primary d ∧ best d = primary d ∧ Interior y ∧ Budget d y := by
  have k : Next [none,some 0] (·-1) := by
    intro i m;have l : i < 2 := m.lt
    by_cases z : i = 0
    · subst i;obtain ⟨_,e⟩ := m;simp at e
    change i-1+1 = i;omega
  obtain ⟨u,r⟩ := a.align.blank h k rfl
  have eq : y = primary d := by
    rw [primary,material,← r,← shift_succ,remove_shift]
    exact a.start
  have g := blank_best a.block u
  have localY := R5ZBTFirst.primary_native a.block g
  rw [← eq] at localY
  exact ⟨eq,g,a.local_iff.mp (R5ZRaisedBT.local_iff.mpr (R5ZPaste.check_iff.mpr localY)),eq.symm ▸ primary_budget a.block.1⟩
end R5ZRaisedBT

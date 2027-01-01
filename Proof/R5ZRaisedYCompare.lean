import R5ZRaisedYCode
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5ZRaisedY
open OmegaY.Normalization Scale Table Machine
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Z R5Z.Letter R5Z.StrongRun R5Z.LetterRun R5ZZoneYRun
variable {s t u v : Expr} {i j n : ℕ} {a b : Option Addr}

def Win : Option Addr → Option Addr → Prop
  | none, _ => False
  | some _, none => True
  | some g, some h => h < g

def Extra (s t : Expr) (i j : ℕ) := ∃ h, code s h i j ∧ ¬ code t h i j

theorem winner (e : Same (code s) (code t) j) (k : i < j)
    (p : Letter.Slot (code s) i j a) (q : Letter.Slot (code t) i j b) : Extra s t i j ↔ Win a b := by
  cases a with
  | none => exact iff_of_false (fun ⟨g,h,_⟩ => p g h) id
  | some g =>
    cases b with
    | none => exact iff_of_true ⟨g,p.1,q g⟩ trivial
    | some h =>
      refine ⟨?_,fun r => ⟨g,p.1,fun y => (show h < g from r).not_ge (q.2 _ y)⟩⟩
      rintro ⟨x,y,z⟩
      exact lt_of_not_ge fun r => z (Table.lower q.1 ((e.loc k).mp (loc y)) ((p.2 _ y).trans r))

def ix (i : ℕ) := if i < 2 then i else i-1

def move (i : ℕ) (a : Option Addr) := if i < 3 then a else a.map (Addr.map (push 2 1))

theorem win_move : Win (move i a) (move i b) ↔ Win a b := by
  unfold move;split
  · rfl
  cases a <;> cases b <;> first | rfl | exact (Addr.strict (pushMono 2 1)).lt_iff_lt

theorem row_at (s : Expr) (h : j < len s) : (grid s.val)[j]? = some (row (quickInput s) j) := by
  change (rows (quickInput s))[j]? = _
  rw [rows,List.getElem?_map,List.getElem?_range (by rw [(quickInput_ok s).len,code_n];exact h)];rfl

def Dup (s t : Expr) := (grid t.val).drop 3 = ((grid s.val).drop 2).map upRow

theorem Dup.row_eq (p : Dup s t) (x : 2 ≤ j) (l : j < len s) :
    j+1 < len t ∧ row (quickInput t) (j+1) = upRow (row (quickInput s) j) := by
  have z := congrArg List.length p
  rw [List.length_drop,List.length_map,List.length_drop,length_grid,length_grid] at z
  have b : j+1 < len t := by omega
  have k := congrArg (fun a : Grid => a[j-2]?) p
  rw [List.getElem?_drop,List.getElem?_map,List.getElem?_drop,show 3+(j-2)=j+1 by omega,
    Nat.add_sub_of_le x,row_at s l,row_at t b] at k
  exact ⟨b,Option.some.inj k⟩

def mark (s : Expr) (i j : ℕ) := strength ((quickInput s).cols j) i

theorem mark_ok (s : Expr) (l : j < len s) (i : ℕ) : Letter.Slot (code s) i j (mark s i j) :=
  strength_slot ((quickInput_ok s).shows (l.trans_eq (code_n _).symm)) _

theorem Dup.at_slot (p : Dup s t) (x : 2 ≤ j) (l : j < len s) (h : i < j+1) :
    mark t i (j+1) = move i (mark s (ix i) j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' x
  have e := (p.row_eq x l).2
  have q := congrArg (fun a : Line => a[i]?) e
  rw [row,List.getElem?_map,List.getElem?_range h,row] at q
  simp only [List.range_succ_eq_map,List.map_cons,List.map_map,upRow] at q
  match i with
  | 0 | 1 | 2 => exact Option.some.inj q
  | n+3 =>
    rw [List.getElem?_cons_succ,List.getElem?_cons_succ,List.getElem?_cons_succ,
      List.getElem?_map,List.getElem?_range (by omega)] at q
    exact Option.some.inj q

theorem extra_iff (p : Dup s t) (q : Dup u v) (a : 2 ≤ j) (l : j < len s) (r : j < len u)
    (e : Same (code s) (code u) j) (f : Same (code t) (code v) (j+1)) (b : i < j+1) :
    Extra t v i (j+1) ↔ Extra s u (ix i) j := by
  have h : ix i < j := by unfold ix;split <;> omega
  rw [winner f b (mark_ok _ (p.row_eq a l).1 _) (mark_ok _ (q.row_eq a r).1 _),
    winner e h (mark_ok _ l _) (mark_ok _ r _),p.at_slot a l b,q.at_slot a r b,win_move]

theorem same_up (p : Dup s t) (q : Dup u v) (l : n ≤ len s) (r : n ≤ len u)
    (e : Same (code s) (code u) n) (f : Same (code t) (code v) 3) :
    Same (code t) (code v) (n+1) := by
  induction n with
  | zero => exact f.restrict (by decide)
  | succ j ih =>
    by_cases a : 2 ≤ j
    · have g := e.restrict (Nat.le_succ _)
      have y := ih (by omega) (by omega) g
      intro h i x b
      rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl|z
      · constructor
        · intro k;by_contra z
          obtain ⟨_,m,d⟩ := (extra_iff p q a l r g y (Table.lt k)).mp ⟨h,k,z⟩
          exact d ((e (Nat.lt_succ_self _)).mp m)
        intro k;by_contra z
        obtain ⟨_,m,d⟩ := (extra_iff q p a r l g.symm y.symm (Table.lt k)).mp ⟨h,k,z⟩
        exact d ((e (Nat.lt_succ_self _)).mpr m)
      exact y z
    exact f.restrict (by omega)

theorem short_up (p : Dup s t) (q : Dup u v) (a : 2 ≤ j) (l : j < len s) (r : j < len u)
    (e : Same (code s) (code u) j) (f : Same (code t) (code v) (j+1))
    (z : Short (code s) j (code u) j j) : Short (code t) (j+1) (code v) (j+1) (j+1) := by
  have hit (k : ℕ) (b : k < j) (m : Extra u s k j) : Extra v t (push 1 1 k) (j+1) := by
    rw [extra_iff q p a r l e.symm f.symm (by unfold push;split <;> omega),
      show ix (push 1 1 k) = k by unfold push ix;split <;> split <;> omega]
    exact m
  constructor
  · intro i h b x y
    obtain ⟨g,w,d⟩ := (extra_iff p q a l r e f b).mp ⟨h,x,y⟩
    obtain ⟨k,h',m,n,u₀,v₀⟩ := z.1 (Table.lt w) w d
    obtain ⟨g',y',x'⟩ := hit k n ⟨h',u₀,v₀⟩
    have h₀ : i < push 1 1 k := by unfold ix at m;unfold push;split at m <;> split <;> omega
    exact ⟨_,g',h₀,Table.lt y',y',x'⟩
  intro c
  obtain ⟨k,h',m,n,u₀,_⟩ := z.witness
  obtain ⟨_,y',x'⟩ := hit k m ⟨h',n,u₀⟩
  exact x' ((c (Table.lt y')).mpr y')

theorem dup_lt (p : Dup s t) (q : Dup u v) (k : Same (code s) (code u) 2)
    (a : Same (code t) (code v) 3) (w : len t = len s+1) (y : len v = len u+1)
    (z : s.val < u.val) : t.val < v.val := by
  rcases first_difference (code s) (code u) (min (len s) (len u)) with e|⟨j,l,e,b⟩
  · rcases lt_or_ge (len s) (len u) with m|m
    · rw [min_eq_left m.le] at e
      have c := same_up p q le_rfl m.le e a
      rw [←w] at c
      exact prefix_strict (word_prefix c (by omega)) (show len t < len v by omega)
    rw [min_eq_right m] at e
    exact ((word_prefix e.symm m).le z).elim
  obtain ⟨b₁,b₂⟩ := lt_min_iff.mp l
  rcases b with b|b
  · have h : 2 ≤ j := le_of_not_gt fun d => b.2 (k.match_col d _)
    have c := same_up p q b₁.le b₂.le e a
    exact short_lex (by omega) (by omega) c (short_up p q h b₁ b₂ e c b)
  exact (z.not_ge (le_of_lt (show u.val < s.val from short_lex b₂ b₁ e.symm b))).elim

theorem pair_lt {x y d e : Word} (p : Pair x d) (q : Pair y e) (h : d < e) : x < y := by
  have l := (grid_spec p.1 p.2).2.2
  have r := (grid_spec q.1 q.2).2.2
  obtain ⟨⟨⟨t,eq⟩,_,b⟩,_,s,g,_⟩ := p
  obtain ⟨⟨⟨v,eq'⟩,_,b'⟩,_,u,g',_⟩ := q
  have c : Dup s t := by rw [Dup,eq,g];exact b
  have f : Dup u v := by rw [Dup,eq',g'];exact b'
  have k : Same (code s) (code u) 2 := code_front (front:=[1,2]) (tail:=d) (tail':=e) g g'
  have a : Same (code t) (code v) 3 := code_front (front:=anchor) (tail:=x) (tail':=y) eq eq'
  have z := dup_lt c f k a (by simp [len,eq,g,base,anchor,l]) (by simp [len,eq',g',base,anchor,r])
    (by rw [g,g'];exact List.Lex.cons (List.Lex.cons h))
  rw [eq,eq',base,base,R5Z.Thin.lex_left] at z;exact z
end R5ZRaisedY

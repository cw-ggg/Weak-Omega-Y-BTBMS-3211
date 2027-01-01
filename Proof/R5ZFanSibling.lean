import R5ZFanScope
import R5ZPhysBlock

/-! 根孩子的整后缀在统一换号后严格下降。取到下一根孩子以前，得到各根块非增。 -/
set_option maxHeartbeats 1300000
namespace R5ZFan
open R5WReselectReview (Cut)
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5Z.BT
variable {x : Cut} {E : Forest} {i j p : ℕ}

abbrev outer (i : ℕ) : ColAddr := ⟨[],i⟩

theorem outer_num (i : ℕ) : (outer i).num 0 = i := by simp [ColAddr.num]

theorem outer_resolve (u : i < j) : (outer j).resolve 0 i = some (outer i) := by
  simp [outer,ColAddr.resolve,ColAddr.resolveAux,u]

theorem child_at : ChildAt E i ↔ (parents E (outer i))[0]? = some 0 := by
  have e : E.colAt (outer i) = E.cols[i]? := by rw [outer,Tree.colAt,Tree.forestAt];rfl
  rw [ChildAt,parents,e]
  cases t : E.cols[i]? with
  | none => simp
  | some c =>
    cases c with
    | nil => simp [Child]
    | cons a cs => cases a;simp [Child]

theorem ChildAt.pos (h : ChildAt x.val.val i) : 0 < i :=
  (parent_lt (std_inL x.val.property).1 (child_at.mp h)).trans_eq (outer_num _)

theorem suffix_eq (h : ChildAt E i) : R5Z.Phys.suffix E (outer i) 0 = tailAt E i := by
  obtain ⟨c,e,_⟩ := h
  obtain ⟨l,g⟩ := List.getElem?_eq_some_iff.mp e
  rw [R5Z.Phys.suffix,R5Z.Phys.raw,follow,outer,Tree.colAt,Tree.forestAt,Option.bind_some,
    e,Option.getD_some,Option.getD_some,List.drop_zero,tailAt,List.drop_eq_getElem_cons l,g]

theorem pay (a : ChildAt x.val.val i) (b : ChildAt x.val.val j)
    (u : i < j) (p : Base x.val.val (outer j) (j-1) i) :
    normalTail x.val.val j < normalTail x.val.val i := by
  have t := child_at.mp b
  have up : IsUpward x.val.val (outer j) 0 i := isUpward_iff_parents_D7.mpr
    ⟨mem_colAddrs_of_parents t,Nat.zero_le _,fun _ g => (Option.some.inj (g.symm.trans t)).trans_lt a.pos⟩
  have z : Along x.val.val (outer j) 0 i := by simpa [Along,cutStart,cutQuery_zero,outer_num] using p
  have w := native_cut x.val.property up (by simp [InLevel]) z (outer_resolve u)
  simp only [query,cutQuery_zero,pos,cursor_nil_right,suffix_eq b,suffix_eq a,outer_num] at w
  rw [a.shifted a.pos u.le,← b.restore] at w
  exact (shift_lt_shift _ _).mp w

private theorem intermediate (h : InL E) (f : Base E (outer j) p i) {n : ℕ}
    (l : i ≤ n) (u : n ≤ p) : Base E (outer j) n i := by
  induction p,u using Nat.le_induction with
  | base => exact f
  | succ p _ ih =>
    obtain ⟨q,e,t⟩ := f.cases_head.resolve_left (by omega)
    exact ih ((spx_edge_nil h.1 h.2.2.2.1 e).trans t)

theorem normalTail_lt (a : ChildAt x.val.val i) (b : ChildAt x.val.val j) (u : i < j) :
    normalTail x.val.val j < normalTail x.val.val i := by
  have h := std_inL x.val.property
  have t := a.pos
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have g := previous_paid h (child_at.mp b)
    rw [outer_num] at g
    obtain ⟨q,p,e⟩ := g.cases_tail.resolve_left (by omega)
    have l := edge_lt h.1 e
    have r : q < j := by have := path_le h.1 p;omega
    obtain ⟨o,k,v⟩ := e
    obtain rfl := Option.some.inj (k.symm.trans (outer_resolve r))
    rw [Scan.resp_eq_parents,cursor_nil_right] at v
    have c := child_at.mpr v
    have w : i ≤ q := by
      by_contra! f
      obtain ⟨s,⟨o,m,y⟩,d⟩ := (intermediate h p f.le (by omega : i ≤ j-1)).cases_head.resolve_left f.ne'
      obtain rfl := Option.some.inj (m.symm.trans (outer_resolve u))
      rw [Scan.resp_eq_parents,cursor_nil_right,child_at.mp a] at y
      obtain rfl := Option.some.inj y
      exact l.not_ge (path_le h.1 d)
    have lt := pay c b r p
    rcases w.eq_or_lt with rfl|w
    · exact lt
    exact lt.trans (ih q r c w)

def trim (E : Forest) : Forest := .node (E.cols.take 1 ++ segment 1 E.cols.tail)
def block (E : Forest) (i : ℕ) : Forest := trim (normalTail E i)

theorem trim_mono : Monotone trim := by
  rintro ⟨_ | ⟨a,as⟩⟩ ⟨_ | ⟨b,bs⟩⟩ h
  · exact le_rfl
  · exact (board_le _ _).mpr (le_of_not_gt (List.not_lt_nil _))
  · exact ((List.nil_lt_cons _ _).not_ge ((board_le _ _).mp h)).elim
  have t := cons_cases (show tokens a :: board as ≤ tokens b :: board bs from (board_le _ _).mp h)
  apply (board_le _ _).mpr
  change tokens a :: board (segment 1 as) ≤ tokens b :: board (segment 1 bs)
  rcases t with l|⟨e,k⟩
  · exact le_of_lt (List.Lex.rel l)
  exact e ▸ List.cons_le_cons (tokens a) (segment_mono _ k)

theorem block_le (a : ChildAt x.val.val i) (b : ChildAt x.val.val j) (u : i < j) :
    block x.val.val j ≤ block x.val.val i := trim_mono (normalTail_lt a b u).le

theorem normal_cons {c : Column} (h : E.cols[i]? = some c) :
    (normalTail E i).cols = Tree.mapCol (fun p => p - (i-1)) c ::
      ((rebase i (.node (E.cols.drop (i+1)))).cols) := by
  obtain ⟨l,g⟩ := List.getElem?_eq_some_iff.mp h
  rw [normalTail,tailAt,List.drop_eq_getElem_cons l,g];rfl

theorem min_pair (p : ℕ × Forest) : toLex ((0,Tree.empty) : ℕ × Forest) ≤ toLex p := by
  rcases p with ⟨q,⟨cs⟩⟩
  rcases Nat.eq_zero_or_pos q with rfl|k
  · exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,(board_le _ _).mpr (le_of_not_gt (List.not_lt_nil _))⟩)
  exact Prod.Lex.le_iff.mpr (.inl k)

theorem shortest {c : Column} (d : tokens c ≤ tokens doubleRoot) :
    c = [] ∨ c = lowRoot ∨ c = doubleRoot := by
  cases c with
  | nil => exact .inl rfl
  | cons p c =>
    have k := (cons_cases (show toLex p :: tokens c ≤ toLex (0,Tree.empty) :: tokens lowRoot from d)).resolve_left
      (min_pair p).not_gt
    obtain rfl := toLex.injective k.1
    cases c with
    | nil => exact .inr (.inl rfl)
    | cons p c =>
      have l := (cons_cases (show toLex p :: tokens c ≤ [toLex (0,Tree.empty)] from k.2)).resolve_left
        (min_pair p).not_gt
      obtain rfl := toLex.injective l.1
      cases c with
      | nil => exact .inr (.inr rfl)
      | cons => exact ((List.nil_lt_cons _ _).not_ge l.2).elim

theorem double_at (h : E.cols[i]? = some doubleRoot) : ChildAt E i :=
  ⟨_,h,_,_,rfl⟩

theorem double_shift (j : ℕ) : Tree.mapCol (shiftVal 1 j) doubleRoot = doubleRoot := rfl

theorem low_shift (j : ℕ) : Tree.mapCol (shiftVal 1 j) lowRoot = lowRoot := rfl

/-- 首个双裸根块以后，不会重新出现高块。此处只用原生标准性和强项判据。 -/
theorem double_after (s : Strong x.val.val) (e : x.val.val.cols[i]? = some doubleRoot)
    (b : ChildAt x.val.val j) (u : i < j) : x.val.val.cols[j]? = some doubleRoot := by
  have l := normalTail_lt (double_at e) b u
  have r := b.restore
  obtain ⟨c,k,h⟩ := b
  let d := Tree.mapCol (fun p => p - (j-1)) c
  have t : Tree.mapCol (shiftVal 1 (j-1)) d = c := by
    have z := congrArg Tree.cols r
    have y : (shift 1 (j-1) (normalTail x.val.val j)).cols =
        (normalTail x.val.val j).cols.map (Tree.mapCol (shiftVal 1 (j-1))) := by
      cases normalTail x.val.val j;rw [ker_shift_node];rfl
    obtain ⟨m,g⟩ := List.getElem?_eq_some_iff.mp k
    rw [y,normal_cons k,List.map_cons,tailAt,Tree.cols,List.drop_eq_getElem_cons m,g] at z
    exact (List.cons.inj z).1
  have q : tokens d ≤ tokens doubleRoot := by
    have f (w : Forest) : Tree.node w.cols = w := by cases w;rfl
    rw [← f (normalTail x.val.val j),← f (normalTail x.val.val i),board_lt,normal_cons k,
      normal_cons e,board,List.map_cons,board,List.map_cons] at l
    have q : Tree.mapCol (fun p => p - (i-1)) doubleRoot = doubleRoot := by
      simp [doubleRoot,lowRoot,Tree.mapCol,Tree.empty,Tree.map,Tree.mapCols]
    rw [q] at l
    exact (List.cons_lt_cons_iff.mp l).elim le_of_lt (fun a => a.1.le)
  rcases shortest q with v|v|v
  · rw [v] at t;obtain ⟨_,_,rfl⟩ := h;contradiction
  · rw [v,low_shift] at t
    exact (s.2 (t.symm ▸ List.mem_of_getElem? k)).elim
  rw [v,double_shift] at t
  rw [k,t]
end R5ZFan

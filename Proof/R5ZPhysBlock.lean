import R5ZPhysSpan

/-! 由第一父标记底树的终点。越过同层整后缀的首差只会给出弱号，
    严格性还须实际包含。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT

def stays (x : ℕ) : Column → Bool
  | [] => false
  | (p,_) :: _ => decide (x ≤ p)

def segment (x : ℕ) (l : List Column) := l.takeWhile (stays x)

def body (E : Forest) (c : ColAddr) : Forest := .node (segment (c.num 0) (follow E c))

theorem cons_cases {α : Type} [LinearOrder α] {x y : α} {a b : List α}
    (h : x :: a ≤ y :: b) : x < y ∨ x = y ∧ a ≤ b := by
  rcases h.eq_or_lt with eq|lt
  · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact .inr ⟨rfl,le_rfl⟩
  exact (List.cons_lt_cons_iff.mp lt).imp_right fun h => ⟨h.1,h.2.le⟩

theorem stays_mono {x : ℕ} {a b : Column} (le : tokens a ≤ tokens b)
    (h : stays x a = true) : stays x b = true := by
  cases a with
  | nil => contradiction
  | cons u a =>
    cases b with
    | nil => exact ((List.nil_lt_cons _ _).not_ge le).elim
    | cons v b =>
      rw [tokens_cons,tokens_cons] at le
      have y : toLex u ≤ toLex v := (cons_cases le).elim le_of_lt (fun t => t.1.le)
      have z : u.1 ≤ v.1 := (Prod.Lex.le_iff.mp y).elim le_of_lt (fun t => t.1.le)
      exact decide_eq_true ((of_decide_eq_true h : x ≤ u.1).trans z)

theorem segment_mono (x : ℕ) {a b : List Column} (le : board a ≤ board b) :
    board (segment x a) ≤ board (segment x b) := by
  induction a generalizing b with
  | nil => exact le_of_not_gt (List.not_lt_nil _)
  | cons u a ih =>
    cases b with
    | nil => exact ((List.nil_lt_cons _ _).not_ge le).elim
    | cons v b =>
      have t := cons_cases (show tokens u :: board a ≤ tokens v :: board b from le)
      have l : tokens u ≤ tokens v := t.elim le_of_lt (fun z => z.1.le)
      rw [segment,segment,List.takeWhile_cons,List.takeWhile_cons]
      split
      · rename_i e
        rw [if_pos (stays_mono l e)]
        rcases t with lt|⟨eq,w⟩
        · exact le_of_lt (List.Lex.rel lt)
        obtain rfl := tokens_inj eq
        exact List.cons_le_cons _ (ih w)
      exact le_of_not_gt (List.not_lt_nil _)

theorem segment_shift {p z : ℕ} (le : p ≤ z) (l : List Column) :
    segment z (l.map (Tree.mapCol (shiftVal p (z-p)))) =
    (segment p l).map (Tree.mapCol (shiftVal p (z-p))) := by
  have e : stays z ∘ Tree.mapCol (shiftVal p (z-p)) = stays p := by
    funext a
    cases a with
    | nil => rfl
    | cons u a =>
      obtain ⟨q,H⟩ := u
      change decide (z ≤ shiftVal p (z-p) q) = decide (p ≤ q)
      have u : z ≤ shiftVal p (z-p) q ↔ p ≤ q := by rw [shiftVal];split <;> omega
      simp only [u]
  rw [segment,segment,List.takeWhile_map,e]

theorem body_mono {E : Forest} {c o : ColAddr} (le : o.num 0 ≤ c.num 0)
    (less : after E c < shift (o.num 0) (c.num 0-o.num 0) (after E o)) :
    body E c ≤ shift (o.num 0) (c.num 0-o.num 0) (body E o) := by
  rw [after,after,ker_shift_node,board_lt] at less
  rw [body,body,ker_shift_node,board_le,← segment_shift le]
  exact segment_mono _ less.le

theorem get_entry {E : Forest} {c : ColAddr} {i : ℕ} {x : ℕ × Forest} :
    (raw E c)[i]? = some x ↔ E.entryAt ⟨c,i⟩ = some x := by
  rw [raw,Tree.entryAt]
  cases E.colAt c <;> simp

variable {E : Forest} {c o : ColAddr} {p k : ℕ}

/-- 余段相同排除严格宿主，因挂住这一列的价比原列任一实付附高更长。 -/
theorem no_owner (h : InL E) (hc : c ∈ E.colAddrs) (len : k ≤ (parents E c).length)
    (ne : query E c k ≠ []) (path : FPath E c (query E c k) (cutStart E c k) p)
    (r : c.resolve 0 p = some o)
    (same : (row E c).drop k = rest (row E o) (query E c k)) : o.container c = none := by
  cases ct : o.container c with
  | none => rfl
  | some e =>
    have l := f_owner h hc len ne path r ct
    obtain ⟨eq,con⟩ := (ColAddr.container_spec _ _ _).mp ct
    obtain ⟨x,xe⟩ := Option.isSome_iff_exists.mp
      ((Tree.mem_entryAddrs_iff _ _).mp (mem_entryAddrs_of_contains hc con))
    have get : (raw E o)[e.idx]? = some x := get_entry.mpr (by rw [← eq];exact xe)
    let n := pos (row E o) (query E c k)
    have z := congrArg (fun X : Row Key => X[e.idx-n]?) same
    rw [rest,List.getElem?_drop,List.getElem?_drop] at z
    change _ = (row E o)[n + (e.idx-n)]? at z
    rw [Nat.add_sub_of_le l,row,row,priceRow,priceRow,List.getElem?_map,List.getElem?_map,
      get,Option.map_some] at z
    obtain ⟨y,ye,equal⟩ := Option.map_eq_some_iff.mp z
    have smaller := N_inside_E3 xe con (get_entry.mp ye)
    have u : relKey (c.num 0) y.2 = relKey (o.num 0) x.2 := congrArg Prod.snd equal
    rw [← len_keyWord_E3 (c.num 0),u,len_keyWord_E3] at smaller
    exact (lt_irrefl _ smaller).elim

theorem paid_first (h : InL E) (ne : 0 < k) (len : k ≤ (parents E c).length)
    (path : FPath E c (query E c k) (cutStart E c k) p) :
    ∃ q, (parents E c)[0]? = some q ∧ p ≤ q := by
  have last := List.getElem?_eq_getElem (l := parents E c) (i := k-1) (by omega)
  obtain ⟨q,hq,s⟩ := first_to_paid h last
  have v := fle h.1 path
  rw [cutStart,if_neg ne.ne',last,Option.getD_some] at v
  exact ⟨q,hq,v.trans (path_le h.1 s)⟩

theorem path_stays (h : InL E) (ne : 0 < k) (len : k ≤ (parents E c).length)
    (path : FPath E c (query E c k) (cutStart E c k) p)
    (l : p < o.num 0) (visible : c.OnStack o ∨ c = o) :
    stays p (raw E o) = true := by
  have m : ∃ q, (parents E o)[0]? = some q ∧ p ≤ q := by
    rcases visible with st|rfl
    · exact span h ne len path l ((ColAddr.resolve_spec 0 _ _ _).mpr ⟨st,rfl⟩)
    exact paid_first h ne len path
  obtain ⟨q,first,le⟩ := m
  change ((raw E o).map Prod.fst)[0]? = some q at first
  cases z : raw E o with
  | nil => rw [z] at first;contradiction
  | cons u a =>
    rw [z,List.map_cons,List.getElem?_cons_zero,Option.some.injEq] at first
    exact decide_eq_true (le.trans first.ge)

/-- 任一前段跨过的所有可见同层列，直到切口所在的最外一列也在本底树。 -/
theorem included (h : InL E) (ne : 0 < k) (len : k ≤ (parents E c).length)
    (path : FPath E c (query E c k) (cutStart E c k) p)
    (r : c.resolve 0 p = some o) {j : ℕ}
    (st : ∀ i ≤ j, c.OnStack ⟨o.path,i⟩ ∨ c = ⟨o.path,i⟩) :
    ∀ a ∈ (follow E o).take (j-o.col), stays p a = true := by
  intro a ha
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
  have bound := (List.getElem?_eq_some_iff.mp hi).1
  rw [List.length_take] at bound
  rw [List.getElem?_take_of_lt (by omega),follow,List.getElem?_drop] at hi
  let y : ColAddr := ⟨o.path,o.col+1+i⟩
  have g : raw E y = a := by
    unfold raw Tree.colAt
    cases z : E.forestAt o.path with
    | none => rw [z] at hi;simp [Tree.empty,Tree.cols] at hi
    | some F =>
      rw [z] at hi
      rw [Option.getD_some] at hi
      simp only [y,Option.bind_some,hi,Option.getD_some]
  rw [← g]
  apply path_stays h ne len path _ (st _ (by omega))
  rw [← ColAddr.resolve_num r];simp [ColAddr.num];omega

end R5Z.Phys

import R5ZTreeBTNorm
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

open R5Z.Cantor.Named (Before)

theorem strict_cons {a : Column} (l : board cs < board ds) :
    board (a::cs) < board (a::ds) := List.Lex.cons l

theorem stable_lt {as bs xs ys : List Column} (h : board as < board bs)
    (g : ∀ c ∈ bs, ∀ d ds, xs = d::ds → tokens d < tokens c) :
    board (as ++ xs) < board (bs ++ ys) := by
  have le : board bs ≤ board (bs ++ ys) := le_of_not_gt ((List.prefix_append _ _).map tokens).le
  apply lt_of_lt_of_le _ le
  by_contra! v
  rcases v.eq_or_lt with eq|l
  · have y : bs = as ++ xs := List.map_injective_iff.mpr tokens_inj eq
    cases xs with
    | nil => rw [List.append_nil] at y;exact h.ne (congrArg board y.symm)
    | cons a xs => exact (lt_irrefl _ (g a (by rw [y];simp) _ _ rfl)).elim
  obtain ⟨ts,k,t⟩ := board_interval h.le l
  cases ts with
  | nil => rw [List.append_nil] at k;exact h.ne (congrArg board k.symm)
  | cons c ts =>
    cases xs with
    | nil => exact List.not_lt_nil _ t
    | cons a xs =>
      have b := g c (by rw [k];simp) a xs rfl
      exact lt_asymm (show board (a::xs) < board (c::ts) from List.Lex.rel b) t

theorem put_first (u : Base w.val) (g : putLayer r p w = c::cs) : c = bare p ∨ c = pair p := by
  obtain ⟨es,v⟩ := w;change Base v at u
  cases es with
  | nil =>
    rw [put_nil] at g;rcases u with rfl|⟨bs,e⟩
    · contradiction
    rw [e] at g;exact .inl (List.cons.inj g).1.symm
  | cons => exact .inr (List.cons.inj g).1.symm

theorem min_token (a : ℕ × Forest) : toLex (0,Tree.empty) ≤ toLex a := by
  rcases (Nat.zero_le a.1).eq_or_lt with g|g
  · apply Prod.Lex.le_iff.mpr;right;refine ⟨g,?_⟩
    exact le_of_not_gt (not_lt_empty_E5 _)
  exact (Prod.Lex.lt_iff.mpr (.inl g)).le

theorem bigger (a : stays 1 c = true) (k : keep c = true) : tokens (pair 1) < tokens c := by
  have h := of_decide_eq_true k
  cases c with
  | nil => contradiction
  | cons x xs =>
    have t : 1 ≤ x.1 := of_decide_eq_true a
    have l : toLex (1,Tree.empty) ≤ toLex x := Prod.Lex.le_iff.mpr
      (t.eq_or_lt.symm.imp_right fun e => ⟨e,le_of_not_gt (not_lt_empty_E5 _)⟩)
    rcases l.eq_or_lt with e|g
    · obtain rfl := (toLex.injective e).symm
      cases xs with
      | nil => exact (h.1 rfl).elim
      | cons y ys =>
        apply List.Lex.cons
        rcases (min_token y).eq_or_lt with eq|g
        · obtain rfl := (toLex.injective eq).symm
          cases ys with
          | nil => exact (h.2 rfl).elim
          | cons => exact List.Lex.cons List.Lex.nil
        exact List.Lex.rel g
    exact List.Lex.rel g

theorem tails_lt (p : DoubleBlock d) (q : DoubleBlock e) : d < e ↔ board d.cols.tail < board e.cols.tail := by
  obtain ⟨cs,f⟩ := p.start;obtain ⟨ds,g⟩ := q.start
  conv_lhs => rw [← node_cols d,← node_cols e,f,g,board_lt]
  rw [f,g,List.tail_cons,List.tail_cons];simp [board]

theorem head_lt {u : Layer} (x : CleanHead h) (y : CleanHead j) (a : Blocks w) (b : Blocks u)
    (g : h < j) : join h w < join j u := by
  rw [tails_lt (join_double x.1 a) (join_double y.1 b),join,join,Tree.cols,Tree.cols,
    List.tail_append_of_ne_nil (List.length_pos_iff.mp (pos x.1)),
    List.tail_append_of_ne_nil (List.length_pos_iff.mp (pos y.1))]
  apply stable_lt ((tails_lt x.1 y.1).mp g)
  intro c m d ds eq
  have t := bigger (y.1.2 c m) (y.2 _ (List.mem_of_mem_tail m))
  rcases put_first a.1 eq with rfl|rfl
  · exact lt_trans (show tokens (bare 1) < tokens (pair 1) from List.Lex.cons List.Lex.nil) t
  exact t

theorem child_lt {u : Layer} (l : p < r) (x : DoubleBlock d) (y : DoubleBlock e) (a : Base w.val)
    (b : d < e) :
    board (putLayer r p ⟨d::w.kids,w.val⟩) < board (putLayer r p ⟨e::u.kids,u.val⟩) := by
  rw [put_cons,put_cons,List.cons_append,List.cons_append];apply strict_cons
  have g := (shift_lt_shift 1 (r-1)).mpr ((board_lt _ _).mpr ((tails_lt x y).mp b))
  rw [← node_cols (shift _ _ _),← node_cols (shift _ _ (.node e.cols.tail)),board_lt] at g
  apply stable_lt g
  intro c m d ds eq
  by_contra! k
  have s := stays_mono k (high_shift l y c m)
  rcases put_first a eq with rfl|rfl <;> simp [stays,bare,pair] at s

noncomputable def single (h : Forest) (s : T) := join h (unpack s)

theorem join_lt (h : Forest) {u w : Layer} (l : board (putLayer (width h+1) 1 u) <
    board (putLayer (width h+1) 1 w)) : join h u < join h w := by
  rw [join,join,board_lt,board,board,List.map_append,List.map_append]
  exact List.Lex.append_left _ l _

theorem put_lt (g : Before s t) (x : Shape s) (y : Shape t) (l : p < r) :
    board (putLayer r p (unpack s)) < board (putLayer r p (unpack t)) := by
  induction g generalizing p r with
  | @low x y k =>
    apply painted l
    rw [← board_lt,node_cols,node_cols];exact k
  | @enter v h u w =>
    cases x with
    | tail b =>
      change board (paintAll r p v.cols) < board (pair p :: _ ++ _)
      rcases b with rfl|⟨bs,a⟩
      · exact List.Lex.nil
      rw [a];exact List.Lex.rel (show tokens (bare p) < tokens (pair p) from List.Lex.cons List.Lex.nil)
  | @head h j u v t w k =>
    cases x with
    | node a b c =>
      cases y with
      | node d e f =>
        exact child_lt (w:=unpack v) (u:=unpack w) l (join_double a.1 b.blocks)
          (join_double d.1 e.blocks) c.blocks.1 (head_lt a d b.blocks e.blocks k)
  | @kids h u v t w _ ih =>
    cases x with
    | node a b c =>
      cases y with
      | node d e f =>
        exact child_lt (w:=unpack v) (u:=unpack w) l (join_double a.1 b.blocks)
          (join_double d.1 e.blocks) c.blocks.1 (join_lt h (ih b e (Nat.succ_lt_succ (pos a.1))))
  | @rest h u v w _ ih =>
    cases x with
    | node a b c =>
      cases y with
      | node d e f =>
        let m := join h (unpack u)
        change board (putLayer r p ⟨m::(unpack v).kids,(unpack v).val⟩) <
          board (putLayer r p ⟨m::(unpack w).kids,(unpack w).val⟩)
        rw [put_cons,put_cons,board,board,List.map_append,List.map_append]
        exact List.Lex.append_left _ (ih c f (by omega : p < r+width m)) _

theorem before_iff (x : Shape s) (y : Shape t) (l : p < r) : Before s t ↔
    board (putLayer r p (unpack s)) < board (putLayer r p (unpack t)) := by
  refine ⟨fun k => put_lt k x y l,fun k => ?_⟩
  rcases Named.trichotomy s t with a|rfl|a
  · exact a
  · exact (lt_irrefl _ k).elim
  exact (lt_asymm k (put_lt a y x l)).elim

theorem single_lt (x : CleanHead h) (y : CleanHead j) (u : Shape s) (v : Shape t) :
    join h (unpack s) < join j (unpack t) ↔ h < j ∨ h = j ∧ Before s t := by
  have b {j k : Forest} {s t : T} (x : CleanHead j) (y : CleanHead k) (u : Shape s) (v : Shape t)
      (g : j < k ∨ j = k ∧ Before s t) : join j (unpack s) < join k (unpack t) := by
    rcases g with l|⟨rfl,l⟩
    · exact head_lt x y u.blocks v.blocks l
    exact join_lt j (put_lt l u v (Nat.succ_lt_succ (pos x.1)))
  refine ⟨fun l => ?_,b x y u v⟩
  rcases lt_trichotomy h j with k|rfl|k
  · exact .inl k
  · refine .inr ⟨rfl,?_⟩
    rcases Named.trichotomy s t with g|rfl|g
    · exact g
    · exact (lt_irrefl _ l).elim
    exact (lt_asymm l (b y x v u (.inr ⟨rfl,g⟩))).elim
  exact (lt_asymm l (b y x v u (.inl k))).elim
end R5ZTreeBT

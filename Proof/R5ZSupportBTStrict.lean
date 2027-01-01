import R5ZSupportBTMinimum

/-! 严格支撑截词。起点有原生代表时，严格截词非空则恰等于全码。 -/
set_option maxHeartbeats 1600000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
variable {x y a b : Cut} {F G d t : Forest} {ds : List Forest} {i : ℕ}

theorem trim_below {cs : List Column} (p : DoubleBlock d)
    (l : (Tree.node cs : Forest) < d) : segment 1 cs = [] := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    obtain ⟨u,r⟩ := p.start
    have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
    rw [← id d,r,board_lt] at l
    have w : tokens c ≤ tokens doubleRoot := (List.cons_lt_cons_iff.mp l).elim le_of_lt (fun t => t.1.le)
    rw [segment,List.takeWhile_cons,if_neg (fun v => Bool.noConfusion (stays_mono w v))]

theorem trim_stops {bs cs : List Column} (h : segment 1 cs = []) (nz : bs ≠ []) :
    trim (.node (bs ++ cs)) = trim (.node bs) := by
  have a (ts : List Column) : segment 1 (ts ++ cs) = segment 1 ts := by
    induction ts with
    | nil => exact h
    | cons c ts ih =>
      rw [segment,segment,List.cons_append,List.takeWhile_cons,List.takeWhile_cons]
      split <;> simp [segment] at *;assumption
  cases bs with
  | nil => contradiction
  | cons c bs =>
    rw [trim,trim,Tree.cols,Tree.cols,List.cons_append,List.tail_cons,List.tail_cons,a];rfl

theorem room (p : DoubleBlock d) (h : Admission x y d) : Room d (support d) := by
  obtain ⟨g,b⟩ := best_shape h
  obtain ⟨⟨cs,e⟩,l,k⟩ := cut_spec p g b
  change (support d).cols ++ cs = _ at e
  change ¬Enough d (best d) (support d).cols.length at l
  rw [Enough,tailAt,← e,List.drop_left,not_le] at l
  refine ⟨by simp [support,floorAt,Tree.cols],?_⟩
  intro i r u
  have z := trim_mono (k i r u)
  rw [(p.shifted _).trim_self,tailAt,← e,List.drop_append_of_le_length u.le,
    trim_stops (trim_below (p.shifted _) l) (by simp [u.not_ge])] at z
  apply z.trans
  unfold tailAt
  generalize (support d).cols.drop i = ts

  rw [trim,Tree.cols,board_le]
  have v : ts.take 1 ++ segment 1 ts.tail <+: ts := by
    obtain ⟨t,r⟩ := List.takeWhile_prefix (stays 1) (l:=ts.tail)
    exact ⟨t,by rw [List.append_assoc,segment,r,← List.drop_one,List.take_append_drop]⟩
  exact le_of_not_gt (v.map tokens).le

theorem strict_piece (p : Supplied d) (e : support d = a.val.val) (m : t ∈ doubles a.val.val) :
    d < t := by
  have s : Strong a.val.val := e ▸ p.strong
  have r : Room d a.val.val := by
    rcases p.2 with ⟨x,y,h⟩|⟨x,h,u,k⟩
    · rw [← e];exact room p.1 h
    rw [k,cap_support h u] at e
    obtain rfl := raw_injective e
    obtain ⟨v,j⟩ := List.mem_filter.mp m
    obtain ⟨i,g,rfl⟩ := member ((strong_raw _).mp s).1 v
    exact (u (List.mem_of_getElem? ((front g).mp j))).elim
  obtain ⟨v,j⟩ := List.mem_filter.mp m
  obtain ⟨i,g,rfl⟩ := member ((strong_raw _).mp s).1 v
  obtain ⟨l,q⟩ := List.getElem?_eq_some_iff.mp ((front g).mp j)
  let cs := a.val.val.cols.drop (i+1)
  have y := raw_block (x:=a) (i:=i) (cs:=cs) (by rw [List.drop_eq_getElem_cons l,q])
    (c:=doubleRoot) (show Child doubleRoot from ⟨_,_,rfl⟩)
  have z := trim_mono (r.2 i g.pos l)
  rw [(p.1.shifted _).trim_self,← g.restore,trim_shift] at z
  have b : d ≤ block a.val.val i := le_of_not_gt (fun v => z.not_gt ((shift_lt_shift _ _).mpr v))
  apply b.lt_of_ne
  intro eq
  have a' := p.small
  rw [e,eq,← mu_map (shiftVal 1 (i-1)) (block a.val.val i),← shift,y] at a'
  have u := g.pos
  have k : 0 < mu (.node (a.val.val.cols.take i)) := mu_pos_E2 (by
    rw [Tree.cols,← List.length_pos_iff,List.length_take];omega)
  obtain ⟨ts,w⟩ := List.takeWhile_prefix (stays 1) (l:=cs)
  have o : a.val.val.cols = a.val.val.cols.take i ++ ((doubleRoot :: segment 1 cs) ++ ts) := by
    rw [List.cons_append,segment,w];unfold cs
    rw [← q,← List.drop_eq_getElem_cons l,List.take_append_drop]
  have a'' := mu_cols a.val.val
  conv_lhs at a'' => rw [o,mu_app,mu_app]
  omega

theorem strict_full (p : Supplied d) (e : support d = a.val.val) :
    strictSupport d = [] ∨ strictSupport d = letters a.val.val := by
  have s : Strong a.val.val := e ▸ p.strong
  rw [strictSupport,e]
  generalize u : letters a.val.val = w
  cases w with
  | nil => exact .inl rfl
  | cons t ts =>
    by_cases y : d < t
    · right
      have l : ∀ b ∈ ts, d < b := by
        rcases hat_or_doubles s u with ⟨_,_,v⟩|⟨v,_⟩
        · exact fun _ m => strict_piece p e (v ▸ m)
        exact fun _ m => strict_piece p e (by rw [v];exact .tail _ m)
      have z := List.takeWhile_append_of_pos (p:=fun a => decide (d < a)) (l₁:=t::ts) (l₂:=[])
        (fun _ m => decide_eq_true (List.forall_mem_cons.mpr ⟨y,l⟩ _ m))
      simpa using z
    left;rw [List.takeWhile_cons,if_neg (by simpa using y)]

theorem strict_nil (p : Supplied d) (e : support d = a.val.val) :
    strictSupport d = [] ↔ Fits a d := by
  have s : Strong a.val.val := e ▸ p.strong
  constructor
  · intro h
    have top : ∀ t ∈ letters a.val.val, t ≤ d := by
      intro t m
      rw [strictSupport,e] at h
      have r := letters_order ((strong_raw _).mp s).1
      generalize letters a.val.val = w at h m r
      cases w with
      | nil => contradiction
      | cons b ts =>
        have k : b ≤ d := le_of_not_gt fun l => by
          rw [List.takeWhile_cons,if_pos (decide_eq_true l)] at h;contradiction
        rcases List.mem_cons.mp m with rfl|m
        · exact k
        exact ((List.pairwise_cons.mp r).1 t m).trans k
    have n : doubleRoot ∉ a.val.val.cols := by
      intro v
      have q : a.val.val.cols[cut a.val.val]? = some doubleRoot := List.getElem?_idxOf v
      have g := double_at q
      have u : block a.val.val (cut a.val.val) ∈ doubles a.val.val := by
        apply List.mem_filter.mpr
        refine ⟨List.mem_map.mpr ⟨_,?_,rfl⟩,(front g).mpr q⟩
        obtain ⟨_,y,j⟩ := clean_cols ((strong_raw _).mp s).1
        exact (sites_mem (i:=1) (E:=a.val.val) (by rw [List.drop_one]) (by rw [y];exact j)).mpr ⟨g.pos,g⟩
      apply (strict_piece p e u).not_ge
      apply top
      rw [letters];split
      · generalize doubles a.val.val = ds at u ⊢
        cases ds with
        | nil => contradiction
        | cons => rw [prepend];split;exact .tail _ u;exact u
      exact u
    refine ⟨s,n,?_⟩
    by_cases l : 1 < cut a.val.val
    · obtain ⟨b,_,q,t⟩ := first_cap l
      rw [high_self n] at t
      exact t.trans (top _ (by rw [q];exact .head _))
    have t : high a.val.val = rootBT := by_contra fun k => l ((high_trivial s).mp k)
    rw [← high_self n,t];exact p.1.bottom
  intro h
  rw [strictSupport,e,high_letters h.1 h.2.1]
  split
  · rw [List.takeWhile_cons,if_neg (by simpa using h.2.2)]
  rfl
end R5ZSupportBT

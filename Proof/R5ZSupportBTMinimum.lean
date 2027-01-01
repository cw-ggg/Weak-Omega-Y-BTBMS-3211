import R5ZSupportBTCut

/-! 一般双裸字母的材料门槛、原生许可下界与首字母的严格支撑。 -/
set_option maxHeartbeats 1600000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
open R5TriProbe (R)
variable {x y a b : Cut} {F G d : Forest} {ds : List Forest}

def Room (d F : Forest) := 0 < F.cols.length ∧ ∀ i, 0 < i → i < F.cols.length → Enough d F i

theorem threshold (p : DoubleBlock d) (h : Admission x y d) (r : Room d G) :
    best d < adjoin G d ↔ support d ≤ G := by
  refine ⟨(support_min p h).2.2 G r.1,?_⟩
  intro e
  have t := (support_min p h).2.1
  rcases e.eq_or_lt with l|l
  · rw [← l];exact t
  have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  have k : G ≤ adjoin G d := by
    conv_lhs => rw [← id G]
    rw [adjoin,board_le,board,board,List.map_append];exact le_of_not_gt (List.prefix_append _ _).le
  apply lt_of_lt_of_le _ k
  by_contra! u
  have v := u.trans_lt t
  rw [← id G,adjoin,board_lt] at v
  have l' : board (support d).cols < board G.cols := by rw [← board_lt,id,id];exact l
  obtain ⟨cs,c,w⟩ := board_interval l'.le v
  have nz : cs ≠ [] := by intro q;rw [q,List.append_nil] at c;exact l'.ne (congrArg board c.symm)
  have m := r.2 (support d).cols.length (by simp [support,floorAt,Tree.cols]) (by simp [c,List.length_pos_iff,nz])
  rw [Enough,tailAt,c,List.drop_left] at m
  exact m.not_gt (by rw [← board_lt,id] at w;exact w)

theorem support_size (p : DoubleBlock d) (h : Admission x y d) : mu (support d) ≤ mu d := by
  obtain ⟨cs,e⟩ := (support_min p h).1
  have t := best_size p
  rw [← mu_cols (best d),← e,mu_app,mu_cols] at t;omega

theorem support_strong (p : DoubleBlock d) (h : Admission x y d) : Strong (support d) := by
  obtain ⟨g,b⟩ := best_shape h
  obtain ⟨⟨cs,e⟩,_,k⟩ := cut_spec p g b
  change (support d).cols ++ cs = _ at e
  have a (c : Column) (u : c ∈ (support d).cols.tail) : c ≠ [] ∧ c ≠ lowRoot := by
    obtain ⟨i,r⟩ := List.mem_iff_getElem?.mp u
    rw [List.getElem?_tail] at r
    have l := (List.getElem?_eq_some_iff.mp r).1
    have y := k (i+1) (by omega) l
    have f : (best d).cols[i+1]? = some c := by rw [← e,List.getElem?_append_left l];exact r
    obtain ⟨w,q⟩ := List.getElem?_eq_some_iff.mp f
    obtain ⟨ds,t⟩ := (p.shifted (i+1-1)).start
    have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
    rw [Enough,tailAt,← id (shift _ _ _),t,List.drop_eq_getElem_cons w,q,board_le] at y
    exact ⟨fun z => by rw [z] at y;exact y.not_gt (List.Lex.rel List.Lex.nil),
      fun z => by rw [z] at y;exact y.not_gt (List.Lex.rel (List.Lex.cons List.Lex.nil))⟩
  refine ⟨⟨by rw [R4Validity.columns];rfl,?_⟩,?_⟩
  · rw [R4Validity.columns,← List.map_tail]
    intro n
    obtain ⟨c,m,v⟩ := List.mem_map.mp n
    exact (a c m).1 ((R4Validity.col_nil _).mp v)
  intro n;rw [support,floorAt,Tree.cols,List.mem_cons] at n
  exact (a _ (n.resolve_left (by decide))).2 rfl

theorem least_of_install (p : DoubleBlock d) (e : support d = a.val.val)
    (g : Admission a b d) : Least d a := by
  refine ⟨⟨_,g⟩,fun x _ h => le_of_not_gt ?_⟩
  intro l
  have t := support_necessary p h
  rw [e] at t;exact t.not_gt ((R5TriProbe.compare _ _).mp l)

def Supplied (d : Forest) := DoubleBlock d ∧
  ((∃ a b, Admission a b d) ∨ (∃ a : Cut, Strong a.val.val ∧ doubleRoot ∉ a.val.val.cols ∧ d = lift a.val.val))

theorem supplied (s : Strong x.val.val) (m : d ∈ letters x.val.val) : Supplied d := by
  refine ⟨letters_block s m,?_⟩
  have a : d ∈ doubles x.val.val → ∃ u v, Admission u v d := by
    intro e;obtain ⟨u,v,h,_⟩ := permits s e;exact ⟨_,_,h⟩
  rw [letters] at m;split at m
  · rcases prepend_mem m with rfl|e
    · obtain ⟨u,e,h,_,n⟩ := high_spec s
      exact .inr ⟨_,h,n,by rw [e]⟩
    exact .inl (a e)
  exact .inl (a m)

theorem Supplied.strong (h : Supplied d) : Strong (support d) := by
  rcases h.2 with ⟨_,_,a⟩|⟨_,s,u,rfl⟩
  · exact support_strong h.1 a
  rw [cap_support s u];exact s

theorem Supplied.small (h : Supplied d) : mu (support d) ≤ mu d := by
  rcases h.2 with ⟨_,_,a⟩|⟨_,s,u,rfl⟩
  · exact support_size h.1 a
  have k := best_size h.1
  rw [cap_best ((strong_raw _).mp s).1] at k
  rw [cap_support s u];exact k

def strictSupport (d : Forest) := (letters (support d)).takeWhile (fun t => decide (d < t))

theorem high_letters (s : Strong a.val.val) (u : doubleRoot ∉ a.val.val.cols) :
    letters a.val.val = if 1 < a.val.val.cols.length then [lift a.val.val] else [] := by
  have r : a.val.val.cols.drop (cut a.val.val) = [] := by
    rw [cut,List.idxOf_eq_length_iff.mpr u,List.drop_length]
  rw [letters,cut_doubles s,r,high_self u,cut,List.idxOf_eq_length_iff.mpr u]
  split <;> rfl

theorem first_strict (s : Strong x.val.val) (e : letters x.val.val = d :: ds) :
    strictSupport d = [] := by
  obtain ⟨a,⟨k,v⟩,_⟩ := first_origin s e
  rw [strictSupport,k,high_letters v.1.1 v.1.2.1]
  split
  · rw [List.takeWhile_cons,if_neg (by simpa using v.1.2.2)]
  rfl
end R5ZSupportBT

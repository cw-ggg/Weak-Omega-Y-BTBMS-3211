import R5ZPhysBlock

/-! §2.3 式 (2.5)。由先序区间和实际嵌入的附高，排除后体等长。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT
variable {E : Forest} {c o : ColAddr} {p k : ℕ}

theorem body_span (h : InL E) (ne : 0 < k) (len : k ≤ (parents E c).length)
    (path : FPath E c (query E c k) (cutStart E c k) p)
    (r : c.resolve 0 p = some o) {j : ℕ}
    (st : ∀ i ≤ j, c.OnStack ⟨o.path,i⟩ ∨ c = ⟨o.path,i⟩) :
    (body E o).cols = (follow E o).take (j-o.col) ++
      segment p ((follow E o).drop (j-o.col)) := by
  have a := included h ne len path r st
  simp only [body,Tree.cols,segment,ColAddr.resolve_num r]
  conv_lhs => rw [← List.take_append_drop (j-o.col) (follow E o)]
  rw [List.takeWhile_append_of_pos a]

theorem segment_len {p q : ℕ} (le : p ≤ q) (a : List Column) :
    (segment q a).length ≤ (segment p a).length := by
  induction a with
  | nil => exact le_rfl
  | cons y a ih =>
    rw [segment,segment,List.takeWhile_cons,List.takeWhile_cons]
    split
    · rename_i high
      have low : stays p y = true := by
        cases y with
        | nil => contradiction
        | cons u y => exact decide_eq_true (le.trans (of_decide_eq_true high : q ≤ u.1))
      rw [if_pos low,List.length_cons,List.length_cons];exact Nat.succ_le_succ ih
    exact Nat.zero_le _

theorem horizontal_shorter (h : InL E) (hc : c ∈ E.colAddrs) (ne : 0 < k)
    (len : k ≤ (parents E c).length)
    (path : FPath E c (query E c k) (cutStart E c k) p)
    (r : c.resolve 0 p = some o) (level : o.path = c.path) (lt : o.col < c.col) :
    (body E c).cols.length < (body E o).cols.length := by
  have st : ∀ i ≤ c.col, c.OnStack ⟨o.path,i⟩ ∨ c = ⟨o.path,i⟩ := by
    intro i ii
    rcases ii.eq_or_lt with rfl|l
    · right;rw [level]
    exact .inl (.inr ⟨level,l⟩)
  rw [body_span h ne len path r st,List.length_append]
  have eq : (follow E o).drop (c.col-o.col) = follow E c := by
    rw [follow,follow,level,List.drop_drop,show o.col+1+(c.col-o.col) = c.col+1 by omega]
  rw [eq]
  obtain ⟨F,_,ff,_,_,l⟩ := localSuffix_spec_G6 hc
  have np : 0 < ((follow E o).take (c.col-o.col)).length := by
    rw [follow,level,ff,Option.getD_some,List.length_take,List.length_drop];omega
  exact lt_of_le_of_lt (segment_len (ColAddr.resolve_lt r).le (follow E c))
    (Nat.lt_add_of_pos_left np)

theorem inner_le {F G : Forest} {π : List (ℕ × ℕ)}
    (e : F.forestAt π = some G) : mu G ≤ mu F := by
  induction π generalizing F with
  | nil => rw [Tree.forestAt,Option.some.injEq] at e; rw [e]
  | cons v π ih =>
    rcases v with ⟨j,k⟩
    rw [Tree.forestAt] at e
    cases z : F.cols[j]?.bind (·[k]?) with
    | none => rw [z] at e; contradiction
    | some a =>
      rw [z] at e
      rcases a with ⟨q,H⟩
      obtain ⟨col,hcol,get⟩ := Option.bind_eq_some_iff.mp z
      have t := mu_lt_of_colAt_E2 [] F j (col := col) (by simpa [Tree.colAt,Tree.forestAt])
        (List.mem_of_getElem? get)
      exact (ih e).trans t.le

theorem body_le {F : Forest} (eq : E.forestAt c.path = some F) : mu (body E c) ≤ mu F := by
  rcases F with ⟨cs⟩
  simp only [body,follow,eq,Option.getD_some,Tree.cols,mu_node_E2,segment]
  obtain ⟨r,h⟩ := (List.takeWhile_prefix (l := cs.drop (c.col+1)) (stays (c.num 0)))
  conv_rhs => rw [← List.take_append_drop (c.col+1) cs,← h]
  rw [wordCols_append,wordCols_append,List.length_append,List.length_append];omega

theorem vertical_shorter (h : InL E) (hc : c ∈ E.colAddrs) (ne : 0 < k)
    (len : k ≤ (parents E c).length)
    (path : FPath E c (query E c k) (cutStart E c k) p)
    (r : c.resolve 0 p = some o) (no : o.container c = none)
    {t j i : ℕ} (get : c.path[t]? = some (j,i)) (level : o.path = c.path.take t)
    (le : o.col ≤ j) : mu (body E c) < mu (body E o) := by
  let e : EntryAddr := ⟨⟨o.path,j⟩,i⟩
  have con : e.Contains c := by
    have l := (List.getElem?_eq_some_iff.mp get).1
    change o.path ++ [(j,i)] <+: c.path
    rw [level,← (List.getElem?_eq_some_iff.mp get).2, List.take_append_getElem l]
    exact List.take_prefix _ _
  have lt : o.col < j := by
    apply lt_of_le_of_ne le
    intro y
    have eq : e.col = o := by unfold e;rw [← y]
    have v := (ColAddr.container_spec o c e).mpr ⟨eq,con⟩
    rw [no] at v;contradiction
  have st : ∀ l ≤ j, c.OnStack ⟨o.path,l⟩ ∨ c = ⟨o.path,l⟩ :=
    fun l y => .inl (.inl ⟨t,j,i,get,level,y⟩)
  obtain ⟨x,xe⟩ := Option.isSome_iff_exists.mp
    ((Tree.mem_entryAddrs_iff _ _).mp (mem_entryAddrs_of_contains hc con))
  obtain ⟨col,gcol,gx⟩ := Tree.colAt_of_entryAt xe
  have mem : col ∈ (body E o).cols := by
    rw [body_span h ne len path r st]
    apply List.mem_append_left
    apply List.mem_of_getElem? (i := j-(o.col+1))
    rw [List.getElem?_take_of_lt (by omega),follow,List.getElem?_drop,
      Nat.add_sub_of_le lt]
    change (E.forestAt o.path).bind (·.cols[j]?) = some col at gcol
    cases z : E.forestAt o.path with
    | none => rw [z] at gcol;contradiction
    | some G => rw [z] at gcol;exact gcol
  have inbody : mu x.2 < mu (body E o) :=
    (wordCol_length_mem_E2 0 (List.mem_of_getElem? gx)).trans_le (wordCols_length_mem_E2 0 mem)
  obtain ⟨F,_,hf,_⟩ := localSuffix_spec_G6 hc
  refine (body_le hf).trans_lt (lt_of_le_of_lt ?_ inbody)
  obtain ⟨rest,eq⟩ := con
  rw [← eq,Tree.forestAt_append,Tree.forestAt_heightPath,Tree.heightAt,xe] at hf
  exact inner_le (π := rest) hf

/-- 完整原生 (2.5) 的必要向，包括原生第一、第二裸及内价中的所有列。
    对任一实际前额，指定较早号只须在含等查询链上，下一父已经退出。 -/
theorem native_body (std : IsStd E) (ne : query E c k ≠ [])
    (up : IsUpward E c k p) (path : FPath E c (query E c k) (cutStart E c k) p)
    (r : c.resolve 0 p = some o) (same : (row E c).drop k = rest (row E o) (query E c k)) :
    body E c < shift p (c.num 0-p) (body E o) := by
  have h := std_inL std
  obtain ⟨hc,len,_⟩ := isUpward_iff_parents_D7.mp up
  have pos : 0 < k := Nat.pos_of_ne_zero (fun y => by subst k;exact ne rfl)
  have b := native_exit std ne up path r
  have z := (b.resolve_left (not_lt_of_ge (congrArg tokens same).ge)).2
  rw [ColAddr.resolve_num r] at z
  have le : body E c ≤ shift p (c.num 0-p) (body E o) := by
    rw [← ColAddr.resolve_num r] at z ⊢
    exact body_mono (ColAddr.num_lt_of_onStack 0 ((ColAddr.resolve_spec 0 _ _ _).mp r).1).le z
  apply lt_of_le_of_ne le
  intro eq
  rcases ((ColAddr.resolve_spec 0 _ _ _).mp r).1 with ⟨t,j,i,get,level,l⟩|⟨level,lt⟩
  · have w := vertical_shorter h hc pos len path r (no_owner h hc len ne path r same) get level l
    rw [eq,mu_eq_length_gword,mu_eq_length_gword] at w
    exact (N_shift_E3 _ _ _).not_lt w
  · have w := horizontal_shorter h hc pos len path r level lt
    rw [eq,shift,cols_length_map_E3] at w
    exact (lt_irrefl _ w)

end R5Z.Phys

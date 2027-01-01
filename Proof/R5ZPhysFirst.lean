import R5ZPhysLate

/-! 首个同层直接孩子的首段压住任意实际查询额。实付可以在另一层。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {E : Forest} {c o u v : ColAddr} {i j k p q x : ℕ} {R T : Row Key} {Q : List Key}

theorem Pays.raise (a : Pays R x Q) (le : tokens R ≤ tokens T) (cap : ∀ b ∈ T, b.1 ≤ x) :
    Pays T x Q := by
  obtain ⟨U,⟨D,h⟩,e⟩ := a
  rw [← h,tokens_append] at le
  obtain ⟨V,b,z⟩ := bill_compare ((OY.pre_le _ _).trans le) cap
  exact ⟨V,b,e.trans z⟩

theorem pays_direct (std : IsStd E) (a : (parents E c)[0]? = some x)
    (pay : (parents E c)[k]? = some x) : Pays (row E c) x (query E c (k+1)) := by
  obtain ⟨V,e,_,n⟩ := bill_at_range (std_inL std) a pay (Nat.zero_le _)
  refine ⟨V,?_,?_⟩
  · rw [e,List.drop_zero,Nat.sub_zero]; exact List.take_prefix _ _
  rw [same_band n (Nat.zero_le _) e,query,cutQuery_zero,OY.nil_credit]

theorem pays_sibling (std : IsStd E) (a : (parents E c)[0]? = some x) (d : v.num 0 = x+1)
    (b : (parents E v)[0]? = some x) (vis : c = v ∨ c.resolve 0 (x+1) = some v)
    (paid : Pays (row E c) x Q) : Pays (row E v) x Q := by
  rcases vis with rfl|r
  · exact paid
  refine paid.raise (native_sibling std a r b) ?_
  intro y l
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp l
  exact Nat.le_of_lt_succ (early_row (std_inL std).1 d z m)

theorem pays_first (std : IsStd E) (pay : (parents E c)[k]? = some x) (d : v.num 0 = x+1)
    (b : (parents E v)[0]? = some x) (vis : c = v ∨ c.resolve 0 (x+1) = some v) :
    Pays (row E v) x (query E c (k+1)) := by
  obtain ⟨q,a,_⟩ := first_to_paid (std_inL std) pay
  rcases direct_amount std a pay with rfl|⟨m,u,j,r,_,g,e,l⟩
  · exact pays_sibling std a d b vis (pays_direct std a pay)
  refine pays_sibling std g d b ?_ ((pays_direct std g e).weaken l)
  have lo := (parent_lt (std_inL std).1 g).trans_eq (ColAddr.resolve_num r)
  have hi := ColAddr.resolve_lt r
  rcases vis with rfl|r'
  · omega
  rcases (show x+1 ≤ m from lo).eq_or_lt with eq|lt
  · subst m; exact .inl (Option.some.inj (r.symm.trans r'))
  exact .inr ((ColAddr.resolve_of_resolve_lt r lt).trans r')

/-- 位置 x 的同出口不能落在 x 自己某一笔的内价中。下一列仍在同一层。 -/
theorem next_visible (r : c.resolve 0 x = some o) (no : o.container c = none) :
    let v : ColAddr := ⟨o.path,o.col+1⟩
    v.num 0 = x+1 ∧ (c = v ∨ c.resolve 0 (x+1) = some v) := by
  let v : ColAddr := ⟨o.path,o.col+1⟩
  have d : v.num 0 = x+1 := by rw [← ColAddr.resolve_num r]; simp [v,ColAddr.num,Nat.add_assoc]
  refine ⟨d,?_⟩
  rcases ((ColAddr.resolve_spec 0 _ _ _).mp r).1 with ⟨t,j,i,get,level,l⟩|⟨level,lt⟩
  · have ne : o.col ≠ j := by
      intro h
      let e : EntryAddr := ⟨o,i⟩
      have con : e.Contains c := by
        change o.path ++ [(o.col,i)] <+: c.path
        obtain ⟨lt,y⟩ := List.getElem?_eq_some_iff.mp get
        rw [level,h,← y,List.take_append_getElem lt]
        exact List.take_prefix _ _
      have y := (ColAddr.container_spec o c e).mpr ⟨rfl,con⟩
      rw [no] at y;contradiction
    exact .inr ((ColAddr.resolve_spec 0 _ _ _).mpr ⟨.inl ⟨t,j,i,get,level,show o.col + 1 ≤ j by omega⟩,d⟩)
  rcases (show o.col+1 ≤ c.col from lt).eq_or_lt with e|e
  · left; simp [level,e]
  exact .inr ((ColAddr.resolve_spec 0 _ _ _).mpr ⟨.inr ⟨level,e⟩,d⟩)

theorem body_first (v0 : v = ⟨o.path,o.col+1⟩)
    (b : (parents E v)[0]? = some x) (n : o.num 0 = x) :
    ∃ L, body E o = forest (raw E v :: L) := by
  have m := mem_colAddrs_of_parents b
  obtain ⟨C,y⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  have h : raw E v = C := by rw [raw,y];rfl
  have z : stays x C = true := by
    change ((raw E v).map Prod.fst)[0]? = some x at b
    rw [h] at b
    cases C with
    | nil => contradiction
    | cons a C =>
      rw [List.map_cons,List.getElem?_cons_zero,Option.some.injEq] at b
      exact decide_eq_true b.ge
  subst v
  obtain ⟨F,a,get⟩ := Option.bind_eq_some_iff.mp y
  have u : (follow E o).head? = some C := by
    rw [follow,List.head?_drop,a];exact get
  obtain ⟨T,w⟩ := List.head?_eq_some_iff.mp u
  rw [body,w,segment,n,List.takeWhile_cons,if_pos z,h]
  exact ⟨_,rfl⟩

end R5Z.Phys

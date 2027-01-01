import R5ZPhysPath

/-! §6.1 第四项。含等号时依同一实额穿越若干次严格查询，并复合整后体的严格界。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT Relation
variable {E : Forest} {c o : ColAddr} {k p a : ℕ} {W : List Key}

/-- 先用严格查询走到 `a`，再用含等查询走到 `p`。直接从真标准性推出。 -/
theorem mixed_cut (std : IsStd E) (ne : W ≠ []) (up : IsUpward E c k p)
    (w : query E c k = W) (g0 : Along E c k a) (f0 : FPath E c W a p)
    (r : c.resolve 0 p = some o) :
    suffix E c k < shift p (c.num 0-p) (suffix E o (pos (row E o) W)) := by
  have h := std_inL std
  induction a using Nat.strong_induction_on generalizing c k with
  | h a ih =>
    have positive : k ≠ 0 := by intro e; subst k; exact ne w.symm
    have pa := fle h.1 f0
    obtain ⟨hc,hk,hu⟩ := isUpward_iff_parents_D7.mp up
    have ac : a < c.num 0 :=
      lt_of_le_of_lt (path_le h.1 g0) (cutStart_lt h.1 hc hk (Nat.zero_le p |>.trans_lt (ColAddr.resolve_lt r)))
    by_cases eq : a = p
    · subst a; rw [← w]
      exact native_cut std up (fun e => (positive e).elim) g0 r
    obtain ⟨y,ry⟩ := Option.isSome_iff_exists.mp
      ((ColAddr.resolve_isSome_iff 0 c a).mpr ⟨Nat.zero_le _,ac⟩)
    have ay := ColAddr.resolve_num ry
    by_cases early : ∀ q, g (row E y) W = some q → q < p
    · obtain ⟨b,edge,t⟩ := f0.cases_head.resolve_left eq
      have lt := FEdge.lt h.1 edge
      obtain ⟨u,ru,fu⟩ := edge
      obtain rfl := Option.some.inj (ry.symm.trans ru)
      have hit' : hit (row E y) W := by
        by_contra nh
        rw [read_f,if_neg nh] at fu
        exact (early _ fu).not_ge (fle h.1 t)
      obtain ⟨_,len,ht⟩ := hit_start ne hit'
      have bq := Option.some.inj (ht.symm.trans fu)
      have up' : IsUpward E y (pos (row E y) W) p := by
        rw [isUpward_iff_parents_D7]
        exact ⟨mem_colAddrs_of_onStack hc ((ColAddr.resolve_spec 0 _ _ _).mp ry).1,
          len, fun q z => early q (by rw [read_g]; exact z)⟩
      have ro : y.resolve 0 p = some o := by
        rw [ColAddr.resolve_of_resolve_lt ry (lt_of_le_of_ne pa (Ne.symm eq)),r]
      have t' := (f_stack h.1 ry lt).mp t
      have s := ih b lt up' hit' (by rw [← bq]; exact .refl) t' ro
      have up'' : IsUpward E c k a := isUpward_iff_parents_D7.mpr
        ⟨hc,hk,fun q z => (hu q z).trans_le pa⟩
      have first := native_cut std up'' (fun e => (positive e).elim) g0 ry
      rw [w] at first
      rw [ay] at s
      rw [shift_split_G7 pa ac.le]
      exact first.trans ((shift_lt_shift _ _).mpr s)
    · push Not at early
      obtain ⟨q,hq,le⟩ := early
      have edge := (read_edge E c W a q).mpr ⟨y,ry,hq⟩
      have t := f_suffix h.1 (g_refines h ne edge) f0 le
      exact ih q (edge_lt h.1 edge) up w (of_along w ((to_along g0 w).tail edge)) t r

theorem native_f (std : IsStd E) (ne : query E c k ≠ []) (up : IsUpward E c k p)
    (path : FPath E c (query E c k) (cutStart E c k) p) (r : c.resolve 0 p = some o) :
    suffix E c k < shift p (c.num 0-p) (suffix E o (pos (row E o) (query E c k))) :=
  mixed_cut std ne up rfl .refl path r

theorem early_row (v : CondV E) (rn : o.num 0 = p) : ∀ x ∈ raw E o, x.1 < p := by
  intro x hx
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  rw [← rn]
  exact parent_lt v (k := i) (by rw [parents,List.getElem?_map];exact congrArg (Option.map Prod.fst) hi)

theorem shift_row (l : p ≤ a) (C : Column) (h : ∀ x ∈ C, x.1 < p) :
    priceRow a (Tree.mapCol (shiftVal p (a-p)) C) = priceRow p C := by
  rw [ker_mapCol_fix h]
  simp only [priceRow,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro x _
  have y := relKey_shift p (a-p) 1 p le_rfl x.2
  rw [one_mul,Nat.add_sub_of_le l,kappa_fix _ _ _ _ le_rfl] at y
  rw [y]

def after (E : Forest) (c : ColAddr) : Forest := .node (follow E c)

def Bound (E : Forest) (c o : ColAddr) (k : ℕ) (W : List Key) : Prop :=
  let u := tokens ((row E c).drop k)
  let v := tokens (rest (row E o) W)
  u < v ∨ u = v ∧ after E c < shift (o.num 0) (c.num 0 - o.num 0) (after E o)

theorem as_bound (v : CondV E) (r : c.resolve 0 p = some o) (z :
    suffix E c k < shift p (c.num 0-p) (suffix E o (pos (row E o) W))) :
    Bound E c o k W := by
  have l := (ColAddr.resolve_lt r).le
  have rn := ColAddr.resolve_num r
  rw [suffix,suffix,ker_shift_node,List.map_cons,compare_rows (c.num 0),
    shift_row l _ (fun x hx => early_row v rn x (List.mem_of_mem_drop hx))] at z
  rw [Bound,after,after,ker_shift_node]
  simp only [rest,row,rn,priceRow,List.map_drop] at z ⊢
  exact z

/-- 强同出口判据。保留每一槽的父与费用，整列相等才比较同层完整后缀。 -/
theorem native_exit (std : IsStd E) (ne : query E c k ≠ []) (up : IsUpward E c k p)
    (path : FPath E c (query E c k) (cutStart E c k) p) (r : c.resolve 0 p = some o) :
    Bound E c o k (query E c k) :=
  as_bound (std_inL std).1 r (native_f std ne up path r)

theorem strict_exit (std : IsStd E) (up : IsUpward E c k p) (inside : InLevel c k p)
    (path : Along E c k p) (r : c.resolve 0 p = some o) :
    Bound E c o k (query E c k) :=
  as_bound (std_inL std).1 r (native_cut std up inside path r)

theorem Bound.weak (b : Bound E c o k W) :
    tokens ((row E c).drop k) ≤ tokens (rest (row E o) W) :=
  b.elim le_of_lt (fun e => e.1.le)

end R5Z.Phys

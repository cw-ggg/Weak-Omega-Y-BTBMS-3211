import R4ForestQB

/-! Complete relative keys at every physical slot, including copied route containers. -/
set_option autoImplicit false
namespace R5KRank
open BTBMS BTBMS.Scan BTBMS.Closure R4Forest

def ladder (k : Nat) : Forest := .node (pairRow 0 0 :: pairRow 1 1 ::
  (List.range k).map (fun i => pairRow (2 + i) 1))

def cap (k : Nat) : Key := relKey 0 (ladder k)

def AtSlots (P : Nat → Forest → Prop) (a : Nat) (c : Column) : Prop :=
  ∀ x ∈ c, P a x.2

def Bounded (D : Key) (E : Forest) : Prop :=
  spxAll (AtSlots fun a H => relKey a H ≤ D) 0 E

variable {D : Key} {A B : Forest} {n : Nat}

theorem Bounded.entry (h : Bounded D A) {e : EntryAddr} {x : Nat × Forest}
    (he : A.entryAt e = some x) : relKey (e.col.num 0) x.2 ≤ D := by
  obtain ⟨_, hc, hi⟩ := Tree.colAt_of_entryAt he
  exact h _ _ hc x (List.mem_of_getElem? hi)

theorem atSlots_of_entry {P : Nat → Forest → Prop}
    (h : ∀ (e : EntryAddr) x, A.entryAt e = some x → P (e.col.num 0) x.2) :
    spxAll (AtSlots P) 0 A := by
  intro c col hc x hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  exact h ⟨c,i⟩ x (by rw [Tree.entryAt, hc]; exact hi)

/-- A first drop in the depth coordinate is a strict decrease of the entire forest. -/
theorem decAt_lt {a : Nat} (h : decAt_E2 wdep_E2 (word A) (word B) a) : B < A := by
  apply (word_lt_iff _ _).mp
  apply lt_of_firstDec_E3 (a := a)
  refine ⟨h.1, h.2.1, h.2.2.imp_right ?_⟩
  rintro ⟨x,y,hx,hy,lt⟩
  exact ⟨x,y,hx,hy,Prod.Lex.lt_iff.mpr (Or.inl lt)⟩

/-- Special steps include the case when no copy of the final head survives. -/
theorem special_slots {P : Nat → Forest → Prop}
    (lower : ∀ a H J, corrS_E2 J H → P a H → P a J)
    (src : InL A) (kind : stepKind A = some .special) (step : expand A n = some B)
    (old : spxAll (AtSlots P) 0 A) : spxAll (AtSlots P) 0 B := by
  obtain ⟨π,G,cs,L,p,H,N,route,atG,shape,ne,pos,rfl⟩ := spx_special_shape src kind step
  have hc : A.colAt ⟨π, cs.length⟩ = some (L ++ [(p,H)]) := by simp [Tree.colAt, atG, shape]
  refine (spxAll_replace (φ := AtSlots P) corrS_E2 (fun ys => corrS_top_E2 ys ne pos)
    corrS_snoc_E2 ?_ π A G cs 0 route atG shape old ?_ ?_).1
  · intro a zs q X Y hxy h x hx
    rcases List.mem_append.mp hx with left | right
    · exact h x (List.mem_append_left _ left)
    · obtain rfl := List.mem_singleton.mp right
      exact lower a X Y hxy (h (q,X) (by simp))
  · intro x hx
    rcases spx_mem_special hx with left | rfl
    · exact old _ _ hc x (List.mem_append_left _ left)
    · exact lower _ _ _ (corrS_dropLast_E2 ne) (old _ _ hc (p,H) (by simp))
  · intro x hx
    rcases spx_mem_special hx with left | rfl
    · exact spxAll_height old hc x (List.mem_append_left _ left)
    · exact spxAll_dropLast (spxAll_height old hc (p,H) (by simp))

private theorem phase_le {F : Forest} (old : Bounded (relKey 0 F) A)
    (src : InL A) {sd : StopData} {rd : RootData} (hs : stopData A = some sd)
    (hr : rootData A = some rd) {e : EntryAddr} {x : Nat × Forest} (hx : A.entryAt e = some x)
    {j : Nat} (phase : j = 0 ∨ sd.r ≤ e.col.num 0) (hj : j ≤ n) {J : Forest}
    (origin : J = shift sd.r (j * period sd) x.2 ∨
      (e.heightPath <+: sd.col.path ∧ J = replaceAt sd.r (j * period sd) (zs_E3 A sd rd n j)
        (sd.depth - e.col.path.length - 1) x.2)) :
    relKey (e.col.num 0 + j * period sd) J ≤ relKey 0 F := by
  have upper := (kappa_strictMono sd.r (period sd) j).monotone (old.entry hx)
  rw [kappa_eq_E3 _ _ _ _ phase, kappa_fix _ _ _ _ (Nat.zero_le _)] at upper
  rcases origin with rfl | ⟨route,rfl⟩
  · exact upper
  · refine le_trans ?_ upper
    exact ((keyWord_lt_iff_D3 _ _).mp (lt_of_firstDec_E3
      (firstDec_keyWord_E3 _ (routeFD_E3 src hs hr hx route hj)))).le

/-- Ordinary expansions may lengthen heights. The context uses phase zero. -/
theorem Bounded.ordinary {F : Forest} (old : Bounded (relKey 0 F) A)
    (src : InL A) (kind : stepKind A = some .ordinary) (step : expand A n = some B) :
    Bounded (relKey 0 F) B := by
  obtain ⟨sd,hs⟩ := Option.isSome_iff_exists.mp (stopData_of_stepKind kind (by decide))
  obtain ⟨rd,hr⟩ := Option.isSome_iff_exists.mp (rootData_of_ordinary kind)
  apply atSlots_of_entry
  intro e y hy
  rcases ord_entry_origin_E3 src kind step hs hr hy with
    ⟨_,_,same⟩ | ⟨route,x,hx,rfl⟩ | ⟨_,e₀,j,hj,tmpl,x,hx,_,num,orig⟩
  · exact old.entry same
  · have h := phase_le old src hs hr hx (Or.inl rfl) (Nat.zero_le n)
      (Or.inr ⟨route,rfl⟩)
    simpa only [Nat.zero_mul, Nat.add_zero, replaceAt_zero_E3] using h
  · rw [num]
    exact phase_le old src hs hr hx (Or.inr tmpl.2.1) hj (orig.imp_left And.right)

/-- Preservation for every pure relative upper bound on the actual expansion operation. -/
theorem Bounded.expand {F : Forest} (old : Bounded (relKey 0 F) A)
    (src : InL A) (step : BTBMS.expand A n = some B) : Bounded (relKey 0 F) B := by
  by_cases empty : A = Tree.empty
  · subst A; rw [expand_empty] at step; cases step; exact old
  obtain ⟨kind,hk⟩ := Option.isSome_iff_exists.mp (stepKind_isSome empty src.1 src.2.1)
  cases kind with
  | deletion => rw [expand_deletion hk] at step; cases step; exact spxAll_dropLast old
  | ordinary => exact old.ordinary src hk step
  | special =>
    refine special_slots ?_ src hk step old
    rintro a H J ⟨_,hd,_⟩ h
    exact ((relKey_lt_iff a J H).mpr (decAt_lt hd)).le.trans h

/-- The unique nonempty height in the initial child, with physical labels. -/
def initial (k : Nat) : Forest := .node (pairRow 1 1 :: pairRow 2 2 ::
  (List.range k).map (fun i => pairRow (3 + i) 2))

theorem initial_key (k : Nat) : relKey 1 (initial k) = cap k := by
  simp only [initial, cap, ladder, relKey_node, treeMapCols_eq_map, List.map_cons, List.map_map]
  refine congrArg Tree.node (congrArg (List.cons _) (congrArg (List.cons _) ?_))
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, pairRow, Tree.mapCol, relLabel, if_neg (by omega : ¬3+i < 1),
    if_neg (by omega : ¬2+i < 0), Nat.sub_zero, show 3+i-1 = 2+i by omega]
  rfl

theorem initial_bare (k : Nat) (Q : Nat → Column → Prop) (b : Nat)
    (row : ∀ a i j, Q a (pairRow i j)) : spxAll Q b (initial k) := by
  refine spxAll_node.mpr ?_
  intro i c hc
  obtain ⟨p,q,rfl⟩ : ∃ p q, c = pairRow p q := by
    have hm := List.mem_of_getElem? hc
    simp only [List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | rfl | ⟨j,_,rfl⟩ <;> exact ⟨_,_,rfl⟩
  refine ⟨row _ _ _, ?_⟩
  intro x hx
  simp only [pairRow, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> refine spxAll_node.mpr ?_ <;> simp

theorem child_slots {P : Nat → Forest → Prop} {k : Nat}
    (nil : ∀ a, P a Tree.empty) (head : P 1 (initial k)) : spxAll (AtSlots P) 0 (child k) := by
  rw [child_eq]
  refine spxAll_node.mpr ?_
  intro j c hc
  change ([[], [(0,initial k)]] : List Column)[j]? = some c at hc
  match j with
  | 0 => cases hc; simp [AtSlots]
  | 1 =>
    cases hc
    simp only [AtSlots, List.mem_singleton, forall_eq, head, true_and]
    apply initial_bare
    simp [AtSlots, pairRow, nil]
  | _+2 => simp at hc

theorem child_bound (k : Nat) : Bounded (cap k) (child k) := by
  refine child_slots (fun a => ?_) (initial_key k).le
  exact (relKey_empty_lt (Forest.empty_lt (show ladder k ≠ Tree.empty by
    simp [ladder, Tree.empty]))).le

/-- Restrict genuine paper histories to any invariant of successful real expansions. -/
theorem paper_induction {P : Forest → Prop} (keep : ∀ {X Y : Forest} {m : Nat},
    P X → InL X → expand X m = some Y → P Y) (std : IsStd A) (ha : P A)
    {ns : List Nat} (hist : ns.foldlM paperOp A = some B) : IsStd B ∧ P B := by
  induction ns generalizing A with
  | nil => cases hist; exact ⟨std,ha⟩
  | cons i ns ih =>
    rw [List.foldlM_cons] at hist
    cases op : paperOp A i with
    | none => rw [op] at hist; cases hist
    | some Y =>
      rw [op] at hist
      have ne : A ≠ Tree.empty := by rintro rfl; cases op
      have hL := std_inL std
      have step := (expand_eq_paperOp ne hL.1 hL.2.1 i).trans op
      exact ih (IsStd.expand i std step) (keep ha hL step) hist

theorem descendant {k : Nat} {ns : List Nat} (hist : ns.foldlM paperOp (child k) = some B) :
    IsStd B ∧ Bounded (cap k) B :=
  paper_induction (P := Bounded (cap k)) (fun h => h.expand) (child_spec k).2.1 (child_bound k) hist

/-- Only the covering trajectory must satisfy the cap. Every finite prefix suffices. -/
theorem lift_bounded {k j : Nat} {x : Nat → Forest} (start : x 0 ≤ child k)
    (std : ∀ i, i < j → IsStd (x (i+1))) (dec : ∀ i, i < j → x (i+1) < x i) :
    Bounded (cap k) (liftChain (child k) x j) :=
  (descendant (lift_prefix (std_inL (child_spec k).2.1) start j std dec).2.2.2.1).2

end R5KRank

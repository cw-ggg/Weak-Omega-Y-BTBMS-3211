import R5ZPhysBand

/-! 实付转父以后，同一父段的实际累计不超过旧发送列的某一笔。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {E : Forest} {c o : ColAddr} {i j k p q : ℕ} {V U W : List Key} {R : Row Key}

theorem bill_compare (le : tokens (bill p V) ≤ tokens R) (cap : ∀ x ∈ R, x.1 ≤ p) :
    ∃ U, bill p U <+: R ∧ V ≤ U := by
  induction V generalizing R with
  | nil => exact ⟨[],List.nil_prefix,le_rfl⟩
  | cons a V ih =>
    cases R with
    | nil => exact ((List.nil_lt_cons _ _).not_ge le).elim
    | cons y R =>
      obtain ⟨z,b⟩ := y
      change toLex (p,a) :: tokens (bill p V) ≤ toLex (z,b) :: tokens R at le
      rcases cons_cases le with lt|⟨eq,t⟩
      · have u := (Prod.Lex.lt_iff.mp lt).resolve_left (cap _ List.mem_cons_self).not_gt
        change p = z ∧ a < b at u
        obtain ⟨rfl,less⟩ := u
        exact ⟨[b],⟨R,rfl⟩,le_of_lt (List.Lex.rel less)⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (toLex.injective eq)
      obtain ⟨U,⟨T,d⟩,l⟩ := ih t (fun x u => cap x (List.mem_cons_of_mem _ u))
      exact ⟨a::U,⟨T,congrArg ((p,a) :: ·) d⟩,List.cons_le_cons _ l⟩

theorem bill_sorted (d : Noninc (tokens R)) (pre : bill p U <+: R) : Noninc U := by
  have t := (List.pairwise_map.mp d).sublist pre.sublist
  apply (List.pairwise_map.mp t).imp
  intro a b y; exact ((Prod.Lex.le_iff.mp y).resolve_left (lt_irrefl p)).2

theorem same_band (n : Noninc V) (l : j ≤ k)
    (e : bill p V = ((row E c).drop j).take (k+1-j)) :
    query E c (k+1) = OY.credit (query E c j) V := by
  rw [query,query,cutQuery,← Nat.add_sub_of_le (show j ≤ k+1 by omega),List.take_add,
    ← nu_append_nu,Guard.nu_reduce,OY.reduce_append (nu_noninc _)]
  have eq := congrArg keys e
  rw [keys_bill] at eq
  simp only [keys,List.map_take,List.map_drop] at eq
  rw [← Guard.nu_reduce]
  simp only [keys]
  rw [← eq,nu_of_noninc n]; rfl

theorem sender_band (n : Noninc W) (sorted : Noninc (tokens R)) (l : 0 < U.length)
    (pre : bill p U <+: rest R W) :
    ∃ i, PhysBT.parent R i = some p ∧ OY.credit W U = due R i := by
  let j := pos R W
  have v : j ≤ (keys R).length := cursor_le_length _ _
  have le : j + U.length ≤ (keys R).length := by
    have b := pre.length_le
    rw [bill,List.length_map,rest,List.length_drop] at b
    rw [keys_length] at v ⊢
    change U.length ≤ R.length-j at b;omega
  have lt : j < (keys R).length := by omega
  have old := cursor_spec (keys R) W n
  have ret := reset_nu (keys R) W lt n old.1 (old.2 lt) l le
  have e := congrArg keys (List.prefix_iff_eq_take.mp pre)
  rw [keys_bill,show (bill p U).length = U.length from List.length_map _] at e
  change U = keys ((R.drop j).take U.length) at e
  simp only [keys,List.map_take,List.map_drop] at e
  have ne := bill_sorted (R := rest R W) (by rw [rest,tokens_drop];exact sorted.drop) pre
  rw [Guard.nu_reduce,OY.reduce_append n] at ret
  refine ⟨j+(U.length-1),?_,?_⟩
  · obtain ⟨T,t⟩ := pre
    rw [PhysBT.parent,← List.getElem?_drop]
    change ((rest R W)[U.length-1]?).map Prod.fst = _
    rw [← t];exact bill_at _ _ _ (by omega)
  · rw [due,show j+(U.length-1)+1 = j+U.length by omega,← ret,← Guard.nu_reduce]
    change U = ((keys R).drop j).take U.length at e
    rw [← e,nu_of_noninc ne]

theorem sender_reprice (le : tokens (bill p V) ≤ tokens (rest R W)) (n : Noninc W)
    (head : g R W = some p) (sorted : Noninc (tokens R)) (nv : V ≠ []) :
    ∃ i, PhysBT.parent R i = some p ∧ OY.credit W V ≤ due R i := by
  have limit (x : ℕ × Key) (m : x ∈ rest R W) : x.1 ≤ p := by
    have s : Noninc (tokens (rest R W)) := by rw [rest,tokens_drop];exact sorted.drop
    rw [g] at head
    obtain ⟨y,k,rfl⟩ := Option.map_eq_some_iff.mp head
    obtain ⟨T,u⟩ := List.head?_eq_some_iff.mp k
    rw [u,tokens_cons] at s
    rw [u] at m
    rcases List.mem_cons.mp m with rfl|l
    · exact le_rfl
    have b : toLex x ≤ toLex y := (List.pairwise_cons.mp s).1 _ (List.mem_map.mpr ⟨_,l,rfl⟩)
    exact (Prod.Lex.le_iff.mp b).elim le_of_lt (fun t => t.1.le)
  obtain ⟨U,pre,z⟩ := bill_compare le limit
  have a : 0 < U.length := List.length_pos_iff.mpr (fun eq => nv (le_antisymm (z.trans_eq eq) (nil_le_list _)))
  obtain ⟨i,t,e⟩ := sender_band n sorted a pre
  exact ⟨i,t,((OY.credit_strict W).monotone z).trans_eq e⟩

end R5Z.Phys

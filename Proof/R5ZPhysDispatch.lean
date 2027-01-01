import R5ZPhysSource

/-! 对任意询问，末笔改低只能删去发送。其余实际发送仍然指向原父。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan R5Z.BT R5Z.PhysBT
variable {r t : Row Key} {p i j : ℕ} {Q U V : List Key}

def reaches (Q U : List Key) := if two < Q then Q ≤ U else Q < U

theorem reaches_up (h : reaches Q U) (l : U ≤ V) : reaches Q V := by
  unfold reaches at *
  split at h
  · rw [if_pos ‹two < Q›]; exact h.trans l
  · rw [if_neg ‹¬ two < Q›]; exact h.trans_le l

def index (r : Row Key) (Q : List Key) : ℕ :=
  if two < Q ∧ hit r Q then pos r Q - 1 else pos r Q

theorem index_eq (r : Row Key) (Q : List Key) :
    PhysBT.send r Q = PhysBT.parent r (index r Q) := by
  rw [PhysBT.send,index,f,g,rest,List.head?_drop]
  split_ifs <;> first | rfl | grind

theorem index_before (r : Row Key) (n : Noninc Q) :
    ¬ reaches Q (cutQuery (keys r) (index r Q)) := by
  rw [reaches,index]
  have le := (cursor_spec (keys r) _ n).1
  split
  · rename_i high
    by_cases he : hit r Q
    · rw [if_pos ⟨high,he⟩,not_le]
      have ne : pos r Q ≠ 0 := fun e => by
        rw [hit,e] at he;exact List.not_lt_nil _ (he.symm ▸ high)
      exact (cutQuery_strictMono (by omega : pos r Q-1 < pos r Q)
        (cursor_le_length _ _)).trans_eq he
    rw [if_neg (fun h => he h.2)]
    exact (lt_of_le_of_ne le he).not_ge
  · rename_i lo
    rw [if_neg (fun h => lo h.1)]
    exact le.not_gt

theorem index_after (n : Noninc Q) (l : index r Q < r.length) :
    reaches Q (due r (index r Q)) := by
  rw [reaches,due,index]
  rw [index,← keys_length] at l
  split at l
  · rename_i h
    rw [if_pos h,if_pos h.1]
    exact Eq.ge h.2 |>.trans (cutQuery_mono _ (show pos r Q ≤ pos r Q-1+1 by omega))
  · rename_i h
    rw [if_neg h]
    have lt := (cursor_spec _ _ n).2 l
    split
    · exact lt.le
    exact lt

theorem index_range (n : Noninc Q) (l : i < r.length) (a : ¬ reaches Q (cutQuery (keys r) i))
    (b : reaches Q (due r i)) : index r Q = i := by
  rcases lt_trichotomy (index r Q) i with lt|e|lt
  · exact (a (reaches_up (index_after n (lt.trans l)) (cutQuery_mono _ lt))).elim
  · exact e
  · exact (index_before r n (reaches_up b (cutQuery_mono _ lt))).elim

theorem floor_less (p d : ℕ) : floorFee d p < pureFee (d+1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [floorFee,pureFee,List.replicate_succ,List.replicate_succ,List.cons_append]
    change Tree.cmpCols _ _ _ = .lt
    rw [Tree.cmpCols,Tree.cmpCol_self]; exact ih

theorem floor_below (p : ℕ) (a : ℕ × Key) : (floorLast p a).2 ≤ a.2 := by
  rw [floorLast]
  split
  · rename_i h
    obtain ⟨ne,eq⟩ := of_decide_eq_true h
    generalize u : degree a.2 = d at eq ⊢
    cases d with
    | zero => exact (ne eq).elim
    | succ d => exact (floor_less p d).le.trans_eq eq.symm
  exact le_rfl

theorem dispatch_back (n : Noninc Q) (lt : i < t.length) (lb : t.length = r.length)
    (eq : t.take i = r.take i) (par : t[i].1 = (r[i]'(lb ▸ lt)).1)
    (cost : t[i].2 ≤ (r[i]'(lb ▸ lt)).2) (at_i : index t Q = i) :
    PhysBT.send t Q = PhysBT.send r Q := by
  have old : i < r.length := lb ▸ lt
  have before : cutQuery (keys t) i = cutQuery (keys r) i := by
    rw [cutQuery,cutQuery,keys,keys,← List.map_take,eq,List.map_take]
  have a := index_before t n
  have b := index_after (r := t) n (at_i.symm ▸ lt)
  rw [at_i,before] at a
  rw [at_i] at b
  have low : due t i ≤ due r i := by
    unfold due cutQuery keys
    rw [← List.map_take,← List.map_take,← List.take_append_getElem lt,
      ← List.take_append_getElem old,eq,List.map_append,List.map_append,
      List.map_singleton,List.map_singleton]
    rcases cost.eq_or_lt with e|k
    · rw [e]
    apply le_of_lt
    rw [← nu_append_nu]
    apply nu_append_lt (nu_noninc _) _ k
    rw [nu_append_singleton];exact lt_nuStep (nu_noninc _) _
  rw [index_eq,index_eq,at_i,index_range n old a (reaches_up b low),PhysBT.parent,PhysBT.parent,
    List.getElem?_eq_getElem lt,List.getElem?_eq_getElem old,Option.map_some,Option.map_some,par]

theorem short_back (n : Noninc Q) (a : PhysBT.send (shortRest p r) Q = some j) :
    PhysBT.send r Q = some j := by
  let i := index (shortRest p r) Q
  have m := a
  rw [index_eq,PhysBT.parent] at m
  obtain ⟨_,g,_⟩ := Option.map_eq_some_iff.mp m
  have len : i < (shortRest p r).length := (List.getElem?_eq_some_iff.mp g).1
  have lt : i < r.length := by rwa [short_length] at len
  refine Eq.trans (dispatch_back n len (short_length p r) ?_ ?_ ?_ (rfl : index _ Q = i)).symm a
  · rw [shortRest,List.take_modify]
    apply List.modify_eq_self
    rw [List.length_take]; omega
  · simp only [shortRest,List.getElem_modify]
    split
    · rw [floorLast];split <;> rfl
    rfl
  · simp only [shortRest,List.getElem_modify]
    split
    · exact floor_below _ _
    exact le_rfl

theorem append_short (p : ℕ) (a r : Row Key) (ne : r ≠ []) :
    shortRest p (a ++ r) = a ++ shortRest p r := by
  have ht := List.length_pos_iff.mpr ne
  rw [shortRest,shortRest,List.length_append,show a.length + r.length-1 = a.length+(r.length-1) by omega]
  induction a with
  | nil => simp
  | cons u a ih =>
    rw [List.length_cons,Nat.succ_add,List.cons_append,List.modify_cons,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,ih];rfl

/-- 两种询问统一。最低回复确有发送时，要么直接给前一号，要么前一号本来就发给同一父。 -/
theorem next_back {c u : Column} (step : nextMin p c = some u) (n : Noninc Q)
    (paid : PhysBT.send (priceRow (p+1) u) Q = some j) :
    j = p ∨ PhysBT.send (priceRow p c) Q = some j := by
  simp only [nextMin] at step
  cases h : mark (priceRow p c) with
  | none => rw [h] at step; contradiction
  | some i =>
    simp only [h] at step
    split at step
    · contradiction
    · rename_i ne
      cases step
      rw [min_relative p c h,minRow,← append_short _ _ _ (mt List.isEmpty_iff.mpr ne)] at paid
      have z := short_back n paid
      let s := due (priceRow p c) i
      have hs : Noninc s := cutQuery_noninc _ _
      change PhysBT.send (reply p (priceRow p c) s) Q = some j at z
      rw [PhysBT.send] at z ⊢
      split at z
      · rename_i high
        have nq : Q ≠ [] := fun e => List.not_lt_nil _ (e ▸ high)
        rw [if_pos high]
        rw [f_reply _ _ hs n nq] at z
        split at z
        · exact .inl (Option.some.inj z).symm
        exact .inr z
      · rename_i lo
        rw [if_neg lo]
        rw [g_reply _ _ hs n] at z
        split at z
        · exact .inl (Option.some.inj z).symm
        exact .inr z

end R5Z.Phys

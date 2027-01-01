import R5ZSupportBTSize

/-! 根材料中的原始栈间隙。截在附高内部也不会重新引入早已离栈的号。 -/
set_option maxHeartbeats 1700000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope
open R4Validity (enc col cell)
variable {F G E d : Forest} {m : Mark} {bs cs : List Column} {c : Column} {x y : Cut}
  {n i j k z p : ℕ} {A : ℕ → Prop} {f g : ℕ → ℕ}

theorem scope_split (ok : OK A k j (enc F)) (r : F.cols = bs ++ c :: cs) :
    ∃ B, CheckCol B k (j+bs.length+1) (col c) ∧
      OK (nextA B (j+bs.length+1) (headP (col c))) k (j+bs.length+1) (enc (.node cs)) := by
  have d : enc F = (enc (.node bs)).append (enc (.node (c :: cs))) := by
    apply cols_inj
    rw [R4Validity.columns,r,List.map_append,TBMS.Native.Expr.columns_append,
      R4Validity.columns,R4Validity.columns];rfl
  rw [d,ok_app] at ok
  have t := ok.2
  rw [R4Validity.columns,Tree.cols,List.length_map,R4Validity.enc_node (c :: cs),List.map_cons,ok_cons] at t
  rw [R4Validity.enc_node];exact ⟨_,t⟩

theorem scope_rest (ok : OK A k j (enc F)) (a : m ∈ visits n F) :
    ∃ B t, OK B t (j + m.before.length + 1) (enc m.rest) := by
  induction n generalizing F m A k j with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨bs,c,cs,b,h⟩ := visit_iff.mp a
    obtain ⟨B,u,t⟩ := scope_split ok b
    rcases h with ⟨es,p,G,r,v,y,w,rfl⟩|⟨_,rfl⟩
    · have e : (p,G) ∈ c := by rw [y];simp
      have l := u.2 (cell (p,G)) (by rw [R4Validity.entries];exact List.mem_map_of_mem e)
      obtain ⟨C,k',z⟩ := ih l.2.2.2.2 w
      refine ⟨C,k',?_⟩
      simp only [Mark.extend,List.length_append,List.length_map,List.length_singleton]
      rw [show j+(bs.length+1+v.before.length)+1 = j+bs.length+1+v.before.length+1 by omega];exact z
    exact ⟨_,k,by simp only [List.length_map];exact t⟩

private theorem agree_col (ok : CheckCol A k j (col c))
    (valid : ∀ p, A (p+1) → p+1 ≤ headP (col c) → f p = g p)
    (ih : ∀ e ∈ c, OK (nextA A j (headP (col c))) j j (enc e.2) →
      Tree.map f e.2 = Tree.map g e.2) : Tree.mapCol f c = Tree.mapCol g c := by
  rw [treeMapCol_eq_map,treeMapCol_eq_map]
  apply List.map_congr_left
  intro e m
  obtain ⟨_,_,b,t,d⟩ := ok.2 (cell e) (by rw [R4Validity.entries];exact List.mem_map_of_mem m)
  exact Prod.ext (valid e.1 t b) (ih e m d)

private theorem agree (ok : OK A k j (enc F)) (l : i ≤ j)
    (fix : ∀ p, i ≤ p ∨ p ≤ z → f p = g p) (valid : ∀ p, A (p+1) → i ≤ p ∨ p ≤ z) :
    F.map f = F.map g := by
  induction F using (measure (fun b : Forest => sizeOf b)).wf.induction generalizing A k j with
  | h F ih =>
    obtain ⟨cs⟩ := F
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [R4Validity.enc_node,List.map_cons,ok_cons] at ok
      have v : ∀ p, nextA A (j+1) (headP (col c)) (p+1) → i ≤ p ∨ p ≤ z := by
        intro p y;exact y.elim (fun h => .inl (by omega)) (fun h => valid _ h.2)
      have a : Tree.mapCol f c = Tree.mapCol g c := by
        apply agree_col ok.1 (fun p h _ => fix p (valid p h))
        intro e m d
        apply ih e.2 _ d (by omega) v
        have y := List.sizeOf_lt_of_mem m
        change sizeOf e.2 < sizeOf (Tree.node (c :: cs))
        cases e;simp at y ⊢;omega
      have r := ih (.node cs) (by change sizeOf (Tree.node cs) < sizeOf (Tree.node (c :: cs));simp)
        (show OK _ k _ (enc (.node cs)) from by rw [R4Validity.enc_node];exact ok.2) (by omega) v
      rw [Tree.map,Tree.map,Tree.node.injEq] at r
      rw [Tree.map,Tree.map,Tree.mapCols,Tree.mapCols,a,r]

theorem scope_agree (ok : OK A k j (enc F)) (r : F.cols = bs ++ c :: cs)
    (b : headP (col c) ≤ z+1) (fix : ∀ p, j+bs.length ≤ p ∨ p ≤ z → f p = g p) :
    Tree.map f (.node (c::cs)) = Tree.map g (.node (c::cs)) := by
  obtain ⟨B,w,t⟩ := scope_split ok r
  have v : ∀ p, nextA B (j+bs.length+1) (headP (col c)) (p+1) →
      j+bs.length ≤ p ∨ p ≤ z := by
    intro p y;exact y.elim (fun h => .inl (by omega)) (fun h => .inr (by have := h.1;omega))
  have a := agree_col w (f:=f) (g:=g) (fun p _ h => fix p (.inr (by omega)))
    (fun _ _ d => agree d (by omega) fix v)
  have u := agree t (by omega) fix v
  rw [Tree.map,Tree.map,Tree.node.injEq] at u
  rw [Tree.map,Tree.map,Tree.mapCols,Tree.mapCols,a,u]

theorem sp_map (f : ℕ → ℕ) (F : Forest) (n : ℕ) :
    (safePrefix F n).map f = safePrefix (F.map f) n := by
  have e (X : Forest) : gword (safePrefix X n) = (gword X).take n := by
    rw [gword_eq_map_word,word_safePrefix,List.map_take,← gword_eq_map_word]
  apply gword_injective
  rw [gword_map,e,e,gword_map,List.map_take]

theorem sp_drop (F : Forest) (n i : ℕ) :
    ∃ k, tailAt (safePrefix F n) i = safePrefix (tailAt F i) k := by
  obtain ⟨cs⟩ := F
  change ∃ k, Tree.node ((spCols n cs).1.drop i) = safePrefix (.node (cs.drop i)) k
  induction i generalizing n cs with
  | zero => exact ⟨n,rfl⟩
  | succ i ih =>
    cases cs with
    | nil => exact ⟨0,rfl⟩
    | cons c cs =>
      rw [spCols];split
      · rw [List.drop_succ_cons];exact ⟨0,by cases cs.drop i <;> rfl⟩
      rw [List.drop_succ_cons];exact ih _ _

def Gap (F : Forest) := ∀ i, ChildAt F i →
    shift 1 (i-1) ((tailAt F i).map (down i)) = tailAt F i

theorem material_gap (ok : OK A k (z+1) (enc F)) : Gap (material z F) := by
  rintro i ⟨c,e,v,w,rfl⟩
  let n := spanBefore z (gword F)
  let S := safePrefix F n
  let l := fun p => p-z
  cases i with
  | zero => simp [material,rooted,Tree.cols] at e
  | succ i =>
    change (S.map l).cols[i]? = some ((0,v) :: w) at e
    have eq (Y : Forest) : (Y.map l).cols = Y.cols.map (Tree.mapCol l) := by
      cases Y;rw [Tree.map,Tree.cols,treeMapCols_eq_map];rfl
    rw [eq,List.getElem?_map] at e
    obtain ⟨d,h,y⟩ := Option.map_eq_some_iff.mp e
    have a : (safePrefix F n).colAt (outer i) = some d := h
    obtain ⟨b,u,_,_,q⟩ := colAt_safePrefix a
    have bb : F.cols[i]? = some b := u
    obtain ⟨w,g⟩ := List.getElem?_eq_some_iff.mp bb
    have p : headP (col b) ≤ z+1 := by
      cases d with
      | nil => contradiction
      | cons d ds =>
        obtain ⟨p,H⟩ := d
        obtain ⟨_,_,m,_⟩ := q 0 p H rfl
        have t : p-z = 0 := congrArg Prod.fst (List.cons.inj y).1
        obtain ⟨ds,g⟩ := List.head?_eq_some_iff.mp (show b.head? = _ by rw [List.head?_eq_getElem?];exact m)
        rw [g,headP,R4Validity.entries];change p+1 ≤ z+1;omega
    let f := shiftVal 1 (i.succ-1) ∘ down i.succ ∘ l
    have r : F.cols = F.cols.take i ++ b :: F.cols.drop (i+1) := by
      rw [← g,← List.drop_eq_getElem_cons w,List.take_append_drop]
    have t := scope_agree (f:=f) (g:=l) ok r p (by
      intro p h;rw [List.length_take,min_eq_left w.le] at h
      simp only [f,Function.comp_apply,down,l,shiftVal];split_ifs <;> omega)
    have t' : (tailAt F i).map f = (tailAt F i).map l := by
      rw [tailAt,List.drop_eq_getElem_cons w,g];exact t
    have a' : tailAt (material z F) i.succ = (tailAt S i).map l := by
      change Tree.node (([] :: (S.map l).cols).drop (i+1)) = _
      rw [List.drop_succ_cons,eq,← List.map_drop,tailAt,Tree.map,treeMapCols_eq_map]
    obtain ⟨k,j⟩ := sp_drop F n i
    rw [a',shift,treeMap_map,treeMap_map]
    change Tree.map f (tailAt (safePrefix F n) i) = Tree.map l (tailAt (safePrefix F n) i)
    rw [j,sp_map,sp_map,t']

theorem material_shift (n b : ℕ) (h : 1 ≤ n) (F : Forest) :
    material n F = material (n+b) (shift 1 b F) := by
  have t (G : Forest) : removeBase n F ≤ G ↔ removeBase (n+b) (shift 1 b F) ≤ G := by
    have z := gap_comp (x:=0) (u:=1) (z:=n) b (by decide) h G
    rw [Nat.sub_zero,Nat.sub_zero] at z
    rw [remove_le,remove_le,← z,← not_lt,← not_lt (a:=shift 1 b _),shift_lt_shift]
  exact congrArg rooted (le_antisymm ((t _).mpr le_rfl) ((t _).mp le_rfl))

def Start (G : Forest) := G.cols.head? = some [] ∧ segment 1 G.cols.tail = []

theorem material_start (ok : OK A k (z+1) (enc F)) : Start (material z F) := by
  let n := spanBefore z (gword F)
  let S := safePrefix F n
  let l := fun p => p-z
  refine ⟨rfl,?_⟩
  change segment 1 (S.map l).cols = []
  have eq (Y : Forest) : (Y.map l).cols = Y.cols.map (Tree.mapCol l) := by
    cases Y;rw [Tree.map,Tree.cols,treeMapCols_eq_map];rfl
  rw [eq]
  cases e : S.cols with
  | nil => rfl
  | cons a ds =>
    cases a with
    | nil => rfl
    | cons v t =>
      obtain ⟨p,H⟩ := v
      have a : S.colAt (outer 0) = some ((p,H)::t) := by rw [outer,Tree.colAt,Tree.forestAt,Option.bind_some,e];rfl
      obtain ⟨b,u,_,_,q⟩ := colAt_safePrefix a
      obtain ⟨_,_,m,_⟩ := q 0 p H rfl
      have bb : F.cols[0]? = some b := u
      obtain ⟨cs,r⟩ := List.head?_eq_some_iff.mp (show F.cols.head? = some b by rw [List.head?_eq_getElem?];exact bb)
      obtain ⟨_,g,_⟩ := scope_split (bs:=[]) (c:=b) (cs:=cs) ok r
      have v := (g.2 _ (by rw [R4Validity.entries];exact List.mem_map_of_mem (List.mem_of_getElem? m))).2.1
      change p+1 < z+1+0+1 at v
      rw [List.map_cons,segment,List.takeWhile_cons,if_neg]
      exact fun h => (by have : 1 ≤ p-z := of_decide_eq_true h;omega)

theorem best_shape (h : Admission x y d) : Gap (best d) ∧ Start (best d) := by
  rcases best_cases d with r|⟨m,a,_,r⟩
  · rw [r];refine ⟨?_,rfl,rfl⟩;rintro i ⟨c,e,v,w,rfl⟩;cases i <;> simp [rootBT,Tree.cols] at e
  let b := x.val.val.cols.length-1
  have v := move_visit (shiftVal 1 b) a
  have w : y.val.val.cols = x.val.val.cols ++ (d.map (shiftVal 1 b)).cols := by rw [h.2.2];rfl
  have s := visit_prepend w v
  obtain ⟨B,t,k⟩ := scope_rest (F:=y.val.val) (generated_ok (R5PointAnchor.gen y)) s
  change OK B t (0 + ((x.val.val.cols.map whole ++ m.before.map (move (shiftVal 1 b))).length)+1)
    (enc (shift 1 b m.rest)) at k
  have z := width_pos (R5Global.Ordinary.positive ((strong_raw _).mp h.1).1)
  rw [Nat.zero_add,List.length_append,List.length_map,List.length_map,
    show x.val.val.cols.length+m.before.length = m.before.length+1+b by unfold b;omega] at k
  rw [r,Mark.value,material_shift _ b (by omega)]
  exact ⟨material_gap k,material_start k⟩

theorem best_gap (h : Admission x y d) : Gap (best d) := (best_shape h).1
end R5ZSupportBT

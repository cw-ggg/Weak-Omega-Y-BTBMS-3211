import R5ZBTFirstValid
set_option maxHeartbeats 1700000
namespace R5ZBTFirst
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {r p q i j k n : ℕ} {F G E T B d : Forest} {a b : Column} {c o : ColAddr}
  {cs ds : List Column} {x y : Cut}

theorem step_le {α : Type} [LinearOrder α] {l : List α} {x y : α} (t : Noninc l) (e : x ≤ y) :
    nuStep l x ≤ nuStep l y := by
  rw [nuStep_eq_takeWhile t,nuStep_eq_takeWhile t]
  clear t
  induction l with
  | nil => exact cons_more e
  | cons a l ih =>
    rw [List.takeWhile_cons,List.takeWhile_cons]
    by_cases h : y ≤ a
    · rw [if_pos (decide_eq_true (e.trans h)),if_pos (decide_eq_true h)];exact List.cons_le_cons _ ih
    rw [if_neg (mt of_decide_eq_true h)]
    split
    · exact le_of_lt (List.Lex.rel (lt_of_not_ge h))
    exact cons_more e

theorem cursor_keep {α : Type} [LinearOrder α] {W l t : List α} (h : Noninc W) (len : l.length = t.length)
    (e : l.take (cursor l W) = t.take (cursor l W))
    (z : ∀ i, i = cursor l W → ∀ (b : i < l.length), l[i] ≤ t[i]'(by omega)) : cursor l W = cursor t W := by
  symm
  apply cursor_unique h ((cursor_le_length _ _).trans_eq len)
  · rw [cutQuery,← e];exact (cursor_spec _ _ h).1
  intro b
  have g := (cursor_spec l W h).2 (by omega)
  rw [cutQuery_succ (by omega)] at g
  rw [cutQuery_succ b]
  apply lt_of_lt_of_le g
  rw [show cutQuery t (cursor l W) = cutQuery l (cursor l W) by rw [cutQuery,cutQuery,e]]
  exact step_le (cutQuery_noninc _ _) (z _ rfl _)

abbrev kr (r : ℕ) := kappa 0 r 1

theorem pushed (r i : ℕ) (F : Forest) : kr r (relKey i (sub r F)) = relKey (i+r) (back r F) := by
  simpa only [one_mul,kr,back] using (relKey_shift 0 r 1 i (by omega) (sub r F)).symm

abbrev ks (i : ℕ) (a : Column) := keys (priceRow i a)
abbrev renew (r i : ℕ) (a : Column) := (ks i (Tree.mapCol (·-r) a)).map (kr r)

theorem front (h : Fresh r (LL (a.take k))) (i : ℕ) : (ks (i+r) a).take k = (renew r i a).take k := by
  simp only [renew,ks,keys,priceRow,treeMapCol_eq_map,List.map_map,Function.comp_def,← List.map_take]
  apply List.map_congr_left
  rintro ⟨p,F⟩ m
  exact (congrArg (relKey (i+r)) (back_fix (clean_slot h m).2).symm).trans (pushed r i F).symm

theorem keep {W : List Key} (h : Final r (LC a)) (l : Noninc W)
    (f : Fresh r (LL (a.take (cursor (ks (i+r) a) W)))) :
    cursor (ks (i+r) a) W = cursor (renew r i a) W := by
  have len : (ks (i+r) a).length = (renew r i a).length := by simp [renew,ks,keys,priceRow,treeMapCol_eq_map]
  apply cursor_keep l len (front f i)
  intro j _ b
  have t : j < a.length := by simpa [ks,priceRow,keys] using b
  obtain ⟨p,F,e⟩ : ∃ p F, a[j] = (p,F) := ⟨_,_,rfl⟩
  have q := h.height (e ▸ List.getElem_mem t : (p,F) ∈ a)
  simp only [ks,renew,priceRow,keys,treeMapCol_eq_map,List.getElem_map,e]
  change relKey (i+r) F ≤ kr r (relKey i (sub r F))
  rw [pushed,← not_lt,relKey_lt_iff,not_lt];exact q.le

theorem owner (m : c ∈ T.colAddrs) (s : c.OnStack o) (z : follow T o = []) :
    ∃ i p F, o.container c = some ⟨o,i⟩ ∧ (R5Z.Phys.raw T o)[i]? = some (p,F) ∧ F ≠ Tree.empty := by
  have l := List.drop_eq_nil_iff.mp z
  obtain ⟨a,e⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  rw [Tree.colAt] at e
  obtain ⟨G,b,d⟩ := Option.bind_eq_some_iff.mp e
  rcases s with ⟨k,i,j,t,h,v⟩|⟨h,v⟩
  · have π : c.path = o.path ++ (i,j) :: c.path.drop (k+1) := by
      obtain ⟨u,e⟩ := List.getElem?_eq_some_iff.mp t
      rw [h,← e,← List.drop_eq_getElem_cons u,List.take_append_drop]
    rw [π,Tree.forestAt_append] at b
    obtain ⟨F,q,g⟩ := Option.bind_eq_some_iff.mp b
    rw [ker_forestAt_cons] at g
    obtain ⟨⟨p,H⟩,x,y⟩ := Option.bind_eq_some_iff.mp g
    obtain ⟨w,m',gg⟩ := Option.bind_eq_some_iff.mp x
    have n := (List.getElem?_eq_some_iff.mp m').1
    rw [q,Option.getD_some] at l
    obtain rfl : i = o.col := by omega
    refine ⟨j,p,H,(ColAddr.container_spec _ _ _).mpr ⟨rfl,⟨c.path.drop (k+1),?_⟩⟩,?_,?_⟩
    · rw [EntryAddr.heightPath,List.append_assoc];exact π.symm
    · rw [R5Z.Phys.raw,Tree.colAt,q,Option.bind_some,m'];exact gg
    intro eq;subst H
    change Tree.forestAt Tree.empty (c.path.drop (k+1)) = some G at y
    have u : Tree.empty.colAt (α:=ℕ) ⟨c.path.drop (k+1),c.col⟩ = some a := by rw [Tree.colAt,y];exact d
    rw [spx_colAt_empty] at u;contradiction
  rw [h,b,Option.getD_some] at l
  have t := (List.getElem?_eq_some_iff.mp d).1;omega
end R5ZBTFirst

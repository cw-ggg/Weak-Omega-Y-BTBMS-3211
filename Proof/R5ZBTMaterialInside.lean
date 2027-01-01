import R5ZBTMaterialWall

/-! 对片内各层证明去掉挂点后所有父号均不早于片首。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {r i j k p q : ℕ} {E F : Forest} {c o : ColAddr} {a : Column} {f : ℕ → ℕ}
    {π : List (ℕ × ℕ)} {cs ds : List Column}

abbrev atCol (π : List (ℕ × ℕ)) (i : ℕ) : ColAddr := ⟨π,i⟩

theorem same_resolve (π : List (ℕ × ℕ)) (h : i < j) :
    (atCol π j).resolve 0 ((atCol π i).num 0) = some (atCol π i) :=
  (ColAddr.resolve_spec _ _ _ _).mpr ⟨.inr ⟨rfl,h⟩,rfl⟩

theorem address (e : E.forestAt π = some F) (k : F.cols = ds ++ a :: cs) :
    E.colAt (atCol π ds.length) = some a := by simp [Tree.colAt,e,k]

theorem Wall.succ (h : Wall E r (atCol π i)) (v : (∃ p, E.colAt (atCol π i) = some (bare p)) ∨
    (∀ p ∈ parents E (atCol π i), r ≤ p)) : Wall E r (atCol π (i+1)) :=
  h.next v (by simp [ColAddr.num,Nat.add_assoc]) (same_resolve _ (Nat.lt_succ_self _))

theorem Wall.inner (h : Wall E r c) (v : ∀ p ∈ parents E c, r ≤ p) (i : ℕ) :
    Wall E r (atCol (EntryAddr.mk c i).heightPath 0) :=
  h.next (.inr v) (by simp [ColAddr.num,EntryAddr.heightPath,Nat.add_assoc])
    (EntryAddr.resolve_host (e:=⟨c,i⟩) (List.prefix_refl _))

theorem Wall.fix {ts : List Column} (std : IsStd E) (fix : ∀ p, r ≤ p → f p = p)
    (h : Wall E r (atCol π ds.length)) (g : r ≤ (atCol π ds.length).num 0)
    (e : E.forestAt π = some F) (k : F.cols = ds ++ (cs ++ ts))
    (hi : ∀ a ∈ cs, stays r a = true) : Tree.map f (.node cs) = .node cs := by
  induction cs using (measure mass).wf.induction generalizing π ds F ts with
  | h cs ih =>
    cases cs with
    | nil => rfl
    | cons a cs =>
      rw [List.cons_append] at k
      have l := hi a (.head _)
      have y := address e k
      have t : ∀ p ∈ parents E (atCol π ds.length), r ≤ p := by
        cases a with
        | nil => contradiction
        | cons u v =>
          exact h.high std (p:=u.1) (by rw [parents,y];rfl) (of_decide_eq_true l)
      have colEq : Tree.mapCol f a = a := by
        rw [treeMapCol_eq_map];conv => rhs;rw [← List.map_id a]
        apply List.map_congr_left
        intro u m
        refine Prod.ext (fix _ (t u.1 (by rw [parents,y];exact List.mem_map_of_mem m))) ?_
        obtain ⟨j,b⟩ := List.mem_iff_getElem?.mp m
        let z : EntryAddr := ⟨atCol π ds.length,j⟩
        have ht : E.forestAt z.heightPath = some u.2 := by
          rw [EntryAddr.heightPath,Tree.forestAt_append]
          change (E.forestAt π).bind _ = _
          rw [e,Option.bind_some];simp [z,Tree.forestAt,k,b]
        have high : ∀ a ∈ u.2.cols, stays r a = true := by
          intro d m
          obtain ⟨i,n⟩ := List.mem_iff_getElem?.mp m
          obtain ⟨q,H,ts,rfl,v⟩ := condI_col_D7 (std_inL std).2.1 (e:=z) (j:=i)
            (col:=d) (by rw [Tree.colAt,ht];exact n)
          exact decide_eq_true (g.trans v)
        have len : r ≤ (atCol z.heightPath 0).num 0 := by
          simp [z,ColAddr.num,EntryAddr.heightPath] at g ⊢;omega
        have sub := ih _ (inner_lt m cs) (ds:=[]) (h.inner t j) len ht (ts:=[]) (by simp) high
        change Tree.map f u.2 = u.2
        generalize u.2 = U at sub ⊢;cases U;exact sub
      have next : F.cols = (ds ++ [a]) ++ (cs ++ ts) := by simp [k]
      have hn : Wall E r (atCol π (ds ++ [a]).length) := by
        rw [List.length_append,List.length_singleton];exact h.succ (.inr t)
      have len : r ≤ (atCol π (ds ++ [a]).length).num 0 := by
        simp [ColAddr.num] at g ⊢;omega
      have tailEq := ih cs (rest_lt a cs) hn len e next (List.forall_mem_cons.mp hi).2
      rw [Tree.map,Tree.node.injEq] at tailEq
      rw [Tree.map,Tree.mapCols,colEq,tailEq]

theorem Wall.zone (std : IsStd E) (fix : ∀ p, r ≤ p → f p = p)
    (h : Wall E r (atCol π ds.length)) (g : i < ds.length) (n : (atCol π i).num 0 = r)
    (v : E.colAt (atCol π i) = some (bare p))
    (e : E.forestAt π = some F) (k : F.cols = ds ++ cs) :
    Tree.map f (.node ((segment p cs).map (stripPort p))) = .node ((segment p cs).map (stripPort p)) := by
  induction cs generalizing ds with
  | nil => rfl
  | cons a cs ih =>
    rw [segment,List.takeWhile_cons];split
    case isFalse => rfl
    next l =>
      have y := address e k
      have vis := same_resolve π g
      rw [n] at vis
      have len := (ColAddr.resolve_lt vis).le
      have b : a = bare p ∨ stays r a = true := by
        cases a with
        | nil => contradiction
        | cons u t =>
          rcases lt_or_ge u.1 r with lt|ge
          · have a' : (parents E (atCol π ds.length))[0]? = some u.1 := by rw [parents,y];rfl
            have eq := equal_parent std v vis a' (of_decide_eq_true l) lt
            rw [eq] at a'
            exact .inl (Option.some.inj (y.symm.trans (bare_sibling std v vis a')))
          exact .inr (decide_eq_true ge)
      have cur : Tree.mapCol f (stripPort p a) = stripPort p a ∧
          ((∃ p, E.colAt (atCol π ds.length) = some (bare p)) ∨
            (∀ p ∈ parents E (atCol π ds.length), r ≤ p)) := by
        by_cases u : a = bare p
        · subst a;exact ⟨by simp [stripPort,bare,treeMapCol_eq_map],.inl ⟨_,y⟩⟩
        have t := b.resolve_left u
        have j := h.fix (cs:=[a]) (ts:=cs) std fix len e k (by simpa using t)
        rw [Tree.map,Tree.node.injEq,Tree.mapCols,List.cons.injEq] at j
        refine ⟨by unfold bare at u;rw [stripPort,if_neg u];exact j.1,.inr ?_⟩
        cases a with
        | nil => contradiction
        | cons pair v => exact h.high std (p:=pair.1) (by rw [parents,y];rfl) (of_decide_eq_true t)
      have z := ih (ds:=ds ++ [a]) (by rw [List.length_append,List.length_singleton];exact h.succ cur.2)
        (by simp;omega) (by simp [k])
      rw [Tree.map,Tree.node.injEq,segment] at z
      rw [List.map_cons,Tree.map,Tree.mapCols,cur.1,z]

theorem fix_after (std : IsStd E) (fix : ∀ p, c.num 0 ≤ p → f p = p)
    (v : E.colAt c = some (bare p)) :
    Tree.map f (.node ((segment p (after E c).cols).map (stripPort p))) =
      .node ((segment p (after E c).cols).map (stripPort p)) := by
  obtain ⟨π,i⟩ := c
  have l := v
  rw [Tree.colAt] at l
  obtain ⟨F,e,k⟩ := Option.bind_eq_some_iff.mp l
  have h : Wall E (atCol π i |>.num 0) (atCol π i) := by
    intro j o g a;exact (g.not_gt (ColAddr.resolve_lt a)).elim
  rw [after,follow,e,Option.getD_some,Tree.cols]
  have n := (List.getElem?_eq_some_iff.mp k).1
  have y : (F.cols.take (i+1)).length = i+1 := by rw [List.length_take,min_eq_left n]
  exact Wall.zone (ds:=F.cols.take (i+1)) std fix (by rw [y];exact h.succ (.inl ⟨_,v⟩))
    (by omega) rfl v e (List.take_append_drop _ _).symm
end R5ZBTMaterial

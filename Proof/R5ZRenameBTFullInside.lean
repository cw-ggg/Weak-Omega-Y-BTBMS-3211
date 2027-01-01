import R5ZRenameBTFullKeep
set_option maxHeartbeats 2000000
namespace R5ZRenameBTFull
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

variable {B : Forest} {W : List Key}

theorem follow_eq (f : R5ZBTMaterial.Frame E z p B) (l : InL B) (m : c ∈ B.colAddrs) :
    segment p (follow E (underCol z c)) = paintAll (z.num 0) p (follow B c) := by
  obtain ⟨a,t⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  by_cases e : c.path = []
  · obtain ⟨π,i⟩ := c;change π = [] at e;subst π
    have u : i < B.cols.length := (List.getElem?_eq_some_iff.mp (show B.cols[i]? = some a from t)).1
    have g := rest_segment f.2 (i:=i+1) (by rw [paintAll,List.length_map];exact u)
    rw [localSuffix,Tree.cols,List.drop_drop,paintAll,← List.map_drop] at g
    rw [follow,follow,underCol,Nat.add_assoc];exact g
  have eq : (underCol z c).col = c.col := by unfold underCol;split <;> simp_all
  have g : follow E (underCol z c) = paintAll (z.num 0) p (follow B c) := by
    rw [follow,follow,eq,f.deep t e]
    rw [Tree.colAt] at t
    obtain ⟨G,h,_⟩ := Option.bind_eq_some_iff.mp t
    rw [h,Option.map_some,Option.getD_some,Option.getD_some,shift,ker_map_cols,← List.map_drop]
    apply List.map_congr_left
    intro a j
    obtain ⟨i,g⟩ := List.mem_iff_getElem?.mp j
    rw [List.getElem?_drop] at g
    exact (paint_ne (inside_ne l.2.1 (c:=⟨c.path,c.col+1+i⟩) (by rw [Tree.colAt,h];exact g) e) _ _).symm
  rw [g,paint_segment f.1]

theorem raw_eq (f : R5ZBTMaterial.Frame E z p B) (l : InL B) (m : c ∈ B.colAddrs) :
    R5Z.Phys.raw E (underCol z c) = paint (z.num 0) p (R5Z.Phys.raw B c) := by
  obtain ⟨a,t⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  rw [R5Z.Phys.raw,R5Z.Phys.raw,f.col t,t,Option.getD_some,Option.getD_some]
  split
  · rfl
  next h => rw [paint_ne (inside_ne l.2.1 t h)]

theorem source_eq (f : R5ZBTMaterial.Frame E z p B) (l : InL B) (m : o ∈ B.colAddrs)
    (n : k ≤ (parents B c).length) :
    let W := query B c k
    (R5Z.Phys.raw E (underCol z o)).drop (pos (R5Z.Phys.row E (underCol z o)) (raisedQ (z.num 0) W)) =
      face (z.num 0) p k ((R5Z.Phys.raw B o).drop (pos (R5Z.Phys.row B o) W)) := by
  dsimp only
  rw [raw_eq f l m]
  by_cases h : k = 0
  · subst k;simp [query,cutQuery,nu,pos,cursor_nil_right,raisedQ,face]
  rw [face,if_neg h]
  by_cases g : R5Z.Phys.raw B o = []
  · have t := query_nonempty (Nat.pos_of_ne_zero h) n
    have y : raisedQ (z.num 0) (query B c k) ≠ [] := by simp [raisedQ,t]
    obtain ⟨a,W,e⟩ := List.exists_cons_of_ne_nil y
    have low : (Tree.empty : Key) ≤ a := by
      cases a with
      | node ds => cases ds with
        | nil => exact le_rfl
        | cons => exact le_of_lt (by rfl)
    rw [e,R5Z.Phys.row,raw_eq f l m,g,paint_nil,List.drop_nil]
    have b : pos (priceRow ((underCol z o).num 0) (bare p)) (a::W) = 1 := by
      change cursor [Tree.empty] (a::W) = 1
      rcases low.eq_or_lt with rfl|u <;> simp [cursor, *]
    rw [b];rfl
  rw [pos,f.row_keys g,raisedQ,raisedQ,cursor_map (kappa_strictMono _ _ _),paint_ne g];unfold raiseCol;rw [
    treeMapCol_eq_map,← List.map_drop,treeMapCol_eq_map];rfl

theorem down_path (f : R5ZBTMaterial.Frame E z p B) (l : CondV E) (m : c ∈ B.colAddrs)
    (t : GPath E (underCol z c) (raisedQ (z.num 0) W) (i+z.num 0) j) (h : z.num 0 ≤ j) :
    ∃ q, j = q+z.num 0 ∧ GPath B c W i q := by
  induction t with
  | refl => exact ⟨_,rfl,.refl⟩
  | tail _ e ih =>
    have lt := edge_lt l e
    obtain ⟨v,rfl,g⟩ := ih (h.trans lt.le)
    obtain ⟨u,a,b⟩ := (read_edge _ _ _ _ _).mp e
    have le := (ColAddr.resolve_lt a).trans_eq (num _ _)
    obtain ⟨o,r⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 c v).mpr ⟨by omega,by omega⟩)
    obtain rfl := Option.some.inj (a.symm.trans (resolve z r))
    have ne : R5Z.Phys.raw B o ≠ [] := by
      intro n
      have o' := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp r).1
      obtain ⟨d,w⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp o')
      rw [R5Z.Phys.raw,w,Option.getD_some] at n;subst d
      rw [read_g,Scan.parents,f.col w] at b
      split at b
      · have z' := List.mem_of_getElem? b
        have u' := List.mem_singleton.mp (show _ ∈ [p] from z')
        exact f.1.not_ge (u' ▸ h)
      simp [raiseCol,treeMapCol_eq_map] at b
    rw [f.response ne] at b
    obtain ⟨q,b',rfl⟩ := Option.map_eq_some_iff.mp b
    exact ⟨_,rfl,g.tail ((read_edge _ _ _ _ _).mpr ⟨_,r,b'⟩)⟩

end R5ZRenameBTFull

import R5ZBTMaterialTail

/-! 停止列与源列的余列。空查询与非空查询在填根处分别处理。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {p q i j k r : ℕ} {a : Column} {z c o : ColAddr} {B E F : Forest} {cs ds : List Column}

abbrev face (r p k : ℕ) (a : Column) := if k = 0 then paint r p a else raiseCol r a

theorem face_order (l : p < r) (k : ℕ) {a b : Column} (u : tokens a < tokens b) :
    tokens (face r p k a) < tokens (face r p k b) := by
  unfold face;split
  · exact paint_order l u
  exact raise_order _ u

theorem shift_face (l : p < r) (i j k : ℕ) (a : Column) :
    Tree.mapCol (shiftVal (i+r) j) (face r p k a) = face r p k (Tree.mapCol (shiftVal i j) a) := by
  unfold face;split
  · exact shift_paint l _ _ _
  exact shift_raise _ _ _ _

theorem reflect_le (l : p < r) {a b : Column} {es ts : List Column}
    (le : Tree.node (face r p k a :: es) < Tree.node (face r p k b :: ts))
    (x : segment p es = paintAll r p cs) (y : segment p ts = paintAll r p ds) :
    (Tree.node (a::cs) : Forest) ≤ .node (b::ds) := by
  rw [board_lt] at le;rw [board_le];apply le_of_not_gt
  intro h
  rcases List.cons_lt_cons_iff.mp h with t|⟨t,s⟩
  · exact (face_order l k t).not_ge ((List.cons_lt_cons_iff.mp le).elim le_of_lt (fun a => a.1.le))
  obtain rfl := tokens_inj t
  have v := ((List.cons_lt_cons_iff.mp le).resolve_left (lt_irrefl _)).2
  have u := segment_mono p (show board es ≤ board ts from v.le)
  rw [x,y] at u;exact u.not_gt (painted l s)

theorem dropped (r p k : ℕ) (a : Column) :
    (paint r p a).drop k = face r p k (a.drop k) := by
  cases k with
  | zero => rfl
  | succ k =>
    cases a with
    | nil => rw [paint_nil,bare,List.drop_succ_cons,List.drop_nil,List.drop_nil];rfl
    | cons e t => rw [paint_cons,List.drop_succ_cons,List.drop_succ_cons,face,if_neg (by omega),raiseCol,treeMapCol_eq_map,← List.map_drop,treeMapCol_eq_map]

theorem query_nonempty (h : 0 < k) (n : k ≤ (parents E c).length) : query E c k ≠ [] := by
  cases k with
  | zero => contradiction
  | succ k =>
    apply boundary_ne_nil
    simpa [keys,row,R5Z.Phys.raw,priceRow,parents] using n

theorem Frame.source (f : Frame E z p B) (l : InL E) (m : o ∈ B.colAddrs)
    (n : k ≤ (parents B c).length) :
    let W := query B c k
    (R5Z.Phys.raw E (underCol z o)).drop (pos (row E (underCol z o)) (raisedQ (z.num 0) W)) =
      face (z.num 0) p k ((R5Z.Phys.raw B o).drop (pos (row B o) W)) := by
  dsimp only
  rw [f.raw l m]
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
    rw [e,row,f.raw l m,g,paint_nil,List.drop_nil]
    have b : pos (priceRow ((underCol z o).num 0) (bare p)) (a::W) = 1 := by
      change cursor [Tree.empty] (a::W) = 1
      rcases low.eq_or_lt with rfl|u <;> simp [cursor, *]
    rw [b];rfl
  rw [pos,f.row_keys g,raisedQ,raisedQ,cursor_map (kappa_strictMono _ _ _),paint_ne g];unfold raiseCol;rw [
    treeMapCol_eq_map,← List.map_drop,treeMapCol_eq_map];rfl

theorem Frame.up (f : Frame E z p B) (l : InL E) (u : IsUpward B c k q) :
    IsUpward E (underCol z c) k (q+z.num 0) := by
  obtain ⟨m,n,h⟩ := isUpward_iff_parents_D7.mp u
  apply isUpward_iff_parents_D7.mpr
  refine ⟨f.mem m,?_⟩
  by_cases e : R5Z.Phys.raw B c = []
  · rw [parents,← R5Z.Phys.raw,e,List.map_nil,List.length_nil] at n
    obtain rfl := Nat.eq_zero_of_le_zero n
    rw [parents,← R5Z.Phys.raw,f.raw l m,e,paint_nil]
    exact ⟨Nat.zero_le _,fun _ g => (Option.some.inj g).symm.trans_lt (f.1.trans_le (Nat.le_add_left _ _))⟩
  rw [f.ps e,List.length_map,List.getElem?_map]
  refine ⟨n,?_⟩;intro i v
  obtain ⟨j,t,rfl⟩ := Option.map_eq_some_iff.mp v
  exact Nat.add_lt_add_right (h j t) _
end R5ZBTMaterial

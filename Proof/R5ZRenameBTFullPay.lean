import R5ZRenameBTFullInside
set_option maxHeartbeats 2000000
namespace R5ZRenameBTFull
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

variable {B : Forest}

theorem paint_lt (l : p < r) {a b : Column} {xs ys : List Column}
    (t : (Tree.node (a::cs) : Forest) < .node (b::ds))
    (x : segment p xs = paintAll r p cs) (y : segment p ys = paintAll r p ds) :
    (Tree.node (face r p k a :: xs) : Forest) < .node (face r p k b :: ys) := by
  rw [board_lt] at t ⊢
  rcases List.cons_lt_cons_iff.mp t with u|⟨u,h⟩
  · exact List.Lex.rel (face_order l k u)
  obtain rfl := tokens_inj u
  apply List.Lex.cons;change board xs < board ys;apply lt_of_not_ge;intro g
  have v := segment_mono p g
  rw [x,y] at v;exact v.not_gt (painted l h)

theorem inner_strict (f : R5ZBTMaterial.Frame E z p B) (std : IsStd B) (v : CondV E)
    (m : c ∈ B.colAddrs) (l : z.num 0 ≤ i) (n : k ≤ (parents B c).length)
    (up : IsUpward E (underCol z c) k i) (t : Along E (underCol z c) k i)
    (r : (underCol z c).resolve 0 i = some w) : Ticket E (underCol z c) w k i := by
  have b := std_inL std
  have lt := ColAddr.resolve_lt r;rw [num] at lt
  obtain ⟨s,y⟩ := f.target (by omega : 0 < c.num 0) n
  have path := to_along t y;rw [s] at path
  obtain ⟨q,rfl,j⟩ := down_path f v m path l
  obtain ⟨o,h⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 c q).mpr ⟨by omega,by omega⟩)
  obtain rfl := Option.some.inj (r.symm.trans (resolve z h))
  have u : IsUpward B c k q := by
    refine isUpward_iff_parents_D7.mpr ⟨m,n,?_⟩
    intro x g
    have ne : R5Z.Phys.raw B c ≠ [] := by intro e;rw [parents,← R5Z.Phys.raw,e] at g;simp at g
    exact Nat.lt_of_add_lt_add_right ((isUpward_iff_parents_D7.mp up).2.2 (x+z.num 0)
      (by rw [f.ps ne,List.getElem?_map,g];rfl))
  have level : InLevel c k q := by
    rintro rfl π a d e
    have h' : c = ⟨(⟨⟨π,a⟩,d⟩ : EntryAddr).heightPath,c.col⟩ := by rw [show (⟨⟨π,a⟩,d⟩ : EntryAddr).heightPath = c.path from e.symm]
    obtain ⟨C,eq⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
    rw [h'] at eq
    obtain ⟨x,H,rest,rfl,j⟩ := condI_col_D7 b.2.1 (e:=⟨⟨π,a⟩,d⟩) eq
    exact j.trans ((isUpward_iff_parents_D7.mp u).2.2 x (by rw [parents,h',eq];rfl)).le
  have mo := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp h).1
  have g := native_cut std u level (of_along rfl j) h
  rw [Ticket,cursorAt,suffix,suffix,raw_eq f b m,dropped,y,source_eq f b mo n,ker_shift_node,List.map_cons,
    num,Nat.add_sub_add_right,shift_face f.1]
  rw [suffix,suffix,ker_shift_node,List.map_cons] at g
  apply paint_lt f.1 g (follow_eq f b m)
  rw [shift_segment p _ _ (f.1.le.trans (Nat.le_add_left _ _)),follow_eq f b mo,paintAll,paintAll,
    List.map_map,List.map_map]
  apply List.map_congr_left;exact fun _ _ => shift_paint f.1 _ _ _

theorem boundary (f : R5ZBTMaterial.Frame E z p B) (m : c ∈ B.colAddrs) : Wall E (z.num 0) (underCol z c) := by
  intro i o l r
  have k := ColAddr.resolve_lt r;rw [num] at k
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨w,t⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 c j).mpr ⟨by omega,by omega⟩)
  obtain rfl := Option.some.inj (r.symm.trans (resolve z t))
  have v := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp t).1
  obtain ⟨a,eq⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp v)
  by_cases n : a = []
  · subst a;rw [f.col eq];split
    · exact .inl ⟨p,rfl⟩
    right;intro q h;rw [parents,f.col eq] at h;split at h <;> simp_all [raiseCol,treeMapCol_eq_map]
  right;intro q h
  rw [f.ps (by rw [R5Z.Phys.raw,eq];exact n)] at h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h;omega

theorem inner_cuts (f : R5ZBTMaterial.Frame E z p B) (std : IsStd B) (v : CondV E)
    (m : c ∈ B.colAddrs) (ne : R5Z.Phys.raw B c ≠ []) : Cuts E (underCol z c) := by
  intro w k i _ up t r
  obtain ⟨_,n,h⟩ := isUpward_iff_parents_D7.mp up
  rw [f.ps ne,List.length_map] at n
  apply inner_strict f std v m _ n up t r
  have lt : 0 < (parents B c).length := by rw [parents,← R5Z.Phys.raw,List.length_map];exact List.length_pos_of_ne_nil ne
  have slot (i) (l : i < (parents B c).length) :
      (parents E (underCol z c))[i]? = some ((parents B c)[i]+z.num 0) := by
    rw [f.ps ne,List.getElem?_map,List.getElem?_eq_getElem l];rfl
  cases k with
  | zero => exact (Nat.le_add_left _ _).trans (h _ (slot _ lt)).le
  | succ k =>
    have l : k < (actualKeys E (underCol z c)).length := by
      rw [show (actualKeys E (underCol z c)).length = (parents E (underCol z c)).length by simp [actualKeys,parents],
          f.ps ne,List.length_map];exact n
    apply (boundary f m).path (boundary_ne_nil l) (cutQuery_noninc _ _) _ t
    rw [cutStart,if_neg (by omega),Nat.add_sub_cancel,slot _ n,Option.getD_some];omega
end R5ZRenameBTFull

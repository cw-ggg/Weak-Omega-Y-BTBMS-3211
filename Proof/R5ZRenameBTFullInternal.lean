import R5ZRenameBTFullPay
set_option maxHeartbeats 2000000
namespace R5ZRenameBTFull
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

variable {B : Forest}

theorem inner_get (f : R5ZBTMaterial.Frame E z p B) (m : c ∈ B.colAddrs) (ne : R5Z.Phys.raw B c ≠ [])
    (e : E.entryAt ⟨underCol z c,i⟩ = some (q,X)) :
    ∃ a Y, B.entryAt ⟨c,i⟩ = some (a,Y) ∧ q = a+z.num 0 ∧ X = shift 0 (z.num 0) Y := by
  obtain ⟨C,h⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  rw [R5Z.Phys.raw,h,Option.getD_some] at ne
  rw [Tree.entryAt,f.real h ne,Option.bind_some,raiseCol,treeMapCol_eq_map,List.getElem?_map] at e
  obtain ⟨⟨a,Y⟩,s,r⟩ := Option.map_eq_some_iff.mp e
  exact ⟨a,Y,by rw [Tree.entryAt,h];exact s,(Prod.mk.inj r).1.symm,(Prod.mk.inj r).2.symm⟩

theorem internal (f : R5ZBTMaterial.Frame E z p B) (std : IsStd B) (m : c ∈ B.colAddrs)
    (ne : R5Z.Phys.raw B c ≠ []) : Rule E (underCol z c) := by
  have b := std_inL std
  refine ⟨?_,?_,?_,?_,?_,fun v => inner_cuts f std v m ne⟩
  · intro i q X e
    obtain ⟨_,_,r,rfl,_⟩ := inner_get f m ne e
    rw [num];exact Nat.add_lt_add_right ((condV_iff_lt _).mp b.1 _ (mem_entry r) _ _ r) _
  · intro i q X e C t
    obtain ⟨_,_,r,_,rfl⟩ := inner_get f m ne e
    rw [shift,ker_map_cols] at t
    obtain ⟨a,j,rfl⟩ := List.mem_map.mp t
    have h := in_height b r j
    rw [num]
    cases a with
    | nil => contradiction
    | cons x a => exact decide_eq_true (Nat.add_le_add_right (of_decide_eq_true h : c.num 0 ≤ x.1) (z.num 0))
  · intro i x y a d
    rw [raw_eq f b m,paint_ne ne,raiseCol,treeMapCol_eq_map,List.getElem?_map] at a d
    obtain ⟨x',r,rfl⟩ := Option.map_eq_some_iff.mp a
    obtain ⟨y',t,rfl⟩ := Option.map_eq_some_iff.mp d
    exact entryLe_shift_D3 0 (z.num 0) (x:=x') (y:=y') (b.2.2.1 _ m _ _ _ r t)
  · intro i q a
    rw [f.ps ne,List.getElem?_map] at a
    obtain ⟨j,t,rfl⟩ := Option.map_eq_some_iff.mp a
    obtain ⟨x,y⟩ := f.target ((Nat.zero_le _).trans_lt (parent_lt b.1 t)) (List.getElem?_eq_some_iff.mp t).1.le
    apply of_along y;rw [x];exact f.up_path (to_along (b.2.2.2.1 _ m _ _ t) rfl)
  intro i q X w j a Y e r h t
  obtain ⟨u,H,l,rfl,rfl⟩ := inner_get f m ne e
  have lt := ColAddr.resolve_lt r;rw [num] at lt
  obtain ⟨o,s⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 c u).mpr ⟨by omega,by omega⟩)
  obtain rfl := Option.some.inj (r.symm.trans (resolve z s))
  rw [container_underCol] at h
  obtain ⟨⟨o',j'⟩,k,w⟩ := Option.map_eq_some_iff.mp h
  obtain rfl : o' = o := container_col k
  obtain rfl : j' = j := congrArg EntryAddr.idx w
  have l' := container_idx_lt_F7 m k
  have mo := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp s).1
  have v : R5Z.Phys.raw B o' ≠ [] := by intro n;rw [actualKeys,← R5Z.Phys.raw,n] at l';simp at l'
  obtain ⟨_,_,d,rfl,rfl⟩ := inner_get f mo v t
  have g := kappa_strictMono 0 (z.num 0) 1 (in_return b l s k d)
  rw [← relKey_shift 0 (z.num 0) 1 _ (Nat.zero_le _),← relKey_shift 0 (z.num 0) 1 _ (Nat.zero_le _),one_mul] at g
  rw [num,num];exact g
end R5ZRenameBTFull

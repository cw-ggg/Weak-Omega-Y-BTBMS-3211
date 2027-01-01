import R5ZStableBTImage
import R5ZPhysActual

/-! 物理阶段原输入的首个路径位和真实可见栈。 -/
set_option maxHeartbeats 1700000
namespace R5ZStableBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaiseDescBT R5ZRaisedBT
open R5ZRenameBT (FiniteLeaves)
variable {d : Forest} {C : Column} {c : ColAddr}

/-- addPath 的首触在前两枚非空附高之一，或落在第三槽。此前均为根裸。 -/
def FirstPath (C : Column) : Prop :=
  ∃ k ≤ 2, ∃ H T, C = List.replicate k (0,Tree.empty) ++ (0,H)::T ∧ (k = 2 ∨ H ≠ Tree.empty)

theorem first_path (z : ∀ e ∈ C, e.1 = 0) (a : C ≠ []) (b : C ≠ lowRoot) (n : C ≠ doubleRoot) :
    FirstPath C := by
  obtain ⟨⟨p,X⟩,cs,rfl⟩ := List.exists_cons_of_ne_nil a
  obtain rfl : p = 0 := z _ (.head _)
  by_cases k : X = Tree.empty
  case neg => exact ⟨0,by decide,X,cs,rfl,.inr k⟩
  subst X
  cases cs with
  | nil => exact (b rfl).elim
  | cons y ds =>
    obtain ⟨q,Y⟩ := y
    obtain rfl : q = 0 := z _ (.tail _ (.head _))
    by_cases j : Y = Tree.empty
    case neg => exact ⟨1,by decide,Y,ds,rfl,.inr j⟩
    subst Y
    cases ds with
    | nil => exact (n rfl).elim
    | cons e ts =>
      obtain ⟨r,Z⟩ := e
      obtain rfl : r = 0 := z _ (.tail _ (.tail _ (.head _)))
      exact ⟨2,le_rfl,Z,ts,rfl,.inl rfl⟩

theorem decode_std (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d) :
    IsStd (decodeHead d) := by
  obtain ⟨x,g,_⟩ := entry u h f
  rw [g];exact x.val.property

theorem first_active (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d) :
    ∃ C, (decodeHead d).colAt (R5ZFan.outer 1) = some C ∧ (∀ e ∈ C, e.1 = 0) ∧ FirstPath C := by
  have s := decode_std u h f
  have k := stable_iff.mp h
  have r := (original_run u.1 k.2.2.2).2.1
  obtain ⟨C,cs,g⟩ := List.exists_cons_of_ne_nil (r.same.empty.not.mpr k.1)
  have m : C ∈ (decodeHead d).cols.tail := by rw [g];exact .head _
  have b := r.outer start_link ⟨0,rfl⟩ rfl (R5ZRaisedBT.outer u) C m
  have t : (decodeHead d).colAt (R5ZFan.outer 1) = some C := by
    change (decodeHead d).cols.tail[0]? = some C
    rw [g];rfl
  have z : ∀ e ∈ C, e.1 = 0 := by
    intro e l
    obtain ⟨i,a⟩ := List.mem_iff_getElem?.mp l
    have j : e.1 < (R5ZFan.outer 1).num 0 :=
      parent_lt (std_inL s).1 (k:=i) (by rw [parents,t,Option.getD_some,List.getElem?_map,a];rfl)
    change e.1 < 1 at j;omega
  exact ⟨C,t,z,first_path z b.1 b.2 (fun q => (decode_shape u k).2.1 (q ▸ List.mem_of_mem_tail m))⟩

theorem stack_input (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (a : (decodeHead d).colAt c = some C) :
    let E := decodeHead d
    StackAt E c (visible E c) ∧ R5Z.PhysBT.Sound (visible E c ++ [C]) ∧
      ∀ (n : ℕ) (g : Protect.Port), ∃! G, Protect.Protected g (visible E c ++ [C])
        (.node ((R5Z.Phys.body E c).cols.take n)) G := by
  have s := decode_std u h f
  have v := actual_stack ((Tree.mem_colAddrs_iff _ _).mpr (by rw [a];rfl))
  exact ⟨v,v.sound (std_inL s).1 a,fun n g =>
    Protect.native_protected g _ s c (List.take_subset n _)⟩

end R5ZStableBT

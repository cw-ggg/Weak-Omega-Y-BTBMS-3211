import R5ZBTMaterialMaximum

/-! 去掉首双裸后，任何深度的零号只能作两裸列的第二父。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

open R5ZBTAdmit R5ZPaste
variable {r p i n j k : ℕ} {a : Column} {E F d : Forest} {c o : ColAddr} {m : Mark}
    {x y : Cut} {bs cs ds : List Column}

def Good (a : Column) := High 1 a ∨ ∃ p, 1 ≤ p ∧ a = pair p

def Proper (F : Forest) := ∀ c a, F.colAt c = some a → Good a

theorem good_at (p : DoubleBlock d) (h : Admission x y d) (e : d.colAt c = some a) (n : 0 < c.num 0) :
    Good a := by
  let A := x.val.val
  have r := spot_resolve A (root_resolve n)
  rw [first_spot,Nat.add_zero] at r
  have v := positive h.1
  have t : (adjoin A d).colAt (spot A c) = some (Tree.mapCol (ren A) a) := by rw [spot_col,e];rfl
  have m := (Tree.mem_colAddrs_iff _ _).mpr (by rw [t];rfl)
  have s := installed_stripe h p
  rw [h.2.2] at s
  obtain ⟨j,y,k⟩ := s.high (std_inL (original h)) m r
  rcases earlier_all (original h) y k (fun _ _ l g => s.earlier (original h) m r l g) with z|⟨u,f,_⟩
  · left;intro b w
    have q := z (ren A b.1) (by rw [spot_parents];apply List.mem_map_of_mem;rw [parents,e];exact List.mem_map_of_mem w)
    by_contra! a'
    have eq : b.1 = 0 := by omega
    rw [eq,show ren A 0 = 0 from rfl] at q;exact (Nat.not_le_of_gt v q)
  have q := Option.some.inj (t.symm.trans f)
  rw [parents,t,q] at y
  obtain rfl := Option.some.inj (show some u = some j from y)
  right
  let g := down A.cols.length
  have q' := congrArg (Tree.mapCol g) q
  have id' : g ∘ ren A = id := by
    change 0 < A.cols.length at v
    funext i;simp only [g,ren,off,Function.comp_apply,shiftVal,down,id_eq];split_ifs <;> omega
  rw [treeMapCol_map,id',treeMapCol_id] at q'
  have n0 : A.cols ≠ [] := List.length_pos_iff.mp v
  refine ⟨g u,?_,by rw [q'];simp [pair,lowRoot,treeMapCol_eq_map,g,down,n0,Tree.empty,Tree.map,Tree.mapCols]⟩
  change 0 < A.cols.length at v
  change A.cols.length ≤ u at k
  unfold g down;split_ifs;omega

theorem proper_tail (p : DoubleBlock d) (h : Admission x y d) : Proper (.node d.cols.tail) := by
  intro c a t
  have z : d.colAt (underCol (outer 1) c) = some a := by
    obtain ⟨π,j⟩ := c
    cases π with
    | nil =>
      change d.cols[1+j]? = some a
      change d.cols.tail[j]? = some a at t
      rw [Nat.add_comm,← List.getElem?_tail];exact t
    | cons v π =>
      obtain ⟨i,k⟩ := v
      rw [Tree.colAt,ker_forestAt_cons] at t
      change (Tree.forestAt d ((1+i,k)::π)).bind _ = _
      rw [ker_forestAt_cons,Nat.add_comm 1,← List.getElem?_tail];exact t
  exact good_at p h z (by rw [num,outer_num];omega)

theorem Proper.outer (t : Proper F) (h : a ∈ F.cols) : Good a := by
  obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp h;exact t (R5ZFan.outer i) a e

theorem Proper.inner (t : Proper F) (h : a ∈ F.cols) {v : ℕ × Forest} (k : v ∈ a) : Proper v.2 := by
  obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨j,u⟩ := List.mem_iff_getElem?.mp k
  rintro ⟨π,q⟩ b l
  apply t ⟨(i,j)::π,q⟩
  rw [Tree.colAt,ker_forestAt_cons,e,Option.bind_some,u,Option.bind_some];exact l
end R5ZBTMaterial

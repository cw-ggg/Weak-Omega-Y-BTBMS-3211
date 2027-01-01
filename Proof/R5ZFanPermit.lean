import R5ZFanBoundary

/-! 每个实际双裸块都有原生许可前缀，且可取最小的原生起点。 -/
set_option maxHeartbeats 1300000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Ordinary (Clean)
open BTBMS BTBMS.Scan R5Z.Phys
open scoped Ordinal
variable {x a b : Cut} {d : Forest} {i j : ℕ} {cs ds : List Column}

def adjoin (f d : Forest) : Forest := .node (f.cols ++ (shift 1 (f.cols.length-1) d).cols)

def Admission (a b : Cut) (d : Forest) : Prop :=
  Strong a.val.val ∧ leaf b.val.val ∧ b.val.val = adjoin a.val.val d

theorem member (c : Clean x) (m : d ∈ blocks x.val.val) :
    ∃ i, ChildAt x.val.val i ∧ d = block x.val.val i := by
  obtain ⟨i,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,e,n⟩ := clean_cols c
  exact ⟨i,((sites_mem (E:=x.val.val) (i:=1) (by rw [List.drop_one]) (by rw [e];exact n)).mp k).2,rfl⟩

theorem permit_at (s : Strong x.val.val) (g : x.val.val.cols[i]? = some doubleRoot) :
    ∃ a b : Cut, a.val.val = Tree.node (x.val.val.cols.take i) ∧ Admission a b (block x.val.val i) ∧
      R a < R b ∧ R b ≤ R x := by
  have p := (double_at g).pos
  obtain ⟨l,h⟩ := List.getElem?_eq_some_iff.mp g
  let cs := x.val.val.cols.take i
  let ts := x.val.val.cols.drop (i+1)
  let ms := doubleRoot :: segment 1 ts
  have e : x.val.val.cols.drop i = doubleRoot :: ts := by rw [List.drop_eq_getElem_cons l,h]
  have r : x.val.val.cols = cs ++ doubleRoot :: ts := by rw [← e];exact (List.take_append_drop _ _).symm
  have k : cs.length = i := by unfold cs;rw [List.length_take,min_eq_left l.le]
  have n : cs ≠ [] := List.length_pos_iff.mp (p.trans_eq k.symm)
  have f : x.val.val.cols = (cs ++ ms) ++ ts.dropWhile (stays 1) := by
    rw [r,List.append_assoc];unfold ms segment;rw [List.cons_append,List.takeWhile_append_dropWhile]
  obtain ⟨a,t,u,_⟩ := strong_prefix s r n
  obtain ⟨b,v,y,w⟩ := strong_prefix s f (by simp [n])
  have z : b.val.val ≠ rootBT := by
    intro eq
    have j := congrArg (fun f : Forest => f.cols.length) (v.symm.trans eq)
    simp only [ms,rootBT,Tree.cols,List.length_append,List.length_cons,List.length_nil,k] at j;omega
  have q : R a < R b := by
    apply (R5TriProbe.compare _ _).mpr
    rw [v,t,board_lt,board,board,List.map_append]
    apply (le_of_not_gt (List.prefix_append _ _).le).lt_of_ne
    intro eq
    have len := congrArg List.length eq
    simp [ms] at len
  refine ⟨a,b,t,⟨u,⟨y,z⟩,?_⟩,q,w⟩
  rw [adjoin,t,Tree.cols,k,raw_block e (show Child doubleRoot from ⟨_,_,rfl⟩),v];rfl

theorem permits (s : Strong x.val.val) (m : d ∈ doubles x.val.val) :
    ∃ a b : Cut, Admission a b d ∧ R a < R b ∧ R b ≤ R x := by
  obtain ⟨j,h⟩ := List.mem_filter.mp m
  obtain ⟨i,k,rfl⟩ := member ((strong_raw _).mp s).1 j
  obtain ⟨a,b,_,f,r⟩ := permit_at s ((front k).mp h)
  exact ⟨a,b,f,r⟩

def Least (d : Forest) (a : Cut) : Prop := (∃ b, Admission a b d) ∧
  ∀ u v, Admission u v d → R a ≤ R u

theorem least (h : Admission a b d) : ∃! t : Cut, Least d t := by
  let S := {u : Cut | ∃ v, Admission u v d}
  obtain ⟨t,g,k⟩ := R5WEqualityWindow.orderF.wf.has_min S ⟨a,b,h⟩
  have r : Least d t := ⟨g,fun u v f => le_of_not_gt fun l => k _ ⟨v,f⟩ ((R5TriProbe.compare _ _).mp l)⟩
  refine ⟨t,r,fun y z => ?_⟩
  obtain ⟨v,j⟩ := z.1
  obtain ⟨w,f⟩ := r.1
  exact R5Series.Figure.Gate.Anchor.eq_rank ((z.2 _ _ f).antisymm (r.2 _ _ j))

theorem least_bound (s : Strong x.val.val) (m : d ∈ doubles x.val.val) :
    ∃ t : Cut, Least d t ∧ R t < R x := by
  obtain ⟨a,b,k,v,w⟩ := permits s m
  obtain ⟨t,g,_⟩ := least k
  exact ⟨_,g,(g.2 _ _ k).trans_lt (v.trans_le w)⟩

theorem letter_width (s : Strong x.val.val) (m : d ∈ doubles x.val.val) :
    d.cols.length < x.val.val.cols.length := by
  obtain ⟨j,h⟩ := List.mem_filter.mp m
  obtain ⟨i,k,rfl⟩ := member ((strong_raw _).mp s).1 j
  have z : (normalTail x.val.val i).cols.length = x.val.val.cols.length - i := by
    rw [← width_shift _ (i-1),k.restore,tailAt,Tree.cols,List.length_drop]
  have l := (List.takeWhile_prefix (l:=(normalTail x.val.val i).cols.tail) (stays 1)).length_le
  have p := k.pos
  obtain ⟨_,w,_⟩ := k
  have := (List.getElem?_eq_some_iff.mp w).1
  rw [block,trim,Tree.cols,List.length_append,List.length_take,segment]
  rw [List.length_tail] at l;omega
end R5ZFan

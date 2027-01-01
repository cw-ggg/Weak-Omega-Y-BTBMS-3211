import R5ZStableLineYDomain
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZStableLineY
open R5Z R5Z.Outer R5Z.OY R5Z.Fee R5Z.Failure R5ZStableScanY
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {x i j d : ℕ}

variable {xs pre : List ℕ}

/-- 根的级数。零级付空包，其余级付双宿主和一个普通单位。 -/
def tip : ℕ → YTree
  | 0 => tree 0 0
  | d+1 => unitTree [] [1] d

def node (x : ℕ) := tip (x-8)

theorem Flat.visible (f : Flat s) (e : s.val = fullHead (4::xs)) :
    visibleRoots (4::xs) = List.range' 3 xs.length := by
  have q := roots_spec f.input e
  apply List.Pairwise.eq_of_mem_iff (q.1.filter _) (List.pairwise_lt_range' _ (by decide))
  intro i
  rw [List.mem_filter,q.2,List.mem_range'_1]
  have w := width e
  constructor
  · rintro ⟨r,_⟩
    have := r.1.left;have := r.1.bound.trans_eq (code_n _);omega
  rintro ⟨a,b⟩
  refine ⟨(f.root a (by omega)).direct,?_⟩
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro cut
  unfold omitRoot at cut
  have h := of_decide_eq_true cut
  rw [←e] at h
  obtain ⟨_,_,_,_,j,m,_,k,y⟩ := h
  have r := (q.2 j).mp m
  rw [f.stop r.1.left (r.1.bound.trans_eq (code_n _))] at y;omega

theorem Flat.next (f : Flat s) (a : 2 < x) : symbol s.val (x+1) < copyRow x := by
  by_cases b : x+1 < len s
  · rw [symbol_eq,f.records (by omega) b]
    exact List.cons_lt_cons_iff.mpr (.inl (Prod.Lex.lt_iff.mpr (.inl a)))
  have n (j) : pick s.val (x+1) j = none := by
    rw [pick,cell,if_neg b];rfl
  have k : symbol s.val (x+1) = [] := by simp [symbol,n]
  rw [k];exact List.nil_lt_cons _ _

theorem Flat.copies (f : Flat s) (a : 2 < x) (n : ℕ) :
    R5ZStableEntryY.copies s.val (copyRow x) n (x+1) = ([],x+1) := by
  cases n with
  | zero => rfl
  | succ => simp only [R5ZStableEntryY.copies,if_neg (f.next a).ne]

theorem Flat.child (f : Flat s) (a : 2 < x) (b : x < len s) :
    R5ZStableScanY.child s.val x = some (node (num s.val x)) := by
  have k : full s.val x = false := by
    simp [full,(f.next a).ne,(f.next a).not_gt]
  have z := (f.root a b).bounds
  have y := f.stop a b
  have t : outerStop s.val x = x+1 := by omega
  have g : R5ZStableScanY.lower s.val x = some empty := by
    rw [R5ZStableScanY.lower,t,y,if_pos rfl]
  have l : segments s.val x = [] := by rw [segments,f.copies a]
  have v := f.lower _ a b
  rw [R5ZStableScanY.child,amount,t,y,k,simple,l,node]
  rcases (show 8 ≤ num s.val x from v).eq_or_lt with e|e
  · rw [if_pos e.symm,Option.bind_eq_bind,Option.bind_some,g,←e];rfl
  rw [if_neg e.ne',if_pos (by simp [e]),Option.bind_eq_bind,Option.bind_some,g,
    show num s.val x - 8 = num s.val x - 9 + 1 by omega]
  rfl

theorem Descending.read (a : Descending xs) : R5ZStableScanY.read (4::xs) = some (xs.map node) := by
  obtain ⟨s,e,_⟩ := R5ZRenameY.expr (w:=4::xs) ⟨_,rfl,fun _ m => lt_trans (by decide) (a.positive _ m)⟩
  have f := a.flat e
  rw [R5ZStableScanY.read,f.visible e,←e,Cantor.Table.map_iff,Cantor.Table.Parallel,List.forall₂_iff_get]
  refine ⟨by simp,?_⟩
  intro i p q
  simp only [List.get_eq_getElem,List.getElem_map,List.getElem_range',one_mul,Nat.add_comm 3 i]
  have w := width e
  rw [List.length_range'] at p
  rw [f.child (by omega) (by omega),at_offset e,num,List.getElem?_eq_getElem p];rfl
end R5ZStableLineY

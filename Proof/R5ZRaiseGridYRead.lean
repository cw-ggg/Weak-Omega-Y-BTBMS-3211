import R5ZRaiseGridYSupport
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5ZRaiseGridY
open OmegaY.Normalization Scale Table
open OmegaY.Expansion Dynamics
open R5Z R5Z.Letter R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
variable {u v w x y d e : Word} {ys xs ds : Blocks}

def ReadBlock (x d : Word) := Double d ∧ Copies x d ∧ lowerY x = some d ∧ raiseY d = x ∧ x.length = d.length

theorem ReadBlock.lt (p : ReadBlock x d) (q : ReadBlock y e) (z : d < e) : x < y := by
  obtain ⟨a,⟨⟨t,eq⟩,_,g⟩,_,_,l⟩ := p
  obtain ⟨b,⟨⟨v,eq'⟩,_,g'⟩,_,_,r⟩ := q
  have expr (d : Word) (a : Double d) : ∃ s : Expr, s.val = fullHead d := by
    obtain ⟨_,rfl,h⟩ := a
    obtain ⟨s,k,_⟩ := R5Z.Thin.head_of_high (List.forall_mem_cons.mpr ⟨le_rfl,fun _ m => (h _ m).le⟩)
    exact ⟨s,k⟩
  obtain ⟨s,f⟩ := expr d a
  obtain ⟨j,m⟩ := expr e b
  have p : Dup s t := by rw [Dup,eq,f];exact g
  have q : Dup j v := by rw [Dup,eq',m];exact g'
  have k := code_front (front:=[1,2]) (tail:=d) (tail':=e) f m
  have c := code_front (front:=anchor) (tail:=x) (tail':=y) eq eq'
  have h := dup_lt p q k c (by simp [len,eq,f,base,anchor,fullHead,l])
    (by simp [len,eq',m,base,anchor,fullHead,r]) (by rw [f,m];exact List.Lex.cons (List.Lex.cons z))
  rw [eq,eq',base,base,R5Z.Thin.lex_left] at h;exact h

theorem read_blocks (a : Sorted xs) (h : ∀ x ∈ xs, ∃ d, ReadBlock x d) :
    ∃ ds, List.Forall₂ ReadBlock xs ds ∧ xs.mapM lowerY = some ds ∧ ds.map raiseY = xs ∧ Sorted ds := by
  induction xs with
  | nil => exact ⟨[],.nil,rfl,rfl,.nil⟩
  | cons x xs ih =>
    obtain ⟨l,g⟩ := List.pairwise_cons.mp a
    obtain ⟨d,p⟩ := h x List.mem_cons_self
    obtain ⟨ds,q,m,z,b⟩ := ih g (fun _ k => h _ (.tail _ k))
    refine ⟨d :: ds,.cons p q,by rw [List.mapM_cons,p.2.2.1,m];rfl,
      by rw [List.map_cons,p.2.2.2.1,z],List.pairwise_cons.mpr ⟨?_,b⟩⟩
    intro e r k
    obtain ⟨y,i,j⟩ := Cantor.Table.memberRight q r
    exact l _ i (p.lt j k)

theorem read_stage (a : Stage w u v ys xs) :
    ∃ ds, List.Forall₂ ReadBlock xs ds ∧ xs.mapM lowerY = some ds ∧ ds.map raiseY = xs ∧
      Sorted ds ∧ Sorted (topped v ds) ∧ raisedLetters (base u) = some (topped v ds) ∧
      promote w = some (book w,topped v ds) := by
  obtain ⟨ds,p,k,e,h⟩ := read_blocks (siblings a) (fun _ m => block a m)
  have l : raisedLetters (base u) = some (topped v ds) := by
    change ((cut7 u).2.mapM lowerY).map (topped (cut7 u).1) = _
    rw [a.cut];exact congrArg (Option.map (topped v)) k
  refine ⟨ds,p,k,e,h,?_,l,?_⟩
  · rw [topped];split;exact h;exact addCap_sorted _ h
  simp only [promote,a.price,Option.bind_eq_bind,Option.bind_some,a.body,l];rfl

theorem read (a : RealHead w) : ∃ bs, promote w = some (book w,bs) ∧ Sorted bs := by
  obtain ⟨_,_,_,_,g⟩ := stage a
  obtain ⟨_,_,_,_,_,h,_,p⟩ := read_stage g
  exact ⟨_,p,h⟩
end R5ZRaiseGridY

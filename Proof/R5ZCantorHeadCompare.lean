import R5ZCantorHeadTable
/-! The two finite computations agree with separate compression, and so
    their strict comparison can be tested on one ordered alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Cantor.Queries.Face
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : Face α} {B : Face β} {N : Names α} {M : Names β}
variable {d e : α} {x y : β} {g f : α → Option β} {xs : List α} {ys : List β}

variable (a : A.Model N) (b : B.Model M) (c : A.Core B g) (n : A.Natural B g)
include a b c

theorem compare (u : A.real d) (v : A.real e) (lt : d < e) (w : Table.Valid N.score xs)
    (i : A.q.support d ⊆ xs) (j : A.q.support e ⊆ xs)
    (bnd : On N M f xs) (eq : xs.mapM f = some ys)
    (l : Route A B g xs ys d x) (r : Route A B g xs ys e y) : x < y := by
  obtain ⟨h,t,k,z,p,m,q,s⟩ := l.path
  obtain ⟨h',t',k',z',p',m',q',s'⟩ := r.path
  have both : On N N (A.c.low xs) (A.q.support d ++ A.q.support e) :=
    (Reletter.indexed a.ready.toCorrect w).sub (fun _ e => (List.mem_append.mp e).elim (fun m => i m) (fun m => j m))
  have lt' := a.law.strict _ _ u v lt _ both _ _ k k'
  have g' := c.strict _ _ z z' lt' _ _ p p'
  refine b.law.strict _ _ m m' g' _ ?_ _ _ q q'
  have ix := Reletter.indexed b.ready.toCorrect w
  obtain ⟨zs,joint⟩ := ix.complete
  have up := ix.after joint bnd (fun _ i => Reletter.refill b.ready.toCorrect eq i)
  have sub {ds : List α} {ts : List β} (i : ds ⊆ xs)
      (r : ds.mapM (Reletter.indexTo B.c xs) = some ts) : ts ⊆ zs := by
    intro y h
    obtain ⟨x,m,e⟩ := Table.memberRight (Table.map_iff.mp r) h
    obtain ⟨z,n,l⟩ := Table.memberLeft (Table.map_iff.mp joint) (i m)
    exact Option.some.inj (l.symm.trans e) ▸ n
  apply up.sub
  intro _ e
  exact (List.mem_append.mp e).elim (fun e => sub i s e) (fun e => sub j s' e)
end R5Z.Cantor.Queries.Face

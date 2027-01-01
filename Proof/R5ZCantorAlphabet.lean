import R5ZCantorTransfer
/-! Both sides use the same integers after a successful change of real leaf names. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Cantor.Codec
open R5Z.Cantor.Small (Label score limit)
open R5Z.Cantor.Table (Parallel compress)
open Ordinal hiding zero
open scoped Ordinal
variable {α β : Type} {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable {xs : List α} {ys : List β} {f : α → Option β} {x : α} {y : β}

/-- First compress on the source, then realize its integers in the target alphabet. -/
def realizeIn [LinearOrder α] (C : Codec α) (D : Codec β) (w : List α) (x : α) :=
  (compress w (C.read x)).bind D.build

variable [LinearOrder α] [LinearOrder β]
namespace Ready
variable (p : C.Ready N) (q : D.Ready M) (n : Native N xs) (k : Keeps N M f)
  (g : xs.mapM (C.move D f) = some ys)
include p q n k g

theorem same_label (m : x ∈ xs) (e : C.move D f x = some y) {t : Label}
    (r : compress (C.directory xs) (C.read x) = some t) :
    ∃ u, compress (D.directory ys) (D.read y) = some u ∧ u.term = t.term := by
  obtain ⟨a,rfl⟩ := n x m
  obtain ⟨_,_,_,z⟩ := p.toCorrect.moved q.toCorrect k e
  have j := Table.map_iff.mp (p.aligned q n k g)
  apply change_iff.mpr
  apply (z.reverse.compose (Across.change r)).execute _ (D.read y).bound
  rintro b i ⟨c,u,v⟩
  obtain ⟨d,l,w⟩ := Table.column j ((Table.lookup (p.valid n).order).mp v)
  rw [Option.some.inj (u.symm.trans w)]
  exact (Table.lookup (q.valid (p.target q n k g)).order).mpr l

theorem moved_low (m : x ∈ xs) (e : C.move D f x = some y) :
    C.realizeIn D (C.directory xs) x = D.lower (D.directory ys) y := by
  obtain ⟨t,r⟩ := Table.full (List.mem_map_of_mem (f:=C.read) m)
  obtain ⟨u,h,b⟩ := p.same_label q n k g m e r
  have v := Table.memberLeft (Table.map_iff.mp g) m
  obtain ⟨y',l,w⟩ := v
  obtain rfl := Option.some.inj (w.symm.trans e)
  have ok := p.normal_all n _ (List.mem_map_of_mem (f:=C.read) m)
  obtain ⟨a,i,k' ,_⟩ := q.toCorrect.realize (Table.compressed (p.valid n) ok r).1
  have good := p.target q n k g
  have j := q.normal_all good _ (List.mem_map_of_mem (f:=D.read) l)
  obtain ⟨c,w',s,_⟩ := q.toCorrect.lower_zone (q.valid good) j h
  have ac : a = c := M.unique (k'.trans ((congrArg (val score) b.symm).trans s.symm))
  rw [realizeIn,show C.directory xs = Table.names (xs.map C.read) from rfl,r,Option.bind_some,i,ac,w']

theorem restore_one (m : x ∈ xs) (e : C.move D f x = some y) :
    (C.realizeIn D (C.directory xs) x).bind (D.rename (D.high (D.directory ys))) = some y := by
  obtain ⟨z,h⟩ := n x m
  subst x
  obtain ⟨b,i,_,_⟩ := p.toCorrect.moved q.toCorrect k e
  subst y
  rw [p.moved_low q n k g m e]
  obtain ⟨_,l,w⟩ := Table.memberLeft (Table.map_iff.mp g) m
  rw [e] at w
  obtain rfl := Option.some.inj w
  have good := p.target q n k g
  obtain ⟨t,r⟩ := Table.full (List.mem_map_of_mem (f:=D.read) l)
  obtain ⟨a,o,_,h,_⟩ := q.toCorrect.lower_zone (q.valid good)
    (q.normal_all good _ (List.mem_map_of_mem (f:=D.read) l)) r
  rw [o,Option.bind_some]
  exact q.toCorrect.unlower (q.valid good).order r h

end Ready
end R5Z.Cantor.Codec

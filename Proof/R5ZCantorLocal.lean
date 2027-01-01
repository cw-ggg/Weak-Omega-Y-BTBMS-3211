import R5ZCantorCodec
/-! A joint dictionary is substituted into each whole weak zone before entering `head`. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Cantor.Codec
open R5Z.Cantor.Small (Label score limit)
open R5Z.Cantor.Table (names compress)
open Ordinal hiding zero
open scoped Ordinal
variable {α β : Type} {C : Codec α} {N : Names α} {t : Label} {p : C.Correct N}

theorem Correct.tag_lt (p : C.Correct N) (i : ℕ) : N.score (C.tag i) < limit := by
  rw [p.tag];exact (Small.range (Small.epsilon _)).mp ⟨_,rfl⟩

theorem Correct.safe (p : C.Correct N) (x : N.point) : N.rank x < limit ↔
    ∀ y ∈ leaves (C.read (N.raw x)).term, ∃ i, y = C.tag i ∧ C.index y = some i := by
  rw [← (p.read x).2,← Small.bounded (p.read x).1]
  refine forall_congr' fun y => forall_congr' fun m => ?_
  have e := (supported (p.read x).1 y m).1
  refine ⟨fun l => ?_,by rintro ⟨i,rfl,_⟩;exact p.tag_lt i⟩
  obtain ⟨i,k⟩ := (Small.range e).mpr l
  have g := N.identify _ _ e (k.symm.trans (p.tag i).symm)
  exact ⟨i,g,by rw [g,p.index]⟩

theorem Correct.read_tags (p : C.Correct N) {x : N.point} (b : N.rank x < limit)
    (q : C.labels (N.raw x) = some t) : C.Encoded (N.raw x) t := by
  apply Across.reverse (G:=fun y i => y = C.tag i)
  apply (Across.change q).refineGraph
  intro y m i g
  obtain ⟨j,e,k⟩ := (p.safe x).mp b _ m
  rw [Option.some.inj (g.symm.trans k),← e]

theorem Correct.small (p : C.Correct N) {x : N.point} (g : C.Encoded (N.raw x) t) :
    N.rank x < limit := by
  apply (p.safe x).mpr
  intro y m
  obtain ⟨i,_,e⟩ := (p.exact g y).mp m
  exact ⟨i,e⟩

def rename (C : Codec α) (f : α → Option α) (x : α) : Option α :=
  (changeNames f (C.read x)).map C.write

variable [LinearOrder α] {w : List α} {x y : α}

def low (C : Codec α) (w : List α) (x : α) := (Table.number w x).map C.tag

def lower (C : Codec α) (w : List α) (x : α) := C.rename (C.low w) x

omit [LinearOrder α] in
theorem Correct.apply_rename (p : C.Correct N) {f : α → Option α} {z : N.point}
    (h : Across (fun a b => f a = some b) (C.read x).term (C.read (N.raw z)).term) :
    C.rename f x = some (N.raw z) := by
  obtain ⟨a,g,q⟩ := change_iff.mpr (h.execute (fun _ _ e => e) (C.read x).bound)
  have v := (p.read z).1
  have u : Normal N.score a.term := q.symm ▸ v
  obtain ⟨b,k,m⟩ := p.write a u
  have e : b = z := N.unique (m.trans ((congrArg (val N.score) q).trans (p.read z).2))
  exact Option.map_eq_some_iff.mpr ⟨_,g,k.trans (congrArg _ e)⟩

theorem Correct.lower_zone (p : C.Correct N) (v : Table.Valid N.score w)
    (h : Normal N.score (C.read x).term) (b : compress w (C.read x) = some t) :
    ∃ z : N.point, C.lower w x = some (N.raw z) ∧ N.rank z = val score t.term ∧
      C.Encoded (N.raw z) t ∧ N.rank z < limit := by
  obtain ⟨z,_,e,k⟩ := p.realize (Table.compressed v h b).1
  refine ⟨z,?_,e,k,p.small k⟩
  apply p.apply_rename
  apply ((Across.change b).compose k).sub
  rintro a c ⟨i,j,rfl⟩
  exact Option.map_eq_some_iff.mpr ⟨i,j,rfl⟩

/-- High lookup is a finite dictionary just as in `alphabet`. -/
def high (C : Codec α) (w : List α) (x : α) := (C.index x).bind fun i => w[i]?

theorem Correct.unlower (p : C.Correct N) (v : w.Pairwise (· < ·)) {x : N.point}
    (b : compress w (C.read (N.raw x)) = some t) (h : C.Encoded y t) :
    C.rename (C.high w) y = some (N.raw x) := by
  apply p.apply_rename
  apply (h.reverse.compose (Across.change b).reverse).sub
  rintro a c ⟨i,e,j⟩
  rw [high,e,p.index,Option.bind_some]
  exact (Table.lookup v).mp j

end R5Z.Cantor.Codec

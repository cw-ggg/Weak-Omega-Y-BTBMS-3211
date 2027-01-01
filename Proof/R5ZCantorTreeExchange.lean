import R5ZCantorTreeOrder
/-! The two actual programs use inverse lookups on the names that occur. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer Valid budget table)
variable {H J α β : Type} [LinearOrder H] [LinearOrder J] [LinearOrder α] [LinearOrder β]
variable {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable {w : Books H α} {v : Books J β} {ts : List (Named H α)}
variable {rs : List (Named J β)} {n : ℕ} {f : H → Option J} {g : α → Option β}
variable {f' : J → Option H} {g' : β → Option α}

def Undo {A B : Type} (f : A → Option B) (f' : B → Option A) (xs : List A) :=
  ∀ x ∈ xs, ∀ y, f x = some y → f' y = some x

omit [LinearOrder H] [LinearOrder J] [LinearOrder α] [LinearOrder β] in
theorem Books.back (e : w.translate f g = some v) (hf : Undo f f' w.high) (hg : Undo g g' w.old) :
    v.translate f' g' = some w := by
  obtain ⟨l,r⟩ := Books.translated.mp e
  exact Books.translated.mpr ⟨Table.reverse_map l hf,Table.reverse_map r hg⟩

theorem across_iff (p : C.Ready N) (q : D.Ready M) (a : RawOrder N) (b : RawOrder M)
    (s : Admissible N n ts) (z : Respect M f g (books C n ts)) :
    (∃ rs, across C D f g n ts = some rs) ↔
    (∀ h ∈ ts.flatMap heads, ∃ y, f h = some y) ∧
      (∀ x ∈ C.directory (ts.flatMap values), ∃ y, g x = some y) := by
  rw [across_eq p q a b s z,domain p s.toInput]
  have k := covers p s.toInput
  rw [← k.old,← Table.map_all (f:=g) (xs:=(books C n ts).old)]
  constructor
  · rintro ⟨v,e⟩
    obtain ⟨l,r⟩ := Books.translated.mp e
    exact ⟨fun h m => Table.map_all.mp ⟨_,l⟩ _ ((k.high h).mpr m),_,r⟩
  rintro ⟨u,y,e⟩
  obtain ⟨x,d⟩ := (Table.map_all (f:=f) (xs:=(books C n ts).high)).mpr
    (fun h j => u h ((k.high h).mp j))
  exact ⟨⟨x,y⟩,Books.translated.mpr ⟨d,e⟩⟩

theorem exchange (p : C.Ready N) (q : D.Ready M) (a : RawOrder N) (b : RawOrder M)
    (s : Admissible N n ts) (z : Respect M f g (books C n ts))
    (hf : Undo f f' (books C n ts).high) (hg : Undo g g' (books C n ts).old)
    (h : across C D f g n ts = some rs) :
    Admissible M n rs ∧ (books C n ts).translate f g = some (books D n rs) ∧
    across D C f' g' n rs = some ts ∧ rs.mapM (mapAt f' (D.move C g') n) = some ts ∧
    Equivalent C N D M (books C n ts) (books D n rs) ts rs := by
  obtain ⟨v,e,l⟩ := Option.bind_eq_some_iff.mp h
  have r := covers p s.toInput
  obtain ⟨_,j,k,d,u,y,_⟩ := switch_to p q a b s (z.replacement q r.valid r.high_order e)
  obtain rfl := Option.some.inj (j.symm.trans l)
  have x := Books.back e hf hg
  refine ⟨k,by rw [d];exact e,?_,y.reverse.direct q.toCorrect p.toCorrect x k.depth,by rw [d];exact y⟩
  rw [across,d,x,Option.bind_some]
  exact u

end R5Z.Cantor.Named

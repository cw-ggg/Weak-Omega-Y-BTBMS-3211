import R5ZRaiseExactYRead
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZRaiseExactY
open R5Z R5Z.Cantor R5Z.Cantor.Codec R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone
open R5Z.Letter (Word Blocks Sorted Admissible)
open R5ZRaiseHighY (Tables Full Candidate)
open R5ZRaiseJointY
variable {b c : Books} {f w : Word} {bs ds xs ys : Blocks}

/-- 候选本身已保证单册输入的全部条件。 -/
theorem of_candidate (p : Candidate b bs w) : Input b bs := by
  obtain ⟨u,h,_,j,_,g,_⟩ := p.trace
  obtain ⟨ds,a,k,r,_,y⟩ := R5ZRaiseImageY.raw_read h
  have e := p.forward
  simp only [promote,g,Option.bind_eq_bind,Option.bind_some,j,r,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at e
  obtain rfl := e.2
  refine ⟨a,k,⟨p.covers.valid,p.covers.high_order,?_⟩,?_⟩
  · intro z m
    obtain ⟨_,t,l⟩ := List.mem_flatMap.mp ((p.covers.high _).mp m)
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp t
    exact (p.packets_ok _ v).1.data.2.2.2.1 z l
  obtain ⟨_,t,_,_,_,_,l⟩ := Named.roundtrip word_ready Named.words_order p.admissible
  obtain rfl := Option.some.inj (t.symm.trans g)
  rw [←y,←p.actual];exact l

/-- 候选侧换名证书。共同册目录可跳号，反读仍指向同一候选。 -/
structure Mapped (b c : Books) (bs : Blocks) (w : Word) (ds : Blocks) : Prop where
  ext : Extension b c
  mapped : bs.mapM (rename (relabel b c)) = some ds
  internal : LettersOK ds
  sorted : Sorted ds
  allowed : ds = [] ∨ Admissible ds
  support : ∀ x, x ∈ R5ZRenameY.directory ds ↔ UsedTag b c x
  inverse : demote c ds = some w
  trace : ∃ x z, w = 4::x ∧ raisedRestore ds = base z ∧ Trace c anchor x z

theorem mount (p : Candidate b bs w) (e : Extension b c)
    (q : List.Forall₂ (Charged c) (trees w) ys) :
    ∃ ds, raisedLetters (lifted w ys) = some ds ∧ Mapped b c bs w ds := by
  obtain ⟨u,_,r,_,_,g,_,k⟩ := p.trace
  have a := paid p q
  obtain ⟨x,z,m,t,v⟩ := p.reprice a
  have l : rename (relabel b c) (4::u) = some (4::z) := by
    change extractZones (fullHead (4::u)) = _ at k
    rw [R5ZZoneYRun.rename,repriced p e q g,Option.map_some,R5ZZoneYRun.replace,k,refill_clear]
    exact congrArg (fun y => some (dropBase y)) t
  obtain ⟨i,j,y⟩ := read (of_candidate p) r e l
  obtain ⟨h,o,s⟩ := scan p a i t
  obtain ⟨ds,d,b₀,f,n,b₁⟩ := R5ZRaiseImageY.raw_read h
  have sup (x) : x ∈ R5ZRenameY.directory ds ↔ UsedTag b c x := by rw [←b₁];exact y _
  have al := R5ZRaiseImageY.admitted d b₀ (fun _ b => by obtain ⟨_,_,_,_,eq⟩ := (sup _).mp b;exact ⟨_,eq⟩)
  exact ⟨_,t.symm ▸ f,e,j.symm.trans f,d,b₀,al,sup,back p q o s al n,x,z,m,n,v⟩

theorem Mapped.compare (p : Mapped b c bs w ys) (h : Raised c f xs) :
    (f < w ↔ xs < ys) ∧ (f = w ↔ xs = ys) ∧ (w < f ↔ ys < xs) := by
  obtain ⟨_,_,r,k,a⟩ := h.trace
  obtain ⟨_,_,s,t,d⟩ := p.trace
  have l : f < w ↔ xs < ys := by
    rw [R5ZRaiseImageY.raw_order h.internal h.sorted p.internal p.sorted,r,s,k,t,base,base,Thin.lex_left]
    simpa using a.order p.ext.dst d
  have u : w < f ↔ ys < xs := by
    rw [R5ZRaiseImageY.raw_order p.internal p.sorted h.internal h.sorted,s,r,t,k,base,base,Thin.lex_left]
    simpa using d.order p.ext.dst a
  exact ⟨l,by rw [eq_iff_le_not_lt,eq_iff_le_not_lt,←not_lt,←not_lt,l,u],u⟩
end R5ZRaiseExactY

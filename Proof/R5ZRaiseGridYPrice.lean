import R5ZRaisedY
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaiseGridY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
open R5Z.Letter hiding Stop
variable {d e h k u v w x y t : Word} {ds es ys xs : Blocks} {m : ℕ} {b : Books}

/-- 一份原始片（孩子列与尾名）按共同表充价成一枚实际值。 -/
def Paid (b : Books) (p : Packet) (y : Word) :=
  Graph p.1 p.2 (forest p.1 p.2) ∧ y ≠ [] ∧
  ∃ a z, Named.Matched Codec.words Y b (forest p.1 p.2) a ∧
    ChargeLabel.Valid b.old.length a ∧ Y.raw z = y ∧
    Y.rank z = (ChargeLabel.table b.old.length).val a

theorem Paid.point {p : Packet} (a : Paid b p y) : Point y := by
  obtain ⟨_,_,_,z,_,_,f,_⟩ := a; exact ⟨z,f⟩

theorem paid (i : Internal w) (p : prices w = some ys)
    (nz : ∀ y ∈ ys, y ≠ []) :
    Named.BookOrder Codec.words Y (book w) ∧
    List.Forall₂ (Paid (book w)) (packets (atHead true w)) ys := by
  have h := input i
  obtain ⟨us,g,z⟩ := Named.indexed Codec.word_ready h.toInput
  have k := z.fit Codec.words_ok Named.words_order h.depth h.ordered
  rw [prices,Named.promote,g,Option.bind_some] at p
  obtain ⟨l,r⟩ := List.forall₂_iff_get.mp z.paired
  obtain ⟨s,f⟩ := List.forall₂_iff_get.mp (Table.map_iff.mp p)
  rw [trees,List.length_map] at l
  refine ⟨⟨Codec.words_ok,Named.words_order,z.valid,z.high_order⟩,List.forall₂_iff_get.mpr
    ⟨l.trans s,?_⟩⟩
  intro j a c
  have uj : j < us.length := by omega
  have rj := r j (by rw [trees,List.length_map];exact a) uj
  have eq : (trees w)[j]'(by rw [trees,List.length_map];exact a) = forest (packets (atHead true w))[j].1 (packets (atHead true w))[j].2 := by unfold trees;rw [List.getElem_map]
  simp only [List.get_eq_getElem,eq] at rj
  obtain ⟨v,d⟩ := k _ (List.getElem_mem uj)
  obtain ⟨q,u,y,_⟩ := Codec.words_ok.place v d
  exact ⟨(real_packet i (List.getElem_mem a)).1,nz _ (List.getElem_mem c),_,q,⟨rj,(real_packet i (List.getElem_mem a)).1.data.2.2.1⟩,v,
    Option.some.inj (u.symm.trans (f j uj c)),y⟩

theorem emit_add (h : 4 ≤ m) : emit (.hole m ds v) = (raw ds v).map (· + (m-4)) := by
  rw [emit,raw,List.map_append,kidsOut,kidsOut,lowOut,lowOut,List.map_map,List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro i _ <;> dsimp <;> omega

theorem Paid.compare (o : Named.BookOrder Codec.words Y b) (h : 4 ≤ m)
    (p : Paid b (ds,u) x) (q : Paid b (es,v) y) :
    emit (.hole m ds u) < emit (.hole m es v) ↔ lowOut m x < lowOut m y := by
  obtain ⟨g,_,a,z,r,i,ex,f⟩ := p
  obtain ⟨j,_,c,t,s,k,ey,l⟩ := q
  have d := (g.order j).symm.trans (o.order r s i k)
  rw [←f,←l,Named.words_order,ex,ey] at d
  rw [emit_add h,emit_add h,Thin.lex_shift,d]
  have e := low_lt (show Point x from ⟨z,ex⟩) (show Point y from ⟨t,ey⟩)
  rw [←e,← Thin.lex_shift (m-4) (lowOut 4 x) (lowOut 4 y)]
  have a (v : Word) : (lowOut 4 v).map (· + (m-4)) = lowOut m v := by
    rw [lowOut,lowOut,List.map_map];apply List.map_congr_left;intro i _;dsimp;omega
  rw [a,a]
end R5ZRaiseGridY

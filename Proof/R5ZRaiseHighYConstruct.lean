import R5ZRaiseHighYZone
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZRaiseHighY
open R5Z R5Z.Cantor R5Z.Cantor.Codec R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone R5ZRaiseImageY
open R5Z.Letter hiding Stop
variable {b : Books} {u v w h d : Word} {bs ys ds : Blocks} {g : Zones}

structure Candidate (b : Books) (bs : Blocks) (w : Word) : Prop where
  shape : HeadShape w
  inverse : demote b bs = some w
  actual : book w = b
  forward : promote w = some (b,bs)
  packets_ok : ∀ p ∈ packets (atHead true w), Graph p.1 p.2 (forest p.1 p.2) ∧ LettersOK p.1 ∧ Sorted p.1
  covers : Named.Covers Y words (trees w) b
  admissible : Named.Admissible Y w.length (trees w)
  scan : ∃ g, atHead true w = front g ∧ Legal true [1,2,4] g ∧ w = 4 :: render g
  trace : ∃ u, R5ZRaiseImageY.Upper u ∧ raisedRestore bs = base u ∧ lifted w (names (4 :: u)) = base u ∧
    Trace b [1,2,4] w.tail u ∧ prices w = some (names (4 :: u)) ∧
    Named.demote words b (names (4 :: u)) = some (trees w) ∧
    atHead false (4 :: u) = clear (atHead true w) (names (4 :: u))

theorem Candidate.unique {x : Word} (p : Candidate b bs w) (q : Candidate b bs x) : w = x :=
  Option.some.inj (p.inverse.symm.trans q.inverse)

theorem depth (a : List.Forall₂ (Good b) (packets g) ys) :
    ∀ t ∈ (packets g).map (fun p => forest p.1 p.2), Named.height t ≤ (4 :: render g).length := by
  intro t m
  obtain ⟨⟨ds,v⟩,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,q⟩ := Table.memberLeft a j
  obtain ⟨_,k⟩ := R5ZTreeY.member.mp j
  obtain ⟨r,l,e⟩ := List.append_of_mem k
  apply q.1.1.data.2.2.2.2.trans
  change ds.flatten.length+1 ≤ _
  rw [e,List.length_cons,render,List.flatMap_append,List.flatMap_cons]
  simp only [emit,kidsOut,List.length_append,List.length_map];omega

theorem construct (a : LettersOK bs) (s : Sorted bs) (o : Tables b)
    (d : Full b (R5ZRenameY.directory bs)) : ∃! w, Candidate b bs w := by
  obtain ⟨u,h,_,_,_,e,y,_⟩ := raw_inverse a s
  have k := admitted a s (tagged ⟨_,d⟩)
  have dir : Full b (words.directory (names (4::u))) := by
    change Full b (supportLeaves (4::u));rw [support a s e];exact d
  obtain ⟨ts,us,r⟩ := decode o (native_names h.1) dir
  obtain ⟨p,q⟩ := r.packets o (R5ZZoneYRun.positive h.1)
  obtain ⟨g,f,j,l⟩ := actual h.1 true
  have z : atHead false (4::u) = front g := (ordinary h).2.symm.trans f
  have m : names (4::u) = values g := by rw [names,z];rfl
  have low : OnlyLow g := fun _ _ _ a => (ordinary h).1 _ _ _ (by rw [f];exact .tail _ (.tail _ (.tail _ a)))
  have high : Above 6 (render g) := (List.cons.inj l).2 ▸ h.2.1
  let xs := ts.map (writeAt (fuel (names (4::u))))
  let t := update g xs
  have good : List.Forall₂ (Good b) xs (names (4::u)) := p
  obtain ⟨lg,hi,pk,cl,_⟩ := expand j low high (by simp) (m ▸ good : List.Forall₂ (Good b) xs (values g)) edge
  have pay : List.Forall₂ (Good b) (packets t) (names (4::u)) := by rw [show packets t = xs from pk];exact good
  have eq : (packets t).map (fun p => forest p.1 p.2) = ts := by rw [show packets t = xs from pk];exact q
  have ht := depth pay
  rw [eq] at ht
  obtain ⟨book_eq,price⟩ := r.encode ht
  let w := 4 :: render t
  have atw : atHead true w = front t := by rw [show w = _ from rfl,at_four,lg.scan le_rfl]
  have tr : trees w = ts := by rw [trees,atw];exact eq
  have bk : book w = b := by rw [book,tr];exact book_eq
  have cost : prices w = some (names (4::u)) := by rw [prices,tr];exact price
  have body : lifted w (names (4::u)) = base u := by
    rw [lifted,atw,m];change base (render (clear t (values g))) = _
    rw [show clear t (values g) = g from cl,(List.cons.inj l).2]
  have back : demote b bs = some w := by
    rw [demote,rejoin k,e]
    change (Named.demote words b (names (4::u))).map
      (installTrees (fuel (names (4::u))) (atHead false (4::u))) = _
    rw [r.decode,z];rfl
  refine ⟨w,⟨⟨_,rfl,hi⟩,back,bk,?_,?_,?_,?_,⟨t,atw,lg,rfl⟩,u,h,e,body,?_,cost,?_,?_⟩,fun _ c => Option.some.inj (c.inverse.symm.trans back)⟩
  · simp only [promote,cost,Option.bind_eq_bind,Option.bind_some,body,y,bk];rfl
  · rw [atw];intro x m
    obtain ⟨_,_,g⟩ := Table.memberLeft pay m
    exact ⟨g.1.1,g.2.1,g.2.2.1⟩
  · rw [tr];exact r.indexed.toCovers
  · rw [tr];exact ⟨⟨ht,r.indexed.native⟩,r.ordered⟩
  · have h' : List.Forall₂ (Paid b) (packets t) (names (4::u)) := by
      obtain ⟨l,j⟩ := List.forall₂_iff_get.mp pay
      exact List.forall₂_iff_get.mpr ⟨l,fun i a c => (j i a c).1⟩
    have trace := Trace.legal lg h' hi (by simp)
    rw [m,show clear t (values g) = g from cl,←(List.cons.inj l).2] at trace
    exact trace
  · rw [tr];exact r.decode
  · rw [atw,m,z];exact congrArg front cl.symm
end R5ZRaiseHighY

import R5ZRaiseSelfYNatural

/-! 两段下标重排与等长的逐项换名交换。 -/
set_option maxHeartbeats 2000000
namespace R5ZRaiseSelfY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZRaiseJointY
open R5Z.Cantor.Codec (words words_ok)
open R5Z.Letter (Word Blocks)
variable {w z : Word} {xs ys us vs : Blocks} {a b c d : Books} {f g : Word → Option Word}

theorem slot (l : xs.mapM f = some ys) (r : us.mapM f = some vs) (h : xs ⊆ us)
    (i : us.Pairwise (· < ·)) (j : vs.Pairwise (· < ·)) (n : ℕ) :
    xs[n]?.bind (Table.number us) = ys[n]?.bind (Table.number vs) := by
  have p := Table.map_iff.mp l
  by_cases k : n < xs.length
  · have m := List.getElem?_eq_getElem k
    obtain ⟨y,t,e⟩ := Table.column p m
    have u := List.getElem?_idxOf (h (List.getElem_mem k))
    obtain ⟨z,v,o⟩ := Table.column (Table.map_iff.mp r) u
    obtain rfl := Option.some.inj (o.symm.trans e)
    rw [m,t,Option.bind_some,Option.bind_some,(Table.lookup i).mpr u,(Table.lookup j).mpr v]
  rw [List.getElem?_eq_none (le_of_not_gt k),List.getElem?_eq_none (p.length_eq ▸ le_of_not_gt k)]
  rfl

theorem reindex_natural (l : a.translate g f = some b) (r : c.translate g f = some d)
    (h : Extension a c) (i : Extension b d) : reindex a c = reindex b d := by
  obtain ⟨p,q⟩ := Named.Books.translated.mp l
  obtain ⟨u,v⟩ := Named.Books.translated.mp r
  funext n
  rw [reindex,reindex,(Table.map_iff.mp q).length_eq,(Table.map_iff.mp v).length_eq,
    slot q v h.old h.dst.old.order i.dst.old.order,slot p u h.high h.dst.high i.dst.high]

theorem relabel_natural (l : a.translate g f = some b) (r : c.translate g f = some d)
    (h : Extension a c) (i : Extension b d) : relabel a c = relabel b d := by
  funext x;rw [relabel,relabel,reindex_natural l r h i]

theorem remap_natural (h : RealHead w) (k : Increasing Y.score Y.score (Used w f))
    (e : rename f w = some z) (l : Extension (book w) c) (m : Extension (book z) d)
    (r : c.translate (rename f) f = some d) : remap c w = remap d z := by
  obtain ⟨_,p,_⟩ := R5ZRaiseGridY.read h
  obtain ⟨j,q,_⟩ := natural h k e p
  simp only [remap,p,q,Option.bind_eq_bind,Option.bind_some,relabel_natural j r l m]

theorem union_map (l : xs.mapM f = some ys) (r : us.mapM f = some vs) {as bs : Blocks}
    (a : ∀ x, x ∈ as ↔ x ∈ xs ∨ x ∈ us) (b : ∀ x, x ∈ bs ↔ x ∈ ys ∨ x ∈ vs)
    (i : as.Pairwise (· < ·)) (j : bs.Pairwise (· < ·)) (k : Named.Rising f as) :
    as.mapM f = some bs := by
  have p := Table.map_iff.mp l
  have q := Table.map_iff.mp r
  have image {x} (h : x ∈ as) : ∃ y ∈ bs, f x = some y := by
    rcases (a x).mp h with m|m
    · obtain ⟨_,t,u⟩ := Table.memberLeft p m;exact ⟨_,(b _).mpr (.inl t),u⟩
    obtain ⟨_,t,u⟩ := Table.memberLeft q m;exact ⟨_,(b _).mpr (.inr t),u⟩
  obtain ⟨cs,t⟩ := (Table.map_all (xs:=as) (f:=f)).mpr (fun x h => by
    obtain ⟨_,_,g⟩ := image h;exact ⟨_,g⟩)
  have g := Table.map_iff.mp t
  suffices cs = bs by rwa [←this]
  apply (k.target i g).eq_of_mem_iff j
  intro y
  constructor
  · intro m;obtain ⟨_,v,u⟩ := Table.memberRight g m
    obtain ⟨_,w,h⟩ := image v;rwa [Option.some.inj (u.symm.trans h)]
  intro m
  have pre : ∃ x ∈ as, f x = some y := by
    rcases (b y).mp m with n|n
    · obtain ⟨_,v,u⟩ := Table.memberRight p n;exact ⟨_,(a _).mpr (.inl v),u⟩
    obtain ⟨_,v,u⟩ := Table.memberRight q n;exact ⟨_,(a _).mpr (.inr v),u⟩
  obtain ⟨_,v,u⟩ := pre
  obtain ⟨_,w,h⟩ := Table.memberLeft g v;rwa [Option.some.inj (u.symm.trans h)]

end R5ZRaiseSelfY

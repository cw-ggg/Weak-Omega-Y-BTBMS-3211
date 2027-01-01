import R5ZTipCompressBT
import R5ZTipCompressY

namespace R5ZTipCompress
open R5Z.Cantor R5Z.Cantor.Named
open R5ZTipStruct (Tip Packet Grade Packed collect)
variable {X K : Type} [LinearOrder X] [LinearOrder K]
  {C : Codec X} {N : Names X} {m n : ℕ} {hs : List K} {s t : Named K X} {x y : X}
  {ts : List (Named K X)} {xs : List X} {key : Tip X → K} {as : List (Tip X)}
  {w : List (Packet X)} {F : Frame X} {zero body z : X}

theorem link_order (p : C.Ready N) (q : RawOrder N) (o : hs.Pairwise (· < ·))
    (a : Link C N m hs s x) (b : Link C N m hs t y) :
    Before s t ↔ x < y := by
  obtain ⟨u,h,v,r⟩ := a
  obtain ⟨u',h',v',r'⟩ := b
  obtain ⟨c,g,k,_⟩ := p.toCorrect.place v le_rfl
  obtain ⟨d,f,l,_⟩ := p.toCorrect.place v' le_rfl
  have ord : BookOrder C N (book C m hs) := ⟨p.toCorrect,q,old_valid p _ _,o⟩
  have e := ord.order h h' (by rw [old_len];exact v) (by rw [old_len];exact v')
  rw [old_len,← k,← l,q,Option.some.inj (g.symm.trans (r _ le_rfl)),
    Option.some.inj (f.symm.trans (r' _ le_rfl))] at e
  exact e

theorem link_eq (p : C.Ready N) (q : RawOrder N) (o : hs.Pairwise (· < ·))
    (a : Link C N m hs s x) (b : Link C N m hs t y) :
    s = t ↔ x = y := by
  constructor
  · rintro rfl
    obtain ⟨_,h,_,r⟩ := a
    obtain ⟨_,h',_,r'⟩ := b
    obtain rfl := h.unique h'
    exact Option.some.inj ((r _ le_rfl).symm.trans (r' _ le_rfl))
  rintro rfl
  rcases trichotomy s t with l|e|l
  · exact (lt_irrefl _ ((link_order p q o a b).mp l)).elim
  · exact e
  exact (lt_irrefl _ ((link_order p q o b a).mp l)).elim

theorem prices (p : C.Ready N) (q : RawOrder N) (o : as.Pairwise (fun a b => key a < key b))
    (e : List.Forall₂ (Link C N m (as.map key)) ts xs) :
    ts.length = xs.length ∧ ∀ i j (a : i < ts.length) (b : j < ts.length)
      (c : i < xs.length) (d : j < xs.length),
      (Before ts[i] ts[j] ↔ xs[i] < xs[j]) ∧ (ts[i] = ts[j] ↔ xs[i] = xs[j]) := by
  have u : (as.map key).Pairwise (· < ·) := List.pairwise_map.mpr o
  obtain ⟨l,h⟩ := List.forall₂_iff_get.mp e
  exact ⟨l,fun i j a b c d => ⟨link_order p q u (h i a c) (h j b d),link_eq p q u (h i a c) (h j b d)⟩⟩

omit [LinearOrder X] in
theorem positions (o : as.Pairwise (fun a b => key a < key b))
    {a b : Tip X} {i j : ℕ} (e : as[i]? = some a) (f : as[j]? = some b) :
    Table.number (as.map key) (key a) = some i ∧
    Table.number (as.map key) (key b) = some j ∧ (m+i < m+j ↔ key a < key b) := by
  have u : (as.map key).Pairwise (· < ·) := List.pairwise_map.mpr o
  have v : (as.map key)[i]? = some (key a) := by rw [List.getElem?_map,e]; rfl
  have w : (as.map key)[j]? = some (key b) := by rw [List.getElem?_map,f]; rfl
  exact ⟨(Table.lookup u).mpr v,(Table.lookup u).mpr w,
    Nat.add_lt_add_iff_left.trans (Table.lookup_lt u v w)⟩
end R5ZTipCompress

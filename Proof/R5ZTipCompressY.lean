import R5ZTipCompressLocal
import R5ZZoneYRun

namespace R5ZTipCompress.YSide
open R5ZZoneYRun R5Z.Letter
open R5Z.Cantor (Y Named Codec)
open R5ZTipStruct (Grade Tip Packet Packed)
variable {K : Type} [LinearOrder K] {key : Tip Word → K} {n m : ℕ} {d : Word}
  {ts : List (Named K Word)} {w : List (Packet Word)} {as : List (Tip Word)}

def encode (b : List ℤ) : Word := b.map Equiv.intEquivNat

def cell : ℤ → Cell
  | .ofNat i => .keep i
  | .negSucc i => .hole (i+1) [] []

def decode (b : Word) : Zones := b.map (cell ∘ Equiv.intEquivNat.symm)

theorem decode_encode (g : Zones) (s : Signed g)
    (e : ∀ i ds y, Cell.hole i ds y ∈ g → ds = []) (xs : Blocks) :
    refill (decode (encode (body g))) xs = refill g xs := by
  have h : decode (encode (body g)) = (body g).map cell := by
    simp [decode,encode,List.map_map,Function.comp_def]
  rw [h]
  clear h
  induction g generalizing xs with
  | nil => rfl
  | cons c g ih =>
    have j := ih (fun i ds y m => s i ds y (.tail _ m)) (fun i ds y m => e i ds y (.tail _ m))
    cases c with
    | keep x => exact congrArg (List.cons (Cell.keep x)) (j xs)
    | hole i ds y =>
      obtain rfl := e _ _ _ List.mem_cons_self
      have l := s _ _ _ List.mem_cons_self
      cases i with
      | zero => omega
      | succ i => exact congrArg (List.cons (Cell.hole (i+1) [] (xs.headD []))) (j xs.tail)

def frame : Frame Word where
  body x := encode (body (atHead false x))
  values := names
  install b vs :=
    let g := refill (decode b) vs
    if (values g).length = vs.length then some (dropBase (install g)) else none

theorem install_body (i : R5ZYZone.Internal d) (xs : Blocks) (l : (names d).length = xs.length) :
    frame.install (frame.body d) xs = some (replace d xs) := by
  have plain : ∀ m ds y, Cell.hole m ds y ∈ atHead false d → ds = [] := by
    obtain ⟨g,e,a,_⟩ := actual i false
    rw [e];simpa [front] using a.no_kids
  change (values (atHead false d)).length = xs.length at l
  simp only [frame,decode_encode _ (signed i false) plain,refill_values l,if_true];rfl

theorem packY (k : Grade) (i : R5ZYZone.Internal d) (a : Input Codec.words Y key n m [] w ts)
    (len : w.length = (names d).length) :
    ∃ h as, Packed (codec Codec.words frame key n) m k (frame.body d) w h as ∧
      as.Pairwise (fun x y => key x < key y) ∧ Codec.Native Y (names h) ∧
      (∀ x ∈ names h, Y.score x < R5Z.Cantor.Small.limit) ∧ [] ∉ names h ∧
      List.Forall₂ (Link Codec.words Y m (as.map key)) ts (names h) := by
  refine pack Codec.word_ready Named.words_order k a (fun _ => rfl) ?_
  intro xs q v g
  obtain ⟨_,j,r,_⟩ := ordinary i (q.trans len).symm v (fun _ m e => g (e ▸ m))
  exact ⟨_,install_body i xs (q.trans len).symm,congrArg encode j,r⟩

theorem unpackY (k : Grade) (u : R5ZYZone.Internal d)
    (demand : ∀ x ∈ names d, Y.score x < R5Z.Cantor.Small.limit ∧ (Codec.words.read x).budget + 1 ≤ n)
    (order : as.Pairwise (fun a b => key a < key b))
    (high : ∀ i, m ≤ i → (i ∈ (codec Codec.words frame key n).headLeaves d ↔ i < m+as.length)) :
    ∃ w, Packed (codec Codec.words frame key n) m k (frame.body d) w d as := by
  refine unpack Codec.word_ready k ⟨native_names u,demand⟩ ?_ order high
  rw [install_body u (frame.values d) rfl]
  change some (dropBase (install (refill (atHead false d) (values (atHead false d))))) = _
  rw [refill_same,show install (atHead false d) = fullHead d from install_ordinary u];rfl
end R5ZTipCompress.YSide

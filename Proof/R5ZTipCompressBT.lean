import R5ZTipCompressLocal
import R5ZZoneBTRun

namespace R5ZTipCompress.BT
open BTBMS BTBMS.Scan R5ZZoneBTRun
open R5Z.Cantor (B Named Codec)
open R5Z.Cantor.Small (limit)
open R5ZTipStruct (Grade Tip Packet Packed)
variable {K : Type} [LinearOrder K] {key : Tip Forest → K} {n m : ℕ} {d : Forest}
  {ts : List (Named K Forest)} {w : List (Packet Forest)} {as : List (Tip Forest)}

def encode (b : Body) : Forest := Tree.map Equiv.intEquivNat (.node b.cols)
def decode (x : Forest) : Body := ⟨(Tree.map Equiv.intEquivNat.symm x).cols⟩

theorem decode_encode (b : Body) : decode (encode b) = b := by
  rw [decode,encode,treeMap_map,Equiv.symm_comp_self,treeMap_id];rfl

def frame : Frame Forest where
  body x := encode (zones x).1
  values := values
  install b vs := (install false (decode b,vs.map plain)).map dropBase

theorem install_body (d : Forest) (xs : List Forest) :
    frame.install (frame.body d) xs = replace d xs := by
  simp only [frame,decode_encode,replace]

theorem packBT (k : Grade) (r : Regular d) (a : Input Codec.forests B key n m .empty w ts)
    (len : w.length = (values d).length) :
    ∃ h as, Packed (codec Codec.forests frame key n) m k (frame.body d) w h as ∧
      as.Pairwise (fun x y => key x < key y) ∧ Codec.Native B (values h) ∧
      (∀ x ∈ values h, B.score x < limit) ∧ Tree.empty ∉ values h ∧
      List.Forall₂ (Link Codec.forests B m (as.map key)) ts (values h) := by
  refine pack Codec.forest_ready Named.forests_order k a (fun _ => rfl) ?_
  intro xs q v g
  have good : Good xs := by
    intro x h
    obtain ⟨u,rfl⟩ := v x h
    exact native_pos u (fun e => g (e ▸ h))
  obtain ⟨y,j⟩ := r.again good (q.trans len)
  exact ⟨y,(install_body d xs).trans j.run,congrArg encode j.body,j.values⟩

theorem unpackBT (k : Grade) (u : R5ZSupportBT.Supplied d)
    (demand : ∀ x ∈ values d, B.score x < limit ∧ (Codec.forests.read x).budget + 1 ≤ n)
    (order : as.Pairwise (fun a b => key a < key b))
    (high : ∀ i, m ≤ i → (i ∈ (codec Codec.forests frame key n).headLeaves d ↔ i < m+as.length)) :
    ∃ w, Packed (codec Codec.forests frame key n) m k (frame.body d) w d as :=
  unpack Codec.forest_ready k ⟨native u,demand⟩ ((install_body d _).trans (identity u)) order high

end R5ZTipCompress.BT

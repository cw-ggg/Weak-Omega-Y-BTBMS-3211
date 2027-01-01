import R5ZTipCompressBudget

namespace R5ZTipCompress
open R5ZTipStruct
variable {X Y K : Type} [LinearOrder Y] [LinearOrder K]
  {D : R5Z.Cantor.Codec Y} {M : R5Z.Cantor.Names Y} {F : Frame Y} {key : Tip Y → K}
  {a : Codec X} {f : Pass X Y} {g : Pass Y X} {k : Grade} {m n r : ℕ}
  {x h : X} {w : List (Packet X)} {as : List (Tip X)} {z : Y} {bs : List (Tip Y)}
  {log : List (X × Y)}

/-- 单个偶头的两次实际调用。只要求本批子头和本次内头调用的局部等式。 -/
theorem even (p : D.Ready M) (src : Packed a m k x w h as)
    (go : batch (stage a (codec D F key n) f m r).convertTip as = some (log,bs))
    (undo : batch (stage (codec D F key n) a g m r).convertTip bs = some (log.map Prod.swap,as))
    (head : f.head h = some z) (back : g.head z = some h)
    (same : ∀ i, i ∈ a.headLeaves h ↔ i ∈ (codec D F key n).headLeaves z)
    (d : Entry D M n (F.values z)) (put : F.install (F.body z) (F.values z) = some z)
    (o : bs.Pairwise (fun s t => key s < key t)) :
    ∃ v, Packed (codec D F key n) m k (F.body z) v z bs ∧
      (stage a (codec D F key n) f m (r+1)).convertTip (.even k x w) =
        some (log ++ [(h,z)],.even k (F.body z) v) ∧
      (stage (codec D F key n) a g m (r+1)).convertTip (.even k (F.body z) v) =
        some (log.map Prod.swap ++ [(z,h)],.even k x w) := by
  have len : bs.length = as.length := by
    clear src undo o
    induction as generalizing log bs with
    | nil => rw [batch_nil] at go;cases go;rfl
    | cons t l ih =>
      obtain ⟨_,_,_,_,_,u,rfl,rfl⟩ := unbatch go
      rw [List.length_cons,List.length_cons,ih u]
  have high (i) (l : m ≤ i) : i ∈ (codec D F key n).headLeaves z ↔ i < m + bs.length := by
    rw [len,← same i,src.high i l]
  obtain ⟨v,dst⟩ := unpack p k d put o high
  refine ⟨v,dst,?_,?_⟩
  · change tipStep a (codec D F key n) f m (stage a (codec D F key n) f m r) (.even k x w) = _
    simp [tipStep,seq,src.read,go,head,dst.write]
  change tipStep (codec D F key n) a g m (stage (codec D F key n) a g m r) (.even k (F.body z) v) = _
  simp [tipStep,seq,dst.read,undo,back,src.write]
end R5ZTipCompress

import R5ZRaiseSelfYJoint

/-! 允许上层单字本身带有空档。比较双方按各自实际支撑所作的压名。 -/
set_option maxHeartbeats 1800000
namespace R5ZRaiseSelfY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZStableY R5ZRaiseJointY
open R5Z.Cantor.Codec (words words_ok word_ready)
open R5Z.Letter (Word Blocks)
variable {w d x : Word} {bs : Blocks} {c : Books}

theorem same_compress (a : RealHead w) (i : R5ZYZone.Internal d) (eq : compress d = compress w) :
    RealHead d ∧ stable d = stable w ∧ rank d = rank w := by
  obtain ⟨z,r,_,_,_,_,u⟩ := compressed i
  have p := (Queries.Reletter.indexed words_ok (word_ready.valid (native_names i))).reverse
    (aligned i (lower_increasing i) r) (r:=words.high (supportLeaves d)) (by
      intro x m y h
      have k := Queries.Reletter.restore words_ok m
      change words.low (words.directory (names d)) x = some y at h
      rw [h,Option.bind_some] at k;exact k)
  obtain ⟨j,_,_,t,s⟩ := renamed_rank a (lower_increasing a.1) (eq.symm.trans r)
  obtain ⟨b,_,_,v,g⟩ := renamed_rank j (R5ZReletterY.increasing p) u
  exact ⟨b,g.trans s,v.trans t⟩

theorem self_iff_compress (a : RealHead w) : stable w = true ↔
    ∃ d, promote w = some (book w,[d]) ∧ compress d = compress w := by
  constructor
  · intro s
    obtain ⟨d,h,p⟩ := (stable_compress a).mp s
    exact ⟨_,p,(compress_natural a (lower_increasing a.1) h).symm⟩
  rintro ⟨d,p,q⟩
  have i := (R5ZRaiseHighY.image_iff.mp ⟨_,a,p⟩).1
  obtain ⟨r,_,k⟩ := same_compress a (i d List.mem_cons_self) q
  exact R5ZStableY.singleton a p r k

theorem stable_fixed (a : RealHead w) (s : stable w = true) (p : compress w = some d) :
    compress d = some d ∧ promote d = some (book d,[d]) := by
  have j := (compress_natural a (lower_increasing a.1) p).symm.trans p
  obtain ⟨i,_,_,_,k⟩ := renamed_rank a (lower_increasing a.1) p
  exact ⟨j,(literalSelf i).mpr ⟨k.trans s,j⟩⟩

theorem stable_raised (r : Raised c w bs) (s : stable w = true) :
    ∃ d, bs = [d] ∧ rename (words.low c.old) w = some d ∧ RealHead d ∧
      stable d = true ∧ visible d = visible w ∧ bit d = bit w ∧ rank d = rank w ∧
      compress d = compress w ∧ rename (words.high c.old) d = some w := by
  obtain ⟨d,h,p⟩ := (raised_iff r).mp s
  have k := R5ZRenameY.restrict (w:=w) (f:=words.low c.old) (R5ZRaiseGridY.low_order r.ext.dst) (fun _ _ g => g.2)
  obtain ⟨i,v,b,t,q⟩ := renamed_rank r.head k p
  refine ⟨_,h,p,i,q.trans s,v,b,t,(compress_natural r.head k p).symm,R5ZZoneYRun.inverse r.head.1 k p ?_⟩
  rintro x _ ⟨_,a⟩
  obtain ⟨j,g,rfl⟩ := Option.map_eq_some_iff.mp a
  rw [Codec.high,words_ok.index,Option.bind_some];exact (Table.lookup r.ext.dst.old.order).mp g

theorem raised_iff_compress (r : Raised c w bs) : stable w = true ↔
    ∃ d, bs = [d] ∧ compress d = compress w := by
  constructor
  · intro s
    obtain ⟨_,h,_,_,_,_,_,_,q,_⟩ := stable_raised r s
    exact ⟨_,h,q⟩
  rintro ⟨d,rfl,q⟩
  obtain ⟨j,_,v⟩ := same_compress r.head (r.internal d List.mem_cons_self) q
  obtain ⟨_,p,_⟩ := R5ZRaiseGridY.read r.head
  obtain ⟨i,m⟩ := raised_reindex r p
  by_contra n
  have k := reindex_drop r.head (Bool.eq_false_iff.mpr n) p i m (h:=d)
    (.inr ⟨_,List.mem_cons_self,by rw [head_only j];simp⟩)
  exact k.2.ne v

end R5ZRaiseSelfY

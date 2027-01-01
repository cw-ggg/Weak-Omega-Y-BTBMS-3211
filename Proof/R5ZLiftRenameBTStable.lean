import R5ZCantorLiftLayer
import R5ZStableBTImage

/-! 普通侧的单字母稳定判据。只用实际生成的字母具有有限支撑。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZLiftRenameBT
open BTBMS R5ZFan R5ZSupportBT R5ZZoneBTRun R5ZRaisedBT R5ZRaiseDescBT
open R5Z.Cantor (Named Codec)
open R5Z.Cantor.Queries.LiftRun
open R5ZTreeBT (book packet packets)
open R5ZStableBT (stable_iff encodeHead)
variable {x d : Forest} {b : BBook} {w : List Forest}

theorem empty_high_iff (u : Supplied x) : (book x).high = [] ↔ ClearPairs x.cols.tail := by
  refine ⟨fun h => ?_,fun c => (R5ZStableBT.books u c).2⟩
  apply clearOfNone (s:=[none,some 0]) (n:=1)
  rintro e ⟨l,m,k⟩
  have t : l ∈ (lifted x).2 := m
  have no : ∀ a, a ∉ Named.heads (packet l) := by
    intro a j
    have q := (Named.covers Codec.forest_ready (R5ZTreeBT.input_packets u)).high a
    have mem : a ∈ (book x).high := q.mpr (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem t,j⟩)
    rw [h] at mem;contradiction
  obtain ⟨ls,v⟩ := l
  cases ls with
  | nil => contradiction
  | cons z ls =>
    have p := (R5ZTreeBT.supplied_packets u t).2.1 z (.head _)
    rw [R5ZTreeBT.packet_cons p.1] at no
    exact no _ (.head _)

theorem stable_raise_iff (u : RealHead x) (p : bRun.raise x = some (b,w)) :
    bRun.stable x = true ↔ b.high = [] ∧ ∃ d, w = [d] ∧ RealHead d ∧ bRun.stable d = true := by
  obtain ⟨y,g,a⟩ := raise u.1
  change upB x = some (b,w) at p
  rw [upB,word,g,Option.map_some,Option.map_some] at p
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj p)
  constructor
  · intro s
    have r := stable_iff.mp s
    obtain ⟨e,_,h,v,k,_⟩ := R5ZStableBT.stable_run u r
    exact ⟨(empty_high_iff u.1).mpr r.2.2.2,e,Option.some.inj
      ((encode_iff.mpr ⟨u,y,g,R5ZRaiseNativeBT.interior a u,rfl⟩).symm.trans h),v,stable_iff.mpr k⟩
  rintro ⟨z,d,e,r,s⟩
  have fin : R5ZRenameBT.FiniteLeaves d := by
    intro t m
    rw [← support_exact] at m
    exact R5ZRaiseTagsBT.directory a _ (R5ZRaiseTagsBT.letter a u (by rw [e];simp) m)
  obtain ⟨_,_,_,_,_,j,_,h,_⟩ := R5ZStableBT.entry r s fin
  have q := (R5ZRaiseNativeBT.read a u).2
  rw [e,j] at q
  have eq : encodeHead y = d := q ▸ h
  apply stable_iff.mpr
  apply (R5ZStableBT.aligned_stable (R5ZStableBT.raised_align a ((empty_high_iff u.1).mp z))).mpr
  rw [eq];exact stable_iff.mp s
end R5ZLiftRenameBT

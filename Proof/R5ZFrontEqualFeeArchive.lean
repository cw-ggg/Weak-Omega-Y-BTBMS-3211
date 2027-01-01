import R5ZFrontEqualFeeJoint
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
namespace R5ZFrontEqualFee.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
open R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistEntry
open R5Z.HistStart.Bare (bar fee)
open R5ZStableManyBT R5ZStableProtectBT
variable {x n k m : ℕ} {A R T : Stack} {b : Column} {D E : Forest} {s : List Key} {L : List Patch}
variable {M : List Patch}

/-- 每笔都耗尽旧段时，可只按实际改写键还原，不需要静止键或假设中间表相同。 -/
theorem replay (run : execute A b D = some L) (tr : Trace A b D L)
    (all : ∀ t ∈ L, t.result A.length = t.new) :
    Descend A b (finalBody A.length D L) (L.map Patch.fee) D := by
  have ord := strict_log tr
  refine R5ZStableManyBT.expand (reversible run tr all) ord (List.pairwise_map.mpr ord) ⟨?_,?_⟩
  · intro t m;exact List.mem_map_of_mem m
  intro s m off
  obtain ⟨t,v,e⟩ := List.mem_map.mp m
  exact (off t v e).elim

theorem determined (p : execute A b D = some L) (q : execute A b E = some M)
    (a : Trace A b D L) (c : Trace A b E M)
    (d : ∀ t ∈ L, t.result A.length = t.new) (e : ∀ t ∈ M, t.result A.length = t.new)
    (keys : ∀ s, s ∈ L.map Patch.fee ↔ s ∈ M.map Patch.fee)
    (last : finalBody A.length D L = finalBody A.length E M) : D = E := by
  have x := replay p a d
  have eq : L.map Patch.fee = M.map Patch.fee :=
    List.Pairwise.eq_of_mem_iff (List.pairwise_map.mpr (strict_log a)) (List.pairwise_map.mpr (strict_log c)) keys
  rw [eq,last] at x
  exact descend_unique x (replay q c e)

def Keys (k : ℕ) (L : List Patch) :=
  ∀ s, s ∈ L.map Patch.fee ↔ ∃ j < k, s = fee (j+3)

def Archive (k : ℕ) (R : Stack) := ∃ L, execute [] [] (forest R) = some L ∧
  Trace [] [] (forest R) L ∧ (∀ t ∈ L, t.result 0 = t.new) ∧ Keys k L ∧
  finalBody 0 (forest R) L = source k

theorem keys_of_full (f : Full 0 k L) : Keys k L := by
  intro s
  constructor
  · intro m
    obtain ⟨t,v,rfl⟩ := List.mem_map.mp m
    obtain ⟨j,_,l,e,_⟩ := f.2.1 t v
    exact ⟨j,by omega,e⟩
  rintro ⟨j,l,rfl⟩
  obtain ⟨t,m,e,_⟩ := f.2.2 j (by omega) (by omega)
  exact List.mem_map.mpr ⟨t,m,e⟩

theorem archive (a : Blocks 0 0 (k+1) R) : Archive k R := by
  obtain ⟨_,_,_,_,L,p,f,u,_,_,last,_⟩ := a.roundTrip
  refine ⟨L,p,f.trace,?_,keys_of_full u,last⟩
  intro t m
  obtain ⟨_,_,_,h⟩ := u.2.1 t m
  exact h.2.2.1

/-- 从末表、实写键集与耗尽记录识别初表，无须先给各笔 `kept`、`new` 或 `trial` 的列形。 -/
theorem archive_iff : Archive k R ↔ Blocks 0 0 (k+1) R := by
  refine ⟨?_,archive⟩
  rintro ⟨L,p,a,d,u,g⟩
  obtain ⟨T,h⟩ := existsBlocks 0 0 (k+1)
  obtain ⟨M,q,c,e,v,j⟩ := archive h
  have eq := determined p q a c d e (fun s => (u s).trans (v s).symm) (g.trans j.symm)
  rw [Tree.node.inj eq];exact h

/-- 每种冠宽都来自实写，逐个给出冠宽 3 到 k+2。 -/
theorem widths (a : Archive k R) (run : execute [] [] (forest R) = some L) :
    L.length = k ∧ ∀ j < k, ∃ t ∈ L, t.kept = [leaf 0] ∧
      (R5Z.History.crown 0 [] t.fee t.kept).length = j+3 := by
  obtain ⟨_,_,_,_,M,p,_,f,_⟩ := (archive_iff.mp a).roundTrip
  obtain rfl := Option.some.inj (p.symm.trans run)
  refine ⟨f.1,?_⟩
  intro j l
  obtain ⟨t,m,e,h,_⟩ := f.2.2 j (by omega) (by omega)
  exact ⟨t,m,h,by rw [e,h,leafCrown,bar,List.length_replicate]⟩

open R5ZTipOrder (Same)

theorem compare (a : Archive k R) (b : Archive m T) :
    Same (· < ·) (· < ·) (head k) (head m) (table R) (table T) :=
  same (archive_iff.mp a) (archive_iff.mp b)

open R5ZStableBT (encodeHead decodeHead)
open R5ZSelfPacketBT (ReadBT readBT writeBT)
open R5ZStableInflate (BTree)
open R5ZTipOrder (forestLT ordinary)
variable {X Y K : Forest} {r s : List BTree} {fuel : ℕ}

theorem recovered (a : Archive k R) (d : Deflate (table R) E) (e : encodeHead E = X) :
    X = head k ∧ Branch X (table R) := by
  have h := result (archive_iff.mp a)
  have x := (h.2.2 _).mp ⟨_,d,e⟩
  rw [x]
  exact ⟨rfl,.inr ⟨⟨k,rfl⟩,(h.1 _).mpr rfl⟩⟩

theorem from_log (a : Archive k R) (d : Deflate (table R) E) (e : encodeHead E = X)
    (img : ∃ L, ReadBT L r) (wr : writeBT fuel r = some (table R))
    (b : Branch Y K) (rd : readBT K = some s) :
    Same (· < ·) (forestLT ordinary) X Y r s :=
  joint_packets (recovered a d e).2 b img wr rd

end R5ZFrontEqualFee.History

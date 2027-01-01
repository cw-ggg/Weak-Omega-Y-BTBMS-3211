import R5ZFrontEqualFeeTop
import R5ZFrontOrdinaryOrder
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZFrontEqualFee
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.PhysBT
open R5ZFrontOrdinaryOrder
open R5ZSelfPassBT (inflate deflate inflateHead deflateHead inverse inverse_head head_in checked_spec)
open R5ZStableBT (encodeHead decodeHead)
open R5ZTipOrder (Same ordinary forestLT)
open R5ZStableInflate (BTree)
open R5ZSelfPacketBT (ReadBT readBT writeBT readBT_spec)
variable {E F J K X Y : Forest} {r s : List BTree} {fuel : ℕ}

/-- 无须事先给出解头形状、首价或冠宽。 -/
theorem shape (run : inflate E = some J) : (∃ k u, E = original k u) ∧ width J = 2 := by
  simp only [inflate,Option.bind_eq_bind,Option.bind_eq_some_iff,checked_spec] at run
  obtain ⟨_,⟨x,_⟩,_,⟨y,_⟩,z,_⟩ := run
  exact ⟨origin x,forward_width x y z⟩

theorem rows (run : inflate E = some J) : ∃ A C,
    E = forest ([]::A) ∧ J = forest ([]::C) ∧ Rows (transfer 2) A C := by
  obtain ⟨⟨k,u,rfl⟩,w⟩ := shape run
  obtain ⟨C,y,p⟩ := three run w
  exact ⟨_,C,rfl,y,p⟩

theorem raw (a : inflate E = some J) (b : inflate F = some K) :
    Same (· < ·) (· < ·) E F J K := by
  obtain ⟨A,C,rfl,rfl,p⟩ := rows a
  obtain ⟨B,D,rfl,rfl,q⟩ := rows b
  apply Same.linear <;> rw [root_lt,root_lt]
  · exact (p.lt q).symm
  exact (q.lt p).symm

theorem encoded (a : inflate E = some J) (b : inflate F = some K) :
    Same (· < ·) (· < ·) (encodeHead E) (encodeHead F) J K := by
  obtain ⟨A,C,rfl,rfl,p⟩ := rows a
  obtain ⟨B,D,rfl,rfl,q⟩ := rows b
  apply Same.linear <;> rw [enc_lt,root_lt]
  · exact (p.lt q).symm
  exact (q.lt p).symm

/-- 头层实物比较只用正反执行，不要求候选有任何许可或读图。 -/
theorem heads (x : deflateHead J = some X) (y : inflateHead Y = some K) :
    Same (· < ·) (· < ·) X Y J K := by
  obtain ⟨_,a,w⟩ := head_in.mp (inverse_head.mpr x)
  obtain ⟨_,b,v⟩ := head_in.mp y
  exact a ▸ b ▸ encoded w v

theorem physical (img : ∃ L, ReadBT L r) (wr : writeBT fuel r = some J)
    (x : deflate J = some E) (y : inflate F = some K) (rd : readBT K = some s) :
    Same (· < ·) (forestLT ordinary) (encodeHead E) (encodeHead F) r s := by
  have p := encoded (inverse.mpr x) y
  have q := write_read img wr rd
  exact ⟨p.1.trans q.1,p.2.trans q.2⟩

/-- 写出并成功撤回的可读候选，直接供给原号名次键的 `Match`。 -/
theorem matched (img : ∃ L, ReadBT L r) (wr : writeBT fuel r = some J)
    (x : deflateHead J = some X) (y : inflateHead Y = some K) (rd : readBT K = some s) :
    Match X Y r s := by
  obtain ⟨_,a,w⟩ := head_in.mp (inverse_head.mpr x)
  obtain ⟨_,b,v⟩ := head_in.mp y
  obtain ⟨A,C,g,h,p⟩ := rows w
  obtain ⟨B,D,l,m,q⟩ := rows v
  subst J K
  rw [g] at a;rw [l] at b
  exact ⟨transfer 2,candidate img wr a.symm p,B,D,b.symm,q,readBT_spec.mp rd⟩

theorem candidate_read (img : ∃ L, ReadBT L r)
    (wr : (writeBT fuel r).bind deflateHead = some X)
    (rd : (inflateHead Y).bind readBT = some s) :
    Same (· < ·) (forestLT ordinary) X Y r s := by
  obtain ⟨_,w,x⟩ := Option.bind_eq_some_iff.mp wr
  obtain ⟨_,y,d⟩ := Option.bind_eq_some_iff.mp rd
  exact (matched img w x y d).same

end R5ZFrontEqualFee

import R5ZStableCrownBTPacket
set_option maxHeartbeats 1800000
namespace R5ZStableCrownBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5ZStableInflate
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {d D W V J H K : Forest} {s : List Key} {R P T B : Stack} {a c l : Column} {z p q x : ℕ}
open R5ZStableBT (decodeHead stable decode_std)
open R5ZStableBT (encodeHead original_run stable_iff)
open R5ZStableInflate.Pure
variable {ts us : List BTree}

def ReadHead (d : Forest) (ts : List BTree) : Prop := ∃ J, Inflate (decodeHead d) J ∧ ReadBT J ts

def BackHead (ts : List BTree) (d : Forest) : Prop :=
  ∃ J E, WriteBT ts J ∧ Deflate J E ∧ encodeHead E = d

theorem recovered (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (r : ReadHead d ts) : (∀ us, ReadHead d us ↔ us = ts) ∧ (∀ E, BackHead ts E ↔ E = d) := by
  obtain ⟨J,i,a⟩ := r
  have g := forward u h f i
  constructor
  · intro us;constructor
    · rintro ⟨K,j,b⟩
      obtain rfl := (first_apply u h f).unique i.1 j.1
      exact b.2.1.unique a.2.1
    rintro rfl;exact ⟨J,i,a⟩
  have eq := (original_run u.1 (stable_iff.mp h).2.2.2).2.2.1
  intro E;constructor
  · rintro ⟨K,F,w,b,rfl⟩
    obtain rfl := (read_write a _).mp w
    rw [undo_unique b.2.2.2.2 g.2.2.2.2,eq]
  rintro rfl;exact ⟨J,_,(read_write a _).mpr rfl,g,eq⟩

/-- 具体实头的两个奇头，首价各为一个双宿主，子层另有空价。 -/
def PurePacket (ts : List BTree) : Prop :=
  let e : BPacket := .mk [] Tree.empty
  let delta : BPacket := .mk [.mk .dual e] Tree.empty
  ts = [.mk (.odd 0 [(0,delta)] [.mk (.odd 1 [(1,delta),(1,e)] []) e]) e]

theorem pure_read (p : PurePacket ts) : ReadBT output ts := by
  unfold PurePacket at p
  dsimp only at p;subst ts
  refine ⟨rfl,?_,?_⟩
  · refine .node (B:=[high 1]) (S:=[]) (.zero (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) rfl (.cons ⟨by decide +kernel,rfl,rfl,rfl⟩ .nil) rfl rfl ?_ ?_ (by simp [Lower]) .nil
    · refine .node (B:=[]) (S:=[]) (.zero (by decide +kernel)) (by decide +kernel)
        (by decide +kernel) rfl ?_ rfl rfl .nil (by simp [R5ZStableInflate.Higher]) (by simp [Lower]) .nil
      exact .cons ⟨by decide +kernel,rfl,rfl,rfl⟩ (.cons ⟨by decide +kernel,rfl,rfl,rfl⟩ .nil)
    intro t m tip low eq
    rw [List.mem_singleton.mp m] at eq;cases eq;decide
  intro t m tip low eq
  rw [List.mem_singleton.mp m] at eq;cases eq;rfl

theorem pure_roundtrip : RealHead name ∧ stable name = true ∧ FiniteLeaves name ∧
    output ≠ decodeHead name ∧ ∃! ts, PurePacket ts ∧ ReadHead name ts ∧
      (∀ us, ReadHead name us ↔ us = ts) ∧ (∀ E, BackHead ts E ↔ E = name) := by
  have one : ∃ ts, PurePacket ts := ⟨_,rfl⟩
  obtain ⟨ts,p⟩ := one
  have r : ReadHead name ts := ⟨_,pure_three.1,pure_read p⟩
  have k := recovered real_name stable_name finite_name r
  exact ⟨real_name,stable_name,finite_name,changed.2.1,ts,⟨p,r,k⟩,fun _ m => (k.1 _).mp m.2.1⟩
end R5ZStableCrownBT

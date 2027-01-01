import R5ZStableInflateUnique

/-! 读出的实际 Tip，所有付款与空尾。 -/
set_option maxHeartbeats 1700000
namespace R5ZStableInflate
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
variable {R : Stack} {x n k : ℕ} {ts : List BTree}

inductive Spine : ℕ → ℕ → List BTree → Prop where
  | nil {x : ℕ} : Spine x 0 []
  | cons {x k : ℕ} {ts : List BTree} : Spine (x+1) k ts → Spine x (k+1)
      [.mk (.odd x (List.replicate (x+1) (x,.mk [] Tree.empty)) ts) (.mk [] Tree.empty)]

theorem spine (a : Ladder x x R) (b : Reads x R ts) : Spine x R.length ts := by
  induction R generalizing x ts with
  | nil => cases b;exact .nil
  | cons c R ih =>
    cases a with
    | step u =>
      generalize e : bar x (x+3)::R = T at b
      cases b with
      | nil => contradiction
      | @child _ j Y T r us _ _ i _ p t _ =>
        obtain ⟨ee,rfl⟩ := List.cons.inj e
        have l : bar x (x+3) = bar x 2 ++ bar x (x+1) := by
          rw [bar,bar,bar,List.replicate_append_replicate,show 2+(x+1)=x+3 by omega]
        have w := List.append_cancel_left (ee.symm.trans l)
        rw [index_last] at i
        subst j
        rw [w,bar,List.map_replicate,active] at p
        simp only [index_last] at p
        rw [p];exact .cons (ih u t)

theorem Spine.leaves (u : Spine x k ts) (leaves : Forest → List ℕ) (e : leaves Tree.empty = []) :
    ∀ t ∈ ts, t.support leaves = [] := by
  induction u with
  | nil => simp
  | cons _ ih =>
    intro t m
    obtain rfl := List.mem_singleton.mp m
    simp [R5ZTipStruct.Tree.support,R5ZTipStruct.Tip.support,R5ZTipStruct.chargeSupport,
      R5ZTipStruct.Packet.support,e,List.flatten_eq_nil_iff]
    exact ih

theorem Spine.size {j : ℕ} (a : Spine x k ts) (b : Spine x j ts) : k = j := by
  induction a generalizing j with
  | nil => cases b;rfl
  | cons _ ih => cases b with | cons t => rw [ih t]

theorem classified {J : Forest} (k : ℕ) : Inflate (decodeHead (letter k)) J ↔
    ∃ R, J = forest ([]::R) ∧ Ladder 0 0 R ∧ R.length = k+1 := by
  constructor
  · intro a
    obtain ⟨T,u,h⟩ := exists_ladder 0 0 (k+1)
    exact ⟨_,inflate_once a (inflate u h),u,h⟩
  rintro ⟨_,rfl,u,h⟩;exact inflate u h

/-- 两个分支图只连接同侧的入口和出口。 -/
def ReadHead (d : Forest) (ts : List BTree) := ∃ J, Inflate (decodeHead d) J ∧ ReadBT J ts

def BackHead (ts : List BTree) (d : Forest) :=
  ∃ J E L, WriteBT ts J ∧ Deflate J E L ∧ encodeHead E = d

theorem read_size (u : ReadHead (letter k) ts) : Spine 0 (k+1) ts := by
  obtain ⟨J,v,w⟩ := u
  obtain ⟨R,rfl,h,l⟩ := (classified k).mp v
  rw [← l];exact spine h w.2.1

end R5ZStableInflate

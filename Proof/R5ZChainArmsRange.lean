import R5ZChainArmsMany

/-! 每个待比较的第三重入口，其实际局部后裔中的内行价都必有无限多个。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Zero (arm arm_size)
variable {A : Table} {n m k : ℕ} {F : Table → Count → Prop} {p : Count}

def within (A : Table) (F : Table → Count → Prop) (B : Table) (p : Count) :=
  F B p ∧ Relation.ReflTransGen (Edge 4) B A

theorem Counting.restrict (y : Counting F) (A : Table) : Counting (within A F) := by
  constructor
  · rintro T p x ⟨e,g⟩ w l
    obtain ⟨s,f,z⟩ := y.trim e w l
    exact ⟨s,⟨f,g.head (.take w l)⟩,z⟩
  rintro T p x h a ⟨e,g⟩ w q l n
  obtain ⟨s,f,z⟩ := y.step e w q l n
  exact ⟨s,⟨f,g.head (term_step q w l _)⟩,z⟩

theorem Counting.arm (y : Counting F) (h : F (board (arm n)) p) : (Used F).Infinite := by
  induction n generalizing p with
  | zero => exact y.infinite h
  | succ n ih =>
    obtain ⟨s,e,_⟩ := y.take h (by omega : 4 ≤ 7+n*2) (by rw [arm_size];omega)
    rw [arm_cut] at e;exact ih e

theorem Counting.unbounded (y : Counting F) (h : F (board (third (n+1) m (k+1))) p) :
    (Used (within (board (third (n+1) m (k+1))) F)).Infinite := by
  let A := board (third (n+1) m (k+1))
  have e : within A F A p := ⟨h,.refl⟩
  obtain ⟨s,f,_⟩ := (y.restrict A).take e (by omega : 4 ≤ 7+n*2)
    (by unfold A;rw [third_size];unfold size;omega)
  unfold A at f;rw [third_pre] at f
  exact (y.restrict A).arm f
end R5ZChainArms

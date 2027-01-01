import R5ZFeeStarGate
/-! §7.3 已收下的一棵。stop 是跳过私段后的真实位置，末界用底树判定。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY Fee OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {x q d i j m n : ℕ} {g h H P : Addr} {a b : Row}
local notation "μ" => push q d

/-- 两个满接分支合写。真末次在同组，达到组顶时恰停在组顶。 -/
def Owner (A : Table) (i x : ℕ) (l : Addr) := Direct A i x ∧
  ∃ H, main A x l = some H ∧ ¬ Continued A x H ∧ l.q = i

theorem owner_iff : Owner A i x h ↔ Direct A i x ∧
    ∃ H, LastPaid A x i H ∧ 0 < H.deg ∧ low H i = h ∧ h.q = i := by
  constructor
  · rintro ⟨r,H,u,t,e⟩
    obtain ⟨v,z,y⟩ := (main_some.mp u).1
    rw [e] at v y
    exact ⟨r,H,⟨v,fun ⦃_ _⦄ k => le_of_not_gt fun a => t ⟨_,_,a,k⟩⟩,z,y,e⟩
  rintro ⟨r,H,v,z,y,e⟩
  refine ⟨r,H,main_some.mpr ⟨?_,fun _ f => v.high f.1.1⟩,?_,e⟩
  · rw [Issued,e];exact ⟨v.paid,z,y⟩
  rintro ⟨_,_,a,k⟩;exact a.not_ge (v.high k)

theorem owner_band (p : LastPaid A i m H) : Owner A i x (H.tip i 0) ↔ Direct A i x ∧
    ∃ h, LastPaid A x i h ∧ 0 < h.deg ∧ H.tip i 0 ≤ h ∧ h ≤ H := by
  rw [owner_iff]
  refine and_congr_right fun _ => exists_congr fun h => and_congr_right fun k => and_congr_right fun z => ?_
  constructor
  · rintro ⟨e,_⟩
    rcases issued_cases (A:=A) (i:=x) (q:=i) (P:=H) (h:=h) ⟨k.paid,z,e⟩ with a|a
    · rw [a];exact ⟨(Addr.tip_lt _ _ _).le,le_rfl⟩
    rw [a];exact ⟨(Addr.tip_right _ _ z).le,(Addr.tip_lt _ _ _).le⟩
  rintro ⟨l,u⟩
  refine ⟨?_,rfl⟩
  rcases u.eq_or_lt with y|y
  · subst h
    rw [Fee.low.eq_def,if_pos ((Table.loc p.paid.1).root.trans_lt (Table.lt p.paid.1))]
  rw [(group_tip p k.paid.1 l y).1];simp [Fee.low]

theorem owner_map (s : A.Slide B q d n) (l : x < n) (v : q < x) (u : h ≠ .sky)
    (z : h.deg = 0) : Owner B (μ i) (x+d) (h.map (μ)) ↔ Owner A i x h := by
  rw [Owner,Owner,direct s l v,main_move s l v u z,Addr.q_map u]
  refine and_congr_right fun _ => ?_
  cases m : main A x h with
  | none => simp
  | some H => simp [continues s l v,(pushMono q d).injective.eq_iff]

/-- 在真实进入点测试一次。主发出没有公开后体当且仅当 stop 已退出。 -/
def Spent (A : Table) (plus : ℕ → Prop) (stop : ℕ → ℕ) (x : ℕ) :=
  ¬ plus x ∧ ¬ Inside A x (stop x)

def Full (A : Table) (stop : ℕ → ℕ) (i x : ℕ) (H : Addr) :=
  stop i = x ∧ Owner A i x (H.tip i 0)

/-- 旧发出者整树在紧前位结束，后一位以同一个低地址新发。 -/
def Loan (A : Table) (i x : ℕ) (h : Addr) :=
  (∃ m, LastPaid A x m h) ∧ h.deg = 0 ∧
  (∃ j, Scope A i j x ∧ main A j h ≠ none ∧ j ≠ x ∧ ¬ Inside A j (x+1)) ∧ Owner A i (x+1) h

theorem full_move (s : A.Slide B q d n) (l : x < n) (v : q < x) (u : q ≤ i)
    {stop stop' : ℕ → ℕ} (m : stop' (i+d) = stop i+d) :
    Full B stop' (i+d) (x+d) (H.map (μ)) ↔ Full A stop i x H := by
  have e := owner_map s l v (i:=i) (h:=H.tip i 0) (by simp) rfl
  rw [Addr.map_tip,push_right u] at e
  rw [Full,Full,m,Nat.add_right_cancel_iff,e]

theorem spent_move (s : A.Slide B q d n) (a : A.n = n) (b : B.n = n+d) (v : q < x)
    {plus plus' : ℕ → Prop} {stop stop' : ℕ → ℕ} (t : x < stop x)
    (y : plus' (x+d) ↔ plus x) (m : stop' (x+d) = stop x+d) :
    Spent B plus' stop' (x+d) ↔ Spent A plus stop x := by
  rw [Spent,Spent,y,m,Inside,Inside,Nat.add_right_cancel_iff]
  by_cases k : stop x < n
  · have h := below s k (v.trans t) x
    rw [push_right v.le] at h
    rw [h]
  have f : ¬ A.BelowCol x (stop x) := by rintro ⟨_,p⟩;exact k ((Table.bound p).trans_eq a)
  have g : ¬ B.BelowCol (x+d) (stop x+d) := by rintro ⟨_,p⟩;have := Table.bound p;omega
  simp only [f,g]
end R5Z.Failure.FeeStar

import R5ZFeeQuiet
/-! §7.1、§10.5 未满与首支撑。先读真实副列首后裔的次行父，再查第一棵重树的外号。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale
open Failure
noncomputable section
variable {A B : Table} {H g : Addr} {r m q j d x i : ℕ}
  {γ β ν : Type} {a : Heavy γ β ν} {s : Material γ β ν} {plus : ℕ → Prop}

def witness (A : Table) (r : ℕ) (H : Addr) (i : ℕ) :=
  A ground (r+1) (r+2) ∧ A (initial H r) r (r+2) ∧ A ground (r+2) (r+3) ∧
    ∃ h, ground < h ∧ A h i (r+3)

def label (a : Heavy γ β ν) := (ofLex (ofLex (head a)).1).1

/-- 实际头序允许同号的空、非空两种标记。只需第一片所用最晚次行父。 -/
structure Labels (A : Table) (r : ℕ) (H : Addr) (s : Material γ β ν) : Prop where
  origin : ∀ a V, (ofLex s).1 = a :: V → ∃ i, witness A r H i ∧ label a < 2*(i+1)
  highest : ∀ i, witness A r H i → ∃ a V, (ofLex s).1 = a :: V ∧ 2*i ≤ label a

theorem Labels.late (k : Labels A r H s) : Late q s ↔ ∃ i, q ≤ i ∧ witness A r H i := by
  constructor
  · rintro ⟨a,V,t,y⟩
    obtain ⟨i,b,l⟩ := k.origin a V t
    change 2*q ≤ label a at y
    exact ⟨i,by omega,b⟩
  rintro ⟨i,v,e⟩
  obtain ⟨a,V,w,u⟩ := k.highest _ e
  exact ⟨a,V,w,(Nat.mul_le_mul_left _ v).trans u⟩

theorem quiet_at (u : q ≤ r) : Quiet A q r ground (initial H r) ↔
    Quiet A r r ground (initial H r) ∧ ¬ ∃ i, q ≤ i ∧ witness A r H i := by
  constructor
  · intro t
    refine ⟨⟨t.bottom,t.ended,fun a b c ⦃_ _⦄ y => t.silent a b c (u.trans y)⟩,?_⟩
    rintro ⟨_,k,a,b,c,h,l,e⟩
    exact l.not_ge (t.silent a b c k e)
  rintro ⟨t,n⟩
  exact ⟨t.bottom,t.ended,fun a b c ⦃i h⦄ v y => le_of_not_gt fun l => n ⟨i,v,a,b,c,h,l,y⟩⟩

variable [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν]
  {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}

def emptyName (i : ℕ) : Material γ β ν :=
  toLex ([toLex (toLex (toLex (2*i,⊥),⊥),toLex ([],⊥))],[])


theorem at_name (i : ℕ) : bill (emptyName (γ:=γ) (β:=β) (ν:=ν) i) = high i := by
  simp [bill,emptyName,wrap,high,Private.bill,head,rest,ordinary];exact ⟨rfl,rfl⟩

/-- 已见本名支撑而未饱和时，恰为单枚最小空双裸例外。 -/
structure Identification (A : Table) (r : ℕ) (H : Addr) (plus : ℕ → Prop) (s : Material γ β ν) : Prop where
  empty : ¬ Quiet A r r ground (initial H r) → ¬ plus (r+1) → s = emptyName r
  inner : Quiet A r r ground (initial H r) → ¬ plus (r+1) ∧ Labels A r H s

local notation "R" => book A (sheet plus z) C

theorem Identification.read (k : Identification A r H plus (z (r+1))) (u : q ≤ r) :
    Unfilled R r ((R).name q) ↔ Quiet A q r ground (initial H r) := by
  change (¬ plus (r+1) ∧ bill (z (r+1)) < high q) ↔ _
  rw [quiet_at u]
  by_cases v : Quiet A r r ground (initial H r)
  · obtain ⟨a,b⟩ := k.inner v
    rw [and_iff_right v,and_iff_right a,← b.late,← not_le]
    exact not_congr touches
  refine iff_of_false (fun y => ?_) (fun w => v w.1)
  have h := y.2
  rw [k.empty v y.1,at_name] at h
  exact h.not_ge (high_mono.monotone u)

/-- 两个实际主点各自的核价，推出旧端严格早于 q。 -/
theorem unfilled_left (w : Forecast A B q d j) (b : Couple R A q d j r m H g)
    (k : Identification A r H plus (z (r+1)))
    (v : Identification A (r+d) H plus (z (r+d+1))) : Unfilled R r ((R).name q) := by
  have u := b.entry.fromQ
  have t := (v.read (C:=C) (Nat.add_le_add_right u d)).mp b.openR
  apply (k.read u).mpr
  apply Quiet.pull w u b.next
  rw [ground_fixed b.entry,initial_shift b.entry]
  exact t

/-- 只检有真实主发出的地址的原始片。未用到的空表条目不用检。 -/
def FitsName (A : Table) (plus : ℕ → Prop) (z : ℕ → Material γ β ν) :=
  ∀ ⦃m f h⦄, Direct A m f → LastPaid A f m h → 0 < h.deg → ¬ plus f →
    (¬ Late m (z f)) ∨ z f = emptyName m

theorem accepts (k : FitsName A plus z) : (sheet plus z).Accepted A := by
  intro f l h v e n y
  have b := (main_some.mp e).1
  have p : LastPaid A f l.q h := ⟨b.1,fun ⦃_ _⦄ z => le_of_not_gt fun t => n ⟨_,_,t,z⟩⟩
  change bill (z f) ≤ high l.q
  rcases k v p b.2.1 y with t|t
  · exact (lt_of_not_ge (mt touches.mp t)).le
  rw [t,at_name]
end
end R5Z.Fee.Pieces

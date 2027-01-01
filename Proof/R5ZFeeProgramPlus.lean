import R5ZFeeSecondGate
/-! 按 `prepare` 的首低接转父、次行、末低位父、多次及单枚空双裸分支判定饱和。 -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {x y i j m f : ℕ} {g h H P : Addr}

def oneCopy (A : Table) (f m : ℕ) (h : Addr) (x : ℕ) := ∃ g, programSub A f m h x g ∧ g.deg = 1

def priorFull (A : Table) (f m : ℕ) (h : Addr) := (∃ g, TurnBand A f m h g) ∨
  A secondRow f (f+1) ∨ (A ground f (f+1) ∧ mismatch A f m)

def reachesName (A : Table) (f m : ℕ) (h : Addr) := oneCopy A f m h (f+1) ∧
  A ground (f+1) (f+2) ∧ A secondRow m (f+2)

def singletonDual (A : Table) (f m : ℕ) := SlotMax A (f+2) 2 secondRow ∧
  SlotMax A (f+2) m secondRow ∧ SlotMax A (f+2) (f+1) ground ∧ ¬ A.BelowCol (f+1) (f+3)

def programPlus (A : Table) (f m : ℕ) (h : Addr) := priorFull A f m h ∨ many A f m h ∨
  (reachesName A f m h ∧ (¬ singletonDual A f m ∨ oneCopy A f m h (f+3)))

variable (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 f) (p : Issuer A f m h)
include s o z p

theorem prior_many : priorFull A f m h ∨ many A f m h ↔ mirror f m h < records A (f+1) := by
  rw [mirror_greater s o z p]
  constructor
  · rintro ((t|b|⟨a,n⟩)|y)
    · exact .inl t
    · exact .inr (.inl b)
    · exact .inr (.inl (mismatch_second s o z p a n))
    exact .inr (.inr y)
  rintro (t|b|y)
  · exact .inl (.inl t)
  · exact .inl (.inr (.inl b))
  exact .inr y

theorem reaches_iff : reachesName A f m h ↔
    records A (f+1) = mirror f m h ∧ ¬ records A (f+2) < signal (f+1) m := by
  rw [reachesName,oneCopy,← one_sub s o p]
  exact and_congr_right fun y => (second_gate s o z p y).symm

omit z in
theorem empty_dual_iff : EmptyDual A f m h ↔ reachesName A f m h ∧ singletonDual A f m := by
  rw [reachesName,oneCopy,← one_sub s o p]
  exact ⟨fun t => ⟨⟨t.copy,t.body.bit,t.old.bit⟩,t.dual,t.old,t.body,t.exit⟩,
    fun ⟨⟨a,_⟩,b,c,d,e⟩ => ⟨a,d,c,b,e⟩⟩

theorem price_program : pricePlus A f ↔ programPlus A f m h := by
  rw [price_plus p,after_limit,← reaches_iff s o z p,← prior_many s o z p,isolated_iff,
    empty_dual_iff s o p,ne_eq,one_sub s o p,programPlus]
  have k : reachesName A f m h → ¬ (priorFull A f m h ∨ many A f m h) := fun y a =>
    (prior_many s o z p).mp a |>.ne' ((reaches_iff s o z p).mp y).1
  rw [← or_assoc]
  constructor
  · rintro ⟨b|r,y⟩
    · exact .inl b
    exact .inr ⟨r,or_iff_not_imp_left.mpr fun t => of_not_not fun n => y ⟨⟨r,of_not_not t⟩,n⟩⟩
  rintro (b|⟨r,v⟩)
  · exact ⟨.inl b,fun e => k e.1.1 b⟩
  exact ⟨.inr r,fun e => v.elim (fun t => t e.1.2) (fun t => e.2 t)⟩

omit z in
theorem extra_leaf_iff : extraLeaf A f m h ↔ oneCopy A f m h (f+3) ∧ ¬ A.BelowCol (f+3) (f+4) := by
  rw [extraLeaf,oneCopy,one_sub s o p]
end
end R5Z.Fee.Pieces

import R5HigherReduce

/-! 两侧独立精确余类判据。 -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Higher
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Series.Figure.Gate.Zero (Side Form CoreY CoreB)
open R5Series.Figure.Gate.Zero.Side (weak ordinary)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY stop)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}

def TestY (w : List ℕ) :=
  let k := tag w
  let v := changeY (k-1) w
  Can w ∧ 0 < k ∧ low k < w ∧ w < edge (k-1) ∧
    (¬ CoreY (k-1) v ∨ (weak.inner (k-1) v).isSome)

def TestB (f : Forest) :=
  let k := tierB f
  let y := unplace f
  Level.RawClean f ∧ 0 < k ∧ (stamp k).2 < f ∧ f < Jump.front k ∧ y < Ladder.top 8 (k-1) ∧
    (¬ CoreB (k-1) y ∨ (ordinary.inner (k-1) y).isSome)

instance (w : List ℕ) : Decidable (TestY w) := by unfold TestY;dsimp only;infer_instance
instance (f : Forest) : Decidable (TestB f) := by unfold TestB;dsimp only;infer_instance

theorem testY (a : Short K p) : TestY (send K p).1 ↔ Free K p := by
  obtain ⟨u,v,z⟩ := transport a
  have d : tag (send K p).1 = K+1 := Exponents.Tier.tag_change _ _
  unfold TestY Can;dsimp only
  rw [d,Nat.add_sub_cancel,(raised a).2.2.1,Figure.Gate.Zero.weak_success a];simp [u,v,z,Free]

theorem testB (a : Short K p) : TestB (send K p).2 ↔ Free K p := by
  obtain ⟨u,v,z⟩ := transport a
  obtain ⟨e,_,_,d⟩ := raised a
  have b := (Figure.Gate.lt (Exponents.stamp_rank (K+1)) e).mp v
  obtain ⟨s,x,l,r,m⟩ := e
  rw [← l] at u
  obtain ⟨t,_,i⟩ := Level.testB.mp ((Power.window_iff m).mp u)
  rw [r] at t i;rw [seed_eq] at i
  have o := a.2;rw [height] at o
  unfold TestB;dsimp only
  rw [d,Nat.add_sub_cancel,show unplace (send K p).2 = p.2 from Level.recover _ _,
    Figure.Gate.Zero.ordinary_success a,← Figure.Gate.Zero.test a];simp [t,b,i,o,Free]

theorem left_test (s : GeneratedExpr) : Removed s.val.val ↔ TestY s.val.val := by
  constructor
  · rintro ⟨k,p,a,d,c⟩;rw [d];exact (testY a).mpr c
  intro h
  have original := h
  obtain ⟨w,d,b,c,_⟩ := h
  obtain ⟨k,z⟩ := Nat.exists_eq_succ_of_ne_zero d.ne'
  unfold Can at w;rw [z] at w b c
  let x := R5WEquality.iso s
  have e : rho s = R x := (R5HighIntegrate.rank R5WEquality.iso s).symm
  obtain ⟨a,m⟩ := reduce w e ((first w).mp b) ((edge_iff w).mp c)
  exact ⟨k,_,a,congrArg Prod.fst m,(testY a).mp (by rw [← m];exact original)⟩

theorem right_test (e : rho s = R x) : Removed s.val.val ↔ TestB x.val.val := by
  constructor
  · rintro ⟨k,p,a,d,c⟩
    have r := (raised a).1
    have m : x.val.val = (send k p).2 := ((show EqualRank s.val.val x.val.val from ⟨_,_,rfl,rfl,e⟩).identify r).mp d
    rw [m];exact (testB a).mpr c
  intro h
  have original := h
  obtain ⟨t,d,b,c,o,_⟩ := h
  obtain ⟨k,z⟩ := Nat.exists_eq_succ_of_ne_zero d.ne'
  rw [z] at b c o
  have w : Power.WindowB (k+1) x := Level.testB.mpr ⟨t,b.le,by rw [seed_eq];exact c⟩
  have v := (Power.window_iff e).mpr w
  have y := (Figure.Gate.lt (Exponents.stamp_rank (k+1))
    (show EqualRank s.val.val x.val.val from ⟨_,_,rfl,rfl,e⟩)).mpr b
  have m : Check k (raw s x) := ⟨v,y,o⟩
  obtain ⟨a,j⟩ := extract (p:=raw s x) ⟨_,_,rfl,rfl,e⟩ m
  exact ⟨_,_,a,congrArg Prod.fst j,(testB a).mp (by rw [← j];exact original)⟩

def Left (s : List ℕ) := Layers.Left s ∧ ¬ TestY s
def Right (x : Forest) := Layers.Right x ∧ ¬ TestB x
instance (s : List ℕ) : Decidable (Left s) := by unfold Left;infer_instance
instance (x : Forest) : Decidable (Right x) := by unfold Right;infer_instance

theorem left (s : GeneratedExpr) : Rest s.val.val ↔ Left s.val.val := by
  rw [Rest,Left,Layers.left,left_test]

theorem right (e : rho s = R x) : Rest s.val.val ↔ Right x.val.val := by
  rw [Rest,Right,Layers.rest_iff e,Layers.right,right_test e]

variable (g : Translation)
theorem total : Total (run g) ↔ ∀ s : GeneratedExpr, Left s.val.val → ∃ x, g.toOrdinary s.val.val = some x := by
  rw [total_iff,Solves];simp only [left]

theorem totalB : Total (run g) ↔ ∀ x : Cut, Right x.val.val → ∃ s, g.toWeak x.val.val = some s := by
  rw [total_iff]
  constructor
  · intro h x c
    obtain ⟨s,rfl⟩ := R5WEquality.iso.surjective x
    have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
    obtain ⟨y,w⟩ := h s ((right e).mpr c)
    have u := (g.sound w).identify (show EqualRank s.val.val (R5WEquality.iso s).val.val from
      ⟨_,_,rfl,rfl,e⟩)
    rw [← u.mp rfl];exact ⟨_,(g.inverse _ _).mp w⟩
  intro h s c
  have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
  obtain ⟨w,a⟩ := h _ ((right e).mp c)
  have r := (g.inverse _ _).mpr a
  have u := (g.sound r).identify (show EqualRank s.val.val (R5WEquality.iso s).val.val from
    ⟨_,_,rfl,rfl,e⟩)
  rw [← u.mpr rfl];exact ⟨_,r⟩

end R5Global.Layers.Higher

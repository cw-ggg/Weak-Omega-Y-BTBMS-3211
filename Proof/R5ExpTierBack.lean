import R5ExpTierReduce

/-! 剩余主项在弱词和普通森林上的有限判据。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Global.Exponents.Tier
open R5Translator (Translation EqualRank)
open R5Series
open R5Series.Figure (Data tierB)
open R5Global.Power (tag Can Window low WindowB)
open R5Global.Level (J)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
variable (g : Translation) {p : Data} {s : GeneratedExpr} {x : Cut} {K : ℕ}

def LowerB (f : Forest) :=
  let k := tierB f
  Level.RawClean f ∧ (stamp k).2 ≤ f ∧ f < (Figure.seed k 0).2 ∧
    0 < k ∧ Level.unplace f < (Figure.seed (k-1) 0).2

instance (f : Forest) : Decidable (LowerB f) := by unfold LowerB;dsimp only;infer_instance

def RestB (x : Cut) := Exponents.RestB x ∧ ¬ LowerB x.val.val

def SolvesB := ∀ x : Cut, RestB x → ∃ s, g.toWeak x.val.val = some s

theorem local_iff (a : Window (K+1) s.val.val) : Lower s.val.val ↔ index s < J K := by
  unfold Lower Can tag;rw [Power.tier a,Nat.add_sub_cancel,lt_stop a];simp [a]

theorem localB (a : Window (K+1) s.val.val) (r : rho s = R x) :
    LowerB x.val.val ↔ index s < J K := by
  have w := (Power.window_iff r).mp a
  obtain ⟨h,u,v⟩ := Level.testB.mp w
  obtain ⟨y,l,_,e⟩ := Level.paired a r
  have f : y.val.val < (Figure.seed K 0).2 ↔ index s < J K := by
    rw [Figure.raw_seed,Ord.Vstart]
    change y.val.val < (Ord.Jk (K+1)).val.val ↔ _
    rw [← R5TriProbe.compare,← jump_eq,l]
  unfold LowerB;dsimp only
  rw [Level.tier w,Nat.add_sub_cancel,e,f];simp [h,u,v]

theorem lower_iff (r : rho s = R x) : Lower s.val.val ↔ LowerB x.val.val := by
  constructor
  · intro h
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero h.2.1.ne'
    have a : Window (k+1) s.val.val := by rw [← Nat.succ_eq_add_one,← e];exact h.1
    exact (localB a r).mpr ((local_iff a).mp h)
  intro h
  have a : WindowB (tierB x.val.val) x := Level.testB.mpr ⟨h.1,h.2.1,h.2.2.1⟩
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero h.2.2.2.1.ne'
  rw [e] at a
  have b := (Power.window_iff r).mpr a
  exact (local_iff b).mpr ((localB b r).mp h)

theorem rest_iff (r : rho s = R x) : Rest s.val.val ↔ RestB x := by
  rw [Rest,RestB,Exponents.rest_iff r,lower_iff r]

theorem gap (a : Window (K+1) s.val.val) : Rest s.val.val ↔
    Closure.Core s.val.val ∧ J K ≤ index s ∧ index s < Level.root (K+1) := by
  rw [Rest,Exponents.Rest,band a,local_iff a,not_lt,not_le]
  refine ⟨fun ⟨⟨c,h,_⟩,l⟩ => ⟨c,l,h⟩,fun ⟨c,l,h⟩ => ⟨⟨c,h,?_⟩,l⟩⟩
  intro e
  have z : index s = 0 := wt_empty (by
    rw [board,OmegaY.Normalization.Scale.code_n,OmegaY.Normalization.Scale.len,e];exact le_rfl)
  have j : 0 < J K := positive (s:=R5PointWeak.Seam.entry (K+2)) (by
    rw [R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)];simp [R5PointWeak.A])
  exact j.not_ge (l.trans_eq z)

theorem solves_iff : Solves g ↔ SolvesB g := by
  constructor
  · intro h x c
    obtain ⟨s,rfl⟩ := R5WEquality.iso.surjective x
    have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
    obtain ⟨y,w⟩ := h s ((rest_iff e).mpr c)
    have u := (g.sound w).identify (show EqualRank s.val.val (R5WEquality.iso s).val.val from
      ⟨_,_,rfl,rfl,e⟩)
    rw [← u.mp rfl];exact ⟨_,(g.inverse _ _).mp w⟩
  intro h s c
  have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
  obtain ⟨w,a⟩ := h _ ((rest_iff e).mp c)
  have r := (g.inverse _ _).mpr a
  have u := (g.sound r).identify (show EqualRank s.val.val (R5WEquality.iso s).val.val from
    ⟨_,_,rfl,rfl,e⟩)
  rw [← u.mpr rfl];exact ⟨_,r⟩

theorem total_back : Total (run g) ↔ SolvesB g := (total_iff g).trans (solves_iff g)

def Left (w : List ℕ) := Exponents.Left w ∧ ¬ Lower w
def Right (f : Forest) := Exponents.Right f ∧ ¬ LowerB f
instance (w : List ℕ) : Decidable (Left w) := by unfold Left;infer_instance
instance (f : Forest) : Decidable (Right f) := by unfold Right;infer_instance

theorem left (s : GeneratedExpr) : Rest s.val.val ↔ Left s.val.val := by rw [Rest,Left,Exponents.left]
theorem right (x : Cut) : RestB x ↔ Right x.val.val := by rw [RestB,Right,Exponents.right]

theorem total (g : Translation) : Total (run g) ↔
    ∀ s : GeneratedExpr, Left s.val.val → ∃ x, g.toOrdinary s.val.val = some x := by
  rw [total_iff,Solves];simp only [left]

theorem totalB (g : Translation) : Total (run g) ↔
    ∀ x : Cut, Right x.val.val → ∃ s, g.toWeak x.val.val = some s := by
  rw [total_back,SolvesB];simp only [right]

end R5Global.Exponents.Tier

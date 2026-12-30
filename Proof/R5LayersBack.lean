import R5LayersReduce

/-! 两侧余类的可执行判据和精确层间界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Global.Layers
open R5Series
open R5Series.Figure (Data raw tierB)
open R5Global.Level (Slice place unplace)
open R5Global.Power (tag Window low)
open R5Global.Exponents
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K : ℕ} {s t : GeneratedExpr} {x : Cut} {p : Data}

open Jump (front rawJ)
open Level (J)
variable (g : Translation)

def capJ (K : ℕ) := (cap (Power.high K,front K)).2

theorem cap_value (K : ℕ) : ∃ x : Cut, x.val.val = capJ K ∧ R x = J K * ω := by
  let v := R5PointWeak.Seam.entry (K+2)
  have a : v.val.val = Power.high K := R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)
  obtain ⟨u,h⟩ := atom_room (s:=v) (by rw [a];exact Jump.head K)
  obtain ⟨s,x,e,b,d⟩ := cap_rank (p:=(Power.high K,front K)) (head_iff.mpr ⟨Jump.peak K,Jump.head K⟩)
  obtain rfl : s = u := Subtype.ext (Subtype.ext (e.trans (by rw [h.raw,a];rfl)))
  exact ⟨x,b,d.symm.trans h.rank⟩

theorem gap (a : Window (K+1) s.val.val) : Rest s.val.val ↔
    Closure.Core s.val.val ∧ J K * ω ≤ index s ∧ index s < Level.root (K+1) := by
  have k : tag s.val.val = K+1 := Power.tier a
  have l : J K < J K * ω := by simpa using (isNormal_mul_right (Jump.pos K)).strictMono one_lt_omega0
  rw [Rest,Tier.gap a,Band,k,Nat.add_sub_cancel,Jump.inside a]
  exact ⟨fun ⟨⟨c,b,h⟩,r⟩ => ⟨c,le_of_not_gt fun y => r ⟨b,y⟩,h⟩,
    fun ⟨c,b,h⟩ => ⟨⟨c,l.le.trans b,h⟩,fun y => y.2.not_ge b⟩⟩

def BandB (f : Forest) :=
  let k := tierB f
  Level.RawClean f ∧ (stamp k).2 ≤ f ∧ f < front k ∧ 0 < k ∧
    front (k-1) ≤ unplace f ∧ unplace f < capJ (k-1)

instance (f : Forest) : Decidable (BandB f) := by unfold BandB;dsimp only;infer_instance

theorem seed_eq (K : ℕ) : (Figure.seed K 0).2 = front K := by
  rw [Figure.raw_seed,Ord.Vstart];exact rawJ K

theorem compare (a : Window (K+1) s.val.val) (r : rho s = R x) :
    Jump.Inside K s.val.val ↔ BandB x.val.val := by
  have w := (Power.window_iff r).mp a
  obtain ⟨h,u,v⟩ := Level.testB.mp w
  rw [seed_eq] at v
  obtain ⟨y,l,_,e⟩ := Level.paired a r
  obtain ⟨z,b,d⟩ := cap_value K
  have f : front K ≤ y.val.val ↔ J K ≤ index s := by
    rw [← rawJ,← not_lt,← R5TriProbe.compare,not_lt,← jump_eq,l]
  have k : y.val.val < capJ K ↔ index s < J K * ω := by
    rw [← b,← R5TriProbe.compare,l,d]
  unfold BandB;dsimp only
  rw [Level.tier w,Nat.add_sub_cancel,e,f,k,Jump.inside a];simp [h,u,v]

theorem band_iff (r : rho s = R x) : Band s.val.val ↔ BandB x.val.val := by
  constructor
  · intro h;exact (compare h.1.1 r).mp h
  intro h
  have a : Power.WindowB (tierB x.val.val) x :=
    Level.testB.mpr ⟨h.1,h.2.1,by rw [seed_eq];exact h.2.2.1⟩
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero h.2.2.2.1.ne'
  rw [e] at a
  have b := (Power.window_iff r).mpr a
  unfold Band tag;rw [Power.tier b,Nat.succ_sub_one];exact (compare b r).mpr h

def RestB (x : Cut) := Tier.RestB x ∧ ¬ BandB x.val.val

def SolvesB := ∀ x : Cut, RestB x → ∃ s, g.toWeak x.val.val = some s

theorem rest_iff (r : rho s = R x) : Rest s.val.val ↔ RestB x := by
  rw [Rest,RestB,Tier.rest_iff r,band_iff r]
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

def Left (w : List ℕ) := Tier.Left w ∧ ¬ Band w

def Right (f : Forest) :=
  let k := tierB f
  let win := Level.RawClean f ∧ (stamp k).2 ≤ f ∧ f < front k
  Level.RawClean f ∧ (R4Validity.enc f).columns ≠ [.nil] ∧
    (R4Validity.enc f).columns.getLast? ≠ some (.snoc .nil 1 .nil) ∧
    f ≠ (stamp k).2 ∧ ¬ (win ∧ (stamp k).2 ≤ unplace f) ∧
    ¬ (win ∧ 0 < k ∧ unplace f < front (k-1)) ∧ ¬ BandB f

instance (w : List ℕ) : Decidable (Left w) := by unfold Left;infer_instance
instance (f : Forest) : Decidable (Right f) := by unfold Right;dsimp only;infer_instance

theorem left (s : GeneratedExpr) : Rest s.val.val ↔ Left s.val.val := by rw [Rest,Left,Tier.left]

theorem right (x : Cut) : RestB x ↔ Right x.val.val := by
  rw [RestB,Tier.RestB,Exponents.RestB,Closure.CoreB,← Level.clean,Level.last]
  simp only [Right,Tier.LowerB,Exponents.BandB,seed_eq,R5PointAnchor.code,R5PointAnchor.bare]
  tauto

theorem total (g : Translation) : Total (run g) ↔
    ∀ s : GeneratedExpr, Left s.val.val → ∃ x, g.toOrdinary s.val.val = some x := by
  rw [total_iff,Solves];simp only [left]

theorem totalB (g : Translation) : Total (run g) ↔
    ∀ x : Cut, Right x.val.val → ∃ s, g.toWeak x.val.val = some s := by
  rw [total_back,SolvesB];simp only [right]

end R5Global.Layers

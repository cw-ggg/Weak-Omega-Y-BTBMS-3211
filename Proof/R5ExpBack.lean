import R5ExpReduce

/-! 普通侧的等价余类和两个纯语法判据。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Global.Exponents
open R5Translator (Translation EqualRank)
open R5Series
open R5Series.Figure (Data tierB)
open R5Global.Power (Can tag Window low WindowB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5TriProbe (R node)
open R5WReselectReview (Cut)
open BTBMS (Forest)
variable (g : Translation) {p : Data} {s : GeneratedExpr} {x : Cut} {K : ℕ}

def BandB (f : Forest) :=
  let k := tierB f
  Level.RawClean f ∧ (stamp k).2 ≤ f ∧ f < (Figure.seed k 0).2 ∧ (stamp k).2 ≤ Level.unplace f

instance (f : Forest) : Decidable (BandB f) := by unfold BandB;dsimp only;infer_instance

def RestB (x : Cut) := Closure.CoreB x ∧ ¬ BandB x.val.val ∧ x.val.val ≠ (stamp (tierB x.val.val)).2

def SolvesB := ∀ x : Cut, RestB x → ∃ s, g.toWeak x.val.val = some s

theorem bandB (a : Window K s.val.val) (r : rho s = R x) : Band s.val.val ↔ BandB x.val.val := by
  have w := (Power.window_iff r).mp a
  obtain ⟨h,u,v⟩ := Level.testB.mp w
  obtain ⟨y,l,_,e⟩ := Level.paired a r
  have q : (stamp K).2 ≤ y.val.val ↔ Level.root K ≤ index s := by
    change (node (K+1)).val.val ≤ y.val.val ↔ _
    rw [← not_lt,← R5TriProbe.compare,not_lt,base_eq,l]
  unfold BandB;dsimp only;rw [Level.tier w,e,q,band a];tauto

theorem band_iff (r : rho s = R x) : Band s.val.val ↔ BandB x.val.val := by
  refine ⟨fun h => (bandB h.1 r).mp h,fun h => ?_⟩
  have a : WindowB (tierB x.val.val) x := Level.testB.mpr ⟨h.1,h.2.1,h.2.2.1⟩
  exact (bandB ((Power.window_iff r).mpr a) r).mpr h

theorem stamp_iff (r : rho s = R x) : s.val.val = low (tag s.val.val) ↔
    x.val.val = (stamp (tierB x.val.val)).2 := by
  have h : EqualRank s.val.val x.val.val := ⟨_,_,rfl,rfl,r⟩
  have k (n : ℕ) : tierB (stamp n).2 = n := by
    obtain ⟨t,y,u,v,w⟩ := stamp_rank n
    have b : Window n t.val.val := by rw [u];exact stamp_window _
    rw [← v];exact Level.tier ((Power.window_iff w).mp b)
  constructor
  · intro a
    have e := (h.identify (stamp_rank (tag s.val.val))).mp a
    rw [e,k]
  intro a
  have e := (h.identify (stamp_rank (tierB x.val.val))).mpr a
  rw [e,tag_stamp];rfl

theorem rest_iff (r : rho s = R x) : Rest s.val.val ↔ RestB x := by
  rw [Rest,RestB,Closure.core_iff,Closure.coreB_iff,r,band_iff r,ne_eq,stamp_iff r]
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


def Left (w : List ℕ) := Level.Left w ∧ ¬ Band w ∧ w ≠ low (tag w)
def Right (f : Forest) := Level.Right f ∧ ¬ BandB f ∧ f ≠ (stamp (tierB f)).2
instance (w : List ℕ) : Decidable (Left w) := by unfold Left;infer_instance
instance (f : Forest) : Decidable (Right f) := by unfold Right;infer_instance

theorem left (s : GeneratedExpr) : Rest s.val.val ↔ Left s.val.val := by
  rw [Left,← Level.left]
  exact ⟨fun h => ⟨narrower h,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem right (x : Cut) : RestB x ↔ Right x.val.val := by
  obtain ⟨s,rfl⟩ := R5WEquality.iso.surjective x
  have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
  have u : EqualRank s.val.val (R5WEquality.iso s).val.val := ⟨_,_,rfl,rfl,e⟩
  rw [← rest_iff e,left,Left,Right,Level.match_test u,band_iff e,ne_eq,stamp_iff e]

theorem total (g : Translation) : Total (run g) ↔
    ∀ s : GeneratedExpr, Left s.val.val → ∃ x, g.toOrdinary s.val.val = some x := by
  rw [total_iff,Solves];simp only [left]

theorem totalB (g : Translation) : Total (run g) ↔
    ∀ x : Cut, Right x.val.val → ∃ s, g.toWeak x.val.val = some s := by
  rw [total_back,SolvesB];simp only [right]

end R5Global.Exponents

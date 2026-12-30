import R5GlobalPowerReduce

/-! 只用普通侧标准点即可陈述同一个剩余问题。 -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace R5Global.Power
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data)
open R5WReselectReview (Cut)
open R5TriProbe (R node)
open R5Series.Ord (Jk)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open BTBMS (Forest)
variable (g : Translation) {s : GeneratedExpr} {x : Cut} {K : ℕ}

def WindowB (K : ℕ) (x : Cut) := Ordinary.Clean x ∧
  (node (K+1)).val.val ≤ x.val.val ∧ x.val.val < (Jk (K+1)).val.val

def ImageB (z : Forest) := ∃ K, ∃ x : Cut, WindowB K x ∧ z = liftB K x.val.val

def NarrowB (x : Cut) := Closure.CoreB x ∧ ¬ ImageB x.val.val

def SolvesB := ∀ x : Cut, NarrowB x → ∃ s, g.toWeak x.val.val = some s

theorem window_iff (r : rho s = R x) : Window K s.val.val ↔ WindowB K x := by
  rw [WindowB,Ordinary.clean_iff,← not_lt,← R5TriProbe.compare,← R5TriProbe.compare,
    not_lt,test,atom_iff,r,R5Series.base_eq,R5Series.jump_eq]

theorem image_iff (r : rho s = R x) : Image s.val.val ↔ ImageB x.val.val := by
  have pair : EqualRank s.val.val x.val.val := ⟨_,_,rfl,rfl,r⟩
  constructor
  · rintro ⟨u,w,e⟩
    let t := R5WEquality.iso u
    have h : rho u = R t := (R5HighIntegrate.rank R5WEquality.iso u).symm
    have q := (sound (p:=(u.val.val,t.val.val)) ⟨_,_,rfl,rfl,h⟩ w).1
    exact ⟨_,t,(window_iff h).mp w,(pair.identify q).mp e⟩
  rintro ⟨k,t,w,e⟩
  obtain ⟨u,rfl⟩ := R5WEquality.iso.surjective t
  have h := (R5HighIntegrate.rank R5WEquality.iso u).symm
  have q := (window_iff h).mpr w
  have z := (sound (p:=(u.val.val,(R5WEquality.iso u).val.val)) ⟨_,_,rfl,rfl,h⟩ q).1
  refine ⟨u,by unfold Can tag;rw [tier q];exact q,(pair.identify z).mpr ?_⟩
  unfold lift;dsimp only;rw [tier q,e]

theorem narrow_iff (r : rho s = R x) : Narrow s.val.val ↔ NarrowB x := by
  rw [Narrow,NarrowB,Closure.core_iff,Closure.coreB_iff,r,image_iff r]

theorem solves_iff : Solves g ↔ SolvesB g := by
  constructor
  · intro h x c
    obtain ⟨s,rfl⟩ := R5WEquality.iso.surjective x
    have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
    obtain ⟨y,w⟩ := h s ((narrow_iff e).mpr c)
    have u := (g.sound w).identify (show EqualRank s.val.val (R5WEquality.iso s).val.val from
      ⟨_,_,rfl,rfl,e⟩)
    rw [← u.mp rfl];exact ⟨_,(g.inverse _ _).mp w⟩
  intro h s c
  have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
  obtain ⟨w,a⟩ := h _ ((narrow_iff e).mp c)
  have r := (g.inverse _ _).mpr a
  have u := (g.sound r).identify (show EqualRank s.val.val (R5WEquality.iso s).val.val from
    ⟨_,_,rfl,rfl,e⟩)
  rw [← u.mpr rfl];exact ⟨_,r⟩

theorem total_back : Total (run g) ↔ SolvesB g := (total_iff g).trans (solves_iff g)

end R5Global.Power

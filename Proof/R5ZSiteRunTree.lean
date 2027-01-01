import R5ZSiteRunPair

/-! 同一实际字母树中允许出现任意多个不同长度的常值串。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSiteRun
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.Site
open Named (heads)
open Weak (Word)
open BTBMS (Forest)

section
variable {α β : Type} [LinearOrder α] {A : Site α} {D : Site β} {N : Names α}
  {S H : α → Prop} {p : ℕ → α}

def runs (A : Site α) (S : α → Prop) (p : ℕ → α) (d : α) :=
  S d ∧ ∀ h ∈ heads (A.tree d), ∃ n, h = p n

private theorem restrict (a : A.Source N S H) (k : A.Graft N S H) :
    A.Source N (runs A S p) (fun h => H h ∧ ∃ n, h = p n) ∧
    A.Graft N (runs A S p) (fun h => H h ∧ ∃ n, h = p n) := by
  refine ⟨⟨a.ready,a.raw,fun _ v => a.one _ v.1,fun _ v => a.good _ v.1,
    fun _ v h i => ⟨a.real _ v.1 h i,v.2 h i⟩,fun _ v => a.recover _ v.1,
    fun _ _ v w => a.order _ _ v.1 w.1⟩,?_⟩
  intro t one real n good
  obtain ⟨v,e⟩ := k t one (fun h i => (real h i).1) n good
  exact ⟨⟨v,by rw [e];exact fun h i => (real h i).2⟩,e⟩

theorem only_heads {P : α → Prop} {g : BlockMap α β} {f : α → Option β} {d : α} {z : β}
    (a : A.Source N S H) (s : A.Support S) (v : S d)
    (bound : ∀ h xs e, g h xs = some e → P h)
    (k : A.q.applyBlock (A.letter D g) f d = some z) : S d ∧ ∀ h ∈ heads (A.tree d), P h := by
  obtain ⟨xs,t,r⟩ := apply_iff.mp k
  rw [a.lookup s v t] at r
  obtain ⟨u,j,_⟩ := Option.map_eq_some_iff.mp r
  refine ⟨v,fun h i => ?_⟩
  obtain ⟨e,w⟩ := ((Named.map_domain (a.height_le v)).mp ⟨u,j⟩).1 h i
  obtain ⟨ys,_,l⟩ := apply_iff.mp w
  exact bound h ys e l
end

def SY := runs ySite R5ZYFirst.Native y
def SB := runs bSite R5ZSupportBT.Supplied b

theorem sourceY : ySite.Source Y SY HY := (restrict weak_source weak_graft).1
theorem sourceB : bSite.Source B SB HB := (restrict ordinary_source ordinary_graft).1
theorem graftY : ySite.Graft Y SY HY := (restrict weak_source weak_graft).2
theorem graftB : bSite.Graft B SB HB := (restrict ordinary_source ordinary_graft).2

theorem cut_letter {d : Word} (v : R5ZYFirst.Native d) : SY d ↔ d < nextY :=
  R5ZSiteTwo.tree_cut (P:=fun h => ∃ n, h = y n) weak_source v (R5ZYFirst.native_iff.mpr next_realY.1)
    rfl (fun _ => List.not_lt_nil _) headsY

theorem cut_letterB {d : Forest} (v : R5ZSupportBT.Supplied d) : SB d ↔ d < nextB :=
  R5ZSiteTwo.tree_cut (P:=fun h => ∃ n, h = b n) ordinary_source v next_realB.1
    rfl (fun _ => BTBMS.Closure.not_lt_empty_E5 _) headsB

theorem ycut : SupplyCut R5ZYFirst.Native SY :=
  ⟨fun _ v => v.1,fun _ _ v w l => (cut_letter v).mpr (l.trans ((cut_letter w.1).mp w))⟩

theorem bcut : SupplyCut R5ZSupportBT.Supplied SB :=
  ⟨fun _ v => v.1,fun _ _ v w l => (cut_letterB v).mpr (l.trans ((cut_letterB w.1).mp w))⟩

def out := transportY send
def rev := transportB back

theorem onlyY {d : Word} {f : Word → Option Forest} {z : Forest} (v : R5ZYFirst.Native d)
    (k : weak.applyBlock out f d = some z) : SY d := by
  apply only_heads (P:=fun h => ∃ n, h = y n) (D:=bSite) (g:=send) weak_source weak_support v _ k
  intro h xs e t
  simp only [send] at t
  split at t
  · exact ⟨_,by assumption⟩
  contradiction

theorem onlyB {d : Forest} {f : Forest → Option Word} {z : Word} (v : R5ZSupportBT.Supplied d)
    (k : ordinary.applyBlock rev f d = some z) : SB d := by
  apply only_heads (P:=fun h => ∃ n, h = b n) (D:=ySite) (g:=back) ordinary_source ordinary_support v _ k
  intro h xs e t
  simp only [back] at t
  split at t
  · exact ⟨_,by assumption⟩
  contradiction

theorem extend {g : WeakMap} {j : OrdinaryMap} (p : Pair weak Y HY ordinary B HB g j) :
    Pair weak Y SY ordinary B SB (transportY g) (transportB j) :=
  Site.pair sourceY sourceB (fun _ v => weak_support _ v.1) (fun _ v => ordinary_support _ v.1)
    graftB weak_empty graftY ordinary_empty p

theorem letters : Pair weak Y SY ordinary B SB out rev := extend headPair

theorem subpair {f : Heads.Forward} {k : Heads.Backward}
    (l : ∀ n, f (y n) = some (b n)) (r : ∀ n, k (b n) = some (y n)) :
    Pair weak Y SY ordinary B SB (Heads.letterY f) (Heads.letterB k) := extend (on_runs l r)

theorem recursive (f : Heads.Forward) (k : Heads.Backward) :
    Pair weak Y SY ordinary B SB (Heads.letterY (LiftRun.toB f)) (Heads.letterB (LiftRun.toY k)) :=
  subpair (runY f) (runB k)
end R5ZSiteRun

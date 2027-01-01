import R5ZSiteTwoHeads

/-! 两侧实头限制到前两枚，保留树内原有的任意多层子树与低尾。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZSiteTwo
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.Site
open R5Z.Cantor.Named (heads)
open R5ZRenameBT (least)
open Weak (Word)
open BTBMS (Forest)

def SY (d : Word) := R5ZYFirst.Native d ∧ ∀ h ∈ heads (ySite.tree d), h = [4] ∨ h = secondY
def SB (d : Forest) := R5ZSupportBT.Supplied d ∧ ∀ h ∈ heads (bSite.tree d), h = least ∨ h = secondB
section
variable {α : Type} [LinearOrder α] {A : Site α} {N : Names α} {S H : α → Prop}

private theorem restrictSource (a : A.Source N S H) (P : α → Prop) :
    A.Source N (fun d => S d ∧ ∀ h ∈ heads (A.tree d), P h) (fun h => H h ∧ P h) where
  ready := a.ready
  raw := a.raw
  one _ v := a.one _ v.1
  good _ v := a.good _ v.1
  real _ v h i := ⟨a.real _ v.1 h i,v.2 h i⟩
  recover _ v := a.recover _ v.1
  order _ _ v w := a.order _ _ v.1 w.1

private theorem restrictGraft (a : A.Graft N S H) (P : α → Prop) :
    A.Graft N (fun d => S d ∧ ∀ h ∈ heads (A.tree d), P h) (fun h => H h ∧ P h) := by
  intro t one real n good
  obtain ⟨v,eq⟩ := a t one (fun h i => (real h i).1) n good
  exact ⟨⟨v,by rw [eq]; exact fun h i => (real h i).2⟩,eq⟩

private theorem hasImage {β : Type} {D : Site β} {g : BlockMap α β}
    {f : α → Option β} {d : α} {b : β} (a : A.Source N S H) (p : A.Support S)
    (v : S d) (ok : A.q.applyBlock (A.letter D g) f d = some b) :
    ∀ h ∈ heads (A.tree d), ∃ ys j, g h ys = some j := by
  obtain ⟨ys,k,r⟩ := apply_iff.mp ok
  rw [a.lookup p v k] at r
  obtain ⟨t,z,_⟩ := Option.map_eq_some_iff.mp r
  intro h i
  obtain ⟨j,u⟩ := ((Named.map_domain (a.height_le v)).mp ⟨t,z⟩).1 h i
  obtain ⟨xs,_,e⟩ := apply_iff.mp u
  exact ⟨xs,j,e⟩
end

theorem sourceY : ySite.Source Y SY HY := restrictSource weak_source (fun h => h = [4] ∨ h = secondY)
theorem sourceB : bSite.Source B SB HB := restrictSource ordinary_source (fun h => h = least ∨ h = secondB)

theorem graftY : ySite.Graft Y SY HY := restrictGraft weak_graft (fun h => h = [4] ∨ h = secondY)
theorem graftB : bSite.Graft B SB HB := restrictGraft ordinary_graft (fun h => h = least ∨ h = secondB)

theorem supportY : ySite.Support SY := fun _ v => weak_support _ v.1
theorem supportB : bSite.Support SB := fun _ v => ordinary_support _ v.1

theorem tree_cut {α : Type} [LinearOrder α] {A : Site α} {N : Names α} {S H P : α → Prop}
    {d m : α} (a : A.Source N S H) (v : S d) (w : S m)
    (eq : A.tree m = .node m (.tail A.empty) (.tail A.empty))
    (low : ∀ x, ¬ x < A.empty) (iff : ∀ {h}, H h → (P h ↔ h < m)) :
    (S d ∧ ∀ h ∈ heads (A.tree d), P h) ↔ d < m := by
  obtain ⟨x,t,k⟩ := a.one _ v
  have o := (a.good _ v).ordered _ List.mem_cons_self
  have r := a.real _ v
  rw [k] at o r
  rw [a.order _ _ v w,eq,k,and_iff_right v]
  constructor
  · intro all
    exact .head ((iff (r x List.mem_cons_self)).mp (all _ List.mem_cons_self))
  intro b
  have l : x < m := by
    cases b with
    | head h => exact h
    | kids h => cases h with | low z => exact (low _ z).elim
    | rest h => cases h with | low z => exact (low _ z).elim
  intro h i
  apply (iff (r _ i)).mpr
  change h ∈ x :: (heads t ++ []) at i
  rw [List.append_nil] at i
  cases o with
  | node _ _ cap _ =>
    rcases List.mem_cons.mp i with rfl|j
    · exact l
    exact lt_of_le_of_lt (cap _ j) l

theorem cut_letter {d : Word} (v : R5ZYFirst.Native d) : SY d ↔ d < [4,7,7] :=
  tree_cut (P:=fun h => h = [4] ∨ h = secondY) weak_source v (R5ZYFirst.native_iff.mpr thirdY.1)
    rfl (fun _ => List.not_lt_nil _) headsY

theorem cut_letterB {d : Forest} (v : R5ZSupportBT.Supplied d) : SB d ↔ d < third :=
  tree_cut (P:=fun h => h = least ∨ h = secondB) ordinary_source v thirdB.1
    rfl (fun _ => BTBMS.Closure.not_lt_empty_E5 _) headsB

theorem downY : ∀ d e, R5ZYFirst.Native d → SY e → d < e → SY d :=
  fun _ _ v w l => (cut_letter v).mpr (l.trans ((cut_letter w.1).mp w))

theorem downB : ∀ d e, R5ZSupportBT.Supplied d → SB e → d < e → SB d :=
  fun _ _ v w l => (cut_letterB v).mpr (l.trans ((cut_letterB w.1).mp w))

theorem ycut : SupplyCut R5ZYFirst.Native SY := ⟨fun _ v => v.1,downY⟩
theorem bcut : SupplyCut R5ZSupportBT.Supplied SB := ⟨fun _ v => v.1,downB⟩

def firstY : WeakMap := fun d _ => if d = [4] then some least else if d = secondY then some secondB else none
def firstB : OrdinaryMap := fun d _ => if d = least then some [4] else if d = secondB then some secondY else none

theorem onlyY {d : Word} {f : Word → Option Forest} {b : Forest} (v : R5ZYFirst.Native d)
    (ok : weak.applyBlock (transportY firstY) f d = some b) : SY d := by
  refine ⟨v,?_⟩
  intro h i
  obtain ⟨_,_,e⟩ := hasImage (D:=bSite) (g:=firstY) weak_source weak_support v ok h i
  unfold firstY at e
  split at e
  · exact .inl (by assumption)
  split at e
  · exact .inr (by assumption)
  contradiction

theorem onlyB {d : Forest} {f : Forest → Option Word} {b : Word} (v : R5ZSupportBT.Supplied d)
    (ok : ordinary.applyBlock (transportB firstB) f d = some b) : SB d := by
  refine ⟨v,?_⟩
  intro h i
  obtain ⟨_,_,e⟩ := hasImage (D:=ySite) (g:=firstB) ordinary_source ordinary_support v ok h i
  unfold firstB at e
  split at e
  · exact .inl (by assumption)
  split at e
  · exact .inr (by assumption)
  contradiction

end R5ZSiteTwo

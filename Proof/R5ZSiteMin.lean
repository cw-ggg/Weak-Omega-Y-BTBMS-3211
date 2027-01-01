import R5ZCantorSiteNative

/-! 两侧实头固定为最小头，保留树内原有的任意多层子树与低尾。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZSiteMin
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.Site
open R5Z.Cantor.Named (heads)
open R5ZRenameBT (least)
open Weak (Word)
open BTBMS (Forest)

def SY (d : Word) := R5ZYFirst.Native d ∧ ∀ h ∈ heads (ySite.tree d), h = [4]
def SB (d : Forest) := R5ZSupportBT.Supplied d ∧ ∀ h ∈ heads (bSite.tree d), h = least
def HY (h : Word) := R5ZZoneYRun.RealHead h ∧ h = [4]
def HB (h : Forest) := R5ZZoneBTRun.RealHead h ∧ h = least

section
variable {α : Type} [LinearOrder α] {A : Site α} {N : Names α} {S H : α → Prop}

private theorem restrictSource (a : A.Source N S H) (m : α) :
    A.Source N (fun d => S d ∧ ∀ h ∈ heads (A.tree d), h = m) (fun h => H h ∧ h = m) where
  ready := a.ready
  raw := a.raw
  one _ v := a.one _ v.1
  good _ v := a.good _ v.1
  real _ v h i := ⟨a.real _ v.1 h i,v.2 h i⟩
  recover _ v := a.recover _ v.1
  order _ _ v w := a.order _ _ v.1 w.1

private theorem restrictGraft (a : A.Graft N S H) (m : α) :
    A.Graft N (fun d => S d ∧ ∀ h ∈ heads (A.tree d), h = m) (fun h => H h ∧ h = m) := by
  intro t one real n good
  obtain ⟨v,eq⟩ := a t one (fun h i => (real h i).1) n good
  exact ⟨⟨v,by rw [eq]; exact fun h i => (real h i).2⟩,eq⟩

private theorem down (a : A.Source N S H) {m : α} (low : ∀ h, H h → m ≤ h)
    {d e : α} (v : S d) (w : S e) (all : ∀ h ∈ heads (A.tree e), h = m) (l : d < e) :
    ∀ h ∈ heads (A.tree d), h = m := by
  obtain ⟨x,t,p⟩ := a.one _ v
  obtain ⟨y,s,q⟩ := a.one _ w
  have o := (a.good _ v).ordered _ List.mem_cons_self
  have b := (a.order _ _ v w).mp l
  rw [p,q] at b
  rw [p] at o
  rw [q] at all
  have xy : x ≤ y := by
    cases b with
    | head k => exact k.le
    | kids | rest => exact le_rfl
  have xm := xy.trans (all y List.mem_cons_self).le
  intro h i
  refine le_antisymm (le_trans ?_ xm) (low _ (a.real _ v _ i))
  rw [p] at i
  change h ∈ x :: (heads t ++ []) at i
  rw [List.append_nil] at i
  cases o with
  | node _ _ cap _ =>
    rcases List.mem_cons.mp i with rfl|k
    · exact le_rfl
    exact cap _ k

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

theorem sourceY : ySite.Source Y SY HY := restrictSource weak_source [4]
theorem sourceB : bSite.Source B SB HB := restrictSource ordinary_source least

theorem graftY : ySite.Graft Y SY HY := restrictGraft weak_graft [4]
theorem graftB : bSite.Graft B SB HB := restrictGraft ordinary_graft least

theorem supportY : ySite.Support SY := fun _ v => weak_support _ v.1
theorem supportB : bSite.Support SB := fun _ v => ordinary_support _ v.1

theorem downY : ∀ d e, R5ZYFirst.Native d → SY e → d < e → SY d := by
  intro d e v w l
  refine ⟨v,down weak_source ?_ v w.1 w.2 l⟩
  intro h z
  obtain ⟨t,rfl,_⟩ := z.2
  cases t with
  | nil => exact le_rfl
  | cons => exact le_of_lt (List.Lex.cons List.Lex.nil)

theorem downB : ∀ d e, R5ZSupportBT.Supplied d → SB e → d < e → SB d := by
  intro d e v w l
  refine ⟨v,down ordinary_source ?_ v w.1 w.2 l⟩
  intro h z
  obtain ⟨cs,k⟩ := z.1.1.start
  rw [← R5ZPaste.node_cols h,k]
  cases cs with
  | nil => exact le_rfl
  | cons => exact le_of_lt ((R5Z.Phys.board_lt _ _).mpr (List.Lex.cons List.Lex.nil))

theorem realY : HY [4] := by
  have k : weak.blocks (Small.weak 0) = [[4]] := R5ZRenameY.tag_entry 0
  have v := (words.valid (fixedY 0)).2.1
  rw [k] at v
  exact ⟨⟨R5ZYFirst.native_iff.mp (v _ List.mem_cons_self),[],rfl,by intro _ i; contradiction⟩,rfl⟩

theorem realB : HB least := by
  have k : ordinary.blocks (R5ZFan.finite 0) = [least] := R5ZRenameBT.finite_scan 0
  have v := (forests.valid (fixedB 0)).2.1
  rw [k] at v
  exact ⟨⟨v _ List.mem_cons_self,List.not_mem_nil,List.not_mem_nil⟩,rfl⟩

theorem headPair : Pair weak Y HY ordinary B HB leastY leastB := by
  have y (f : Word → Option Forest) : weak.applyBlock leastY f [4] = some least := by
    rw [applyBlock,emptyY]; rfl
  have b (f : Forest → Option Word) : ordinary.applyBlock leastB f least = some [4] := by
    rw [applyBlock,emptyB]; rfl
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨_,rfl⟩ f _
    exact ⟨_,y f,realB,by rw [emptyB]; simp⟩
  · rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩ l
    exact (lt_irrefl _ l).elim
  · rintro _ ⟨_,rfl⟩ f _
    exact ⟨_,b f,realY,by rw [emptyY]; simp⟩
  · rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩ l
    exact (lt_irrefl _ l).elim
  rintro _ ⟨_,rfl⟩ f _ x e g _
  obtain rfl := Option.some.inj (e.symm.trans (y f))
  exact b g

theorem letters : Pair weak Y SY ordinary B SB (transportY leastY) (transportB leastB) :=
  Site.pair sourceY sourceB supportY supportB graftB weak_empty graftY ordinary_empty headPair

theorem onlyY {d : Word} {f : Word → Option Forest} {b : Forest} (v : R5ZYFirst.Native d)
    (ok : weak.applyBlock (transportY leastY) f d = some b) : SY d := by
  refine ⟨v,?_⟩
  intro h i
  obtain ⟨_,_,e⟩ := hasImage (D:=bSite) (g:=leastY) weak_source weak_support v ok h i
  unfold leastY at e
  split at e
  · assumption
  contradiction

theorem onlyB {d : Forest} {f : Forest → Option Word} {b : Word} (v : R5ZSupportBT.Supplied d)
    (ok : ordinary.applyBlock (transportB leastB) f d = some b) : SB d := by
  refine ⟨v,?_⟩
  intro h i
  obtain ⟨_,_,e⟩ := hasImage (D:=ySite) (g:=leastB) ordinary_source ordinary_support v ok h i
  unfold leastB at e
  split at e
  · assumption
  contradiction

/-- 逐次把已有树装在最小头下面，得到任意高的真实字母。 -/
private theorem deep {α : Type} [LinearOrder α] {A : Site α} {N : Names α}
    {S H T J : α → Prop} {m : α} (a : A.Source N S H) (v : S m)
    (b : A.Source N T J) (g : A.Graft N T J) (r : J m) (eq : ∀ h, J h → h = m)
    (n : ℕ) : ∃ d, T d ∧ n < Named.height (A.tree d) := by
  have empty : Codec.Native N [A.empty] := by
    obtain ⟨x,t,e⟩ := a.one _ v
    have k := (a.good _ v).native
    rw [e] at k
    intro z i
    exact k z (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,List.mem_append_right _ i⟩)
  have step (t : Named α α) (o : Named.Ordered t) (real : ∀ h ∈ heads t, J h)
      (k : Codec.Native N (Named.values t)) :
      ∃ d, T d ∧ Named.height t < Named.height (A.tree d) := by
    let s := Named.node m t (.tail A.empty)
    have good : Named.Admissible N (Named.height s) [s] := by
      refine ⟨⟨List.forall_mem_singleton.mpr le_rfl,?_⟩,List.forall_mem_singleton.mpr ?_⟩
      · intro z i
        obtain ⟨y,j,l⟩ := List.mem_flatMap.mp i
        obtain rfl := List.mem_singleton.mp j
        exact (List.mem_append.mp l).elim (k z) (empty z)
      exact .node o (.tail _) (fun h i => (eq h (real h i)).le) trivial
    have all : ∀ h ∈ heads s, J h := by
      change ∀ h ∈ m :: (heads t ++ []), J h
      rw [List.append_nil]; exact List.forall_mem_cons.mpr ⟨r,real⟩
    obtain ⟨u,e⟩ := g s ⟨_,_,rfl⟩ all _ good
    refine ⟨_,u,?_⟩
    rw [e]
    exact Nat.lt_succ_of_le (le_max_left _ _)
  induction n with
  | zero =>
    obtain ⟨d,u,l⟩ := step (.tail A.empty) (.tail _) (fun _ i => (List.not_mem_nil i).elim) empty
    exact ⟨d,u,lt_of_le_of_lt (Nat.zero_le _) l⟩
  | succ n ih =>
    obtain ⟨d,u,l⟩ := ih
    have p := b.good d u
    obtain ⟨e,w,k⟩ := step _ (p.ordered _ List.mem_cons_self) (b.real d u) (by simpa using p.native)
    exact ⟨e,w,Nat.lt_of_le_of_lt l k⟩

theorem deepY (n : ℕ) : ∃ d, SY d ∧ n < Named.height (ySite.tree d) :=
  deep weak_source (R5ZYFirst.native_iff.mpr realY.1.1) sourceY graftY realY (fun _ z => z.2) n

theorem deepB (n : ℕ) : ∃ d, SB d ∧ n < Named.height (bSite.tree d) :=
  deep ordinary_source realB.1.1 sourceB graftB realB (fun _ z => z.2) n

end R5ZSiteMin

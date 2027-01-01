import R5ZSiteTwoTree

/-! 实头空支撑。只需表中四个值就可在实际字母树上应用双向定理。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZSiteTwo
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.Site
open R5ZRenameBT (least)
open R5ZHeadWF (bFace yFace)
open Weak (Word)
open BTBMS (Forest)

theorem emptyY₂ : weak.support secondY = [] := by decide +kernel
theorem emptyB₂ : ordinary.support secondB = [] := by decide +kernel

private theorem at_two {g : WeakMap} {j : OrdinaryMap}
    (l : g [4] [] = some least) (l' : g secondY [] = some secondB)
    (r : j least [] = some [4]) (r' : j secondB [] = some secondY) :
    Pair weak Y HY ordinary B HB g j := by
  have y (f : Word → Option Forest) : weak.applyBlock g f [4] = some least := by
    rw [applyBlock,emptyY];exact l
  have y' (f : Word → Option Forest) : weak.applyBlock g f secondY = some secondB := by
    rw [applyBlock,emptyY₂];exact l'
  have b (f : Forest → Option Word) : ordinary.applyBlock j f least = some [4] := by
    rw [applyBlock,emptyB];exact r
  have b' (f : Forest → Option Word) : ordinary.applyBlock j f secondB = some secondY := by
    rw [applyBlock,emptyB₂];exact r'
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨_,rfl|rfl⟩ f _
    · exact ⟨_,y f,realB,by rw [emptyB];simp⟩
    exact ⟨_,y' f,realB₂,by rw [emptyB₂];simp⟩
  · rintro _ _ ⟨_,rfl|rfl⟩ ⟨_,rfl|rfl⟩ k f _ _ _ u v
    · exact (lt_irrefl _ k).elim
    · rw [y] at u;rw [y'] at v
      exact Option.some.inj u ▸ Option.some.inj v ▸ orderB
    · exact (orderY.not_gt k).elim
    exact (lt_irrefl _ k).elim
  · rintro _ ⟨_,rfl|rfl⟩ f _
    · exact ⟨_,b f,realY,by rw [emptyY];simp⟩
    exact ⟨_,b' f,realY₂,by rw [emptyY₂];simp⟩
  · rintro _ _ ⟨_,rfl|rfl⟩ ⟨_,rfl|rfl⟩ k f _ _ _ u v
    · exact (lt_irrefl _ k).elim
    · rw [b] at u;rw [b'] at v
      exact Option.some.inj u ▸ Option.some.inj v ▸ orderY
    · exact (orderB.not_gt k).elim
    exact (lt_irrefl _ k).elim
  rintro _ ⟨_,rfl|rfl⟩ f _ x e k _
  · obtain rfl := Option.some.inj (e.symm.trans (y f))
    exact b k
  obtain rfl := Option.some.inj (e.symm.trans (y' f))
  exact b' k

theorem headPair : Pair weak Y HY ordinary B HB firstY firstB := at_two rfl rfl rfl rfl

theorem letters : Pair weak Y SY ordinary B SB (transportY firstY) (transportB firstB) :=
  Site.pair sourceY sourceB supportY supportB graftB weak_empty graftY ordinary_empty headPair

private theorem on_empty {α β : Type} [LinearOrder α] [LinearOrder β]
    {A : Face α} {D : Face β} {N : Names α} {M : Names β} {x : α} {y : β} {g : α → Option β}
    (a : A.Model N) (b : D.Model M) (v : A.real x) (w : D.real y)
    (p : A.q.support x = []) (q : D.q.support y = []) (e : g x = some y) :
    A.alphabet D g x [] = some y := by
  have h : A.dense x = some x := a.law.identity _ v _ (by rw [p];simp)
  rw [Face.alphabet,h,Option.bind_some,e,Option.bind_some]
  exact b.law.identity _ w _ (by rw [q];simp)

variable {g : Heads.Forward} {j : Heads.Backward}

theorem on_first (l : g [4] = some least) (l' : g secondY = some secondB)
    (r : j least = some [4]) (r' : j secondB = some secondY) :
    Pair weak Y HY ordinary B HB (yFace.alphabet bFace g) (bFace.alphabet yFace j) :=
  at_two (on_empty Heads.weak_model Heads.ordinary_model realY.1 realB.1 emptyY emptyB l)
    (on_empty Heads.weak_model Heads.ordinary_model realY₂.1 realB₂.1 emptyY₂ emptyB₂ l')
    (on_empty Heads.ordinary_model Heads.weak_model realB.1 realY.1 emptyB emptyY r)
    (on_empty Heads.ordinary_model Heads.weak_model realB₂.1 realY₂.1 emptyB₂ emptyY₂ r')

theorem subpair (l : g [4] = some least) (l' : g secondY = some secondB)
    (r : j least = some [4]) (r' : j secondB = some secondY) :
    Pair weak Y SY ordinary B SB (Heads.letterY g) (Heads.letterB j) :=
  Site.pair sourceY sourceB supportY supportB graftB weak_empty graftY ordinary_empty (on_first l l' r r')

end R5ZSiteTwo

import R5TriAbsorbPush

namespace YNext.TreeBook
open OmegaY
open Row (bump)

/-- An ordered partition of the new leaves by old leaves. The endpoints describe
    the image of the A and B positions respectively. -/
structure Segments (F H : Frame) (c : ℕ) where
  orig : F.Ordered
  post : H.Ordered
  child : ℕ → Row → Row → Prop
  first : ℕ → Row → Row
  last : ℕ → Row → Row
  start : ∀ x s, child x s (first x s)
  finish : ∀ x s, child x s (last x s)
  later : ∀ ⦃x s t⦄, child x s t → s ≤ t
  bounds : ∀ ⦃x s t⦄, child x s t → first x s ≤ t ∧ t ≤ last x s
  strict : ∀ ⦃x s t r v⦄, child x s t → child x r v → s < r → t < v
  leaf : ∀ ⦃x s t⦄, In F x s → child x s t → In H x t
  cover : ∀ ⦃x t⦄, In H x t → ∃ s, In F x s ∧ child x s t
  frozen : ∀ ⦃x s t⦄, x < c → child x s t → t = s
  root : ∀ ⦃s⦄, In F c s → first c s = s
  send : ∀ ⦃x y s t⦄, F.arrow s x y → child x s t → child y s t ∧ H.arrow t x y
  pull : ∀ ⦃x y s t⦄, child y s t → H.arrow t x y → F.arrow s x y ∧ child x s t
  shared : ∀ ⦃x y s t⦄, c ≤ x → F.arrow s x y → child y s t → child x s t
  parent : ∀ ⦃x y s t⦄, c < y → MaxIn F s x y → child y s t → child x s t
  single : ∀ ⦃y s t⦄, c < y → NoIn F s y → child y s t → t = last y s
  next : ∀ ⦃x s d⦄, Adj F x s d → Adj H x (last x s) d ∧
    first x (bump s d) = bump (last x s) d
  limit : H.limit = F.limit
  top : ∀ x, first x F.limit = F.limit

variable {F G H : Frame} {c x y K l u : ℕ} {a b s t r v : Row}
namespace Segments
variable (S : Segments F G c)

theorem incoming (h : S.child y s t) : G.arrow t x y ↔ F.arrow s x y ∧ S.child x s t :=
  ⟨S.pull h,fun e => (S.send e.1 e.2).2⟩

theorem max_iff (q : c < y) (h : S.child y s t) : MaxIn G t x y ↔ MaxIn F s x y := by
  have keepMax {z} (m : MaxIn F s z y) : MaxIn G t z y :=
    ⟨(S.send m.edge (S.parent q m h)).2,fun _ e => m.greatest (S.pull h e).1⟩
  refine ⟨fun m => ?_,keepMax⟩
  rcases S.orig.parent_cases s y with n|⟨z,w⟩
  · exact (n _ (S.pull h m.edge).1).elim
  exact (m.unique (keepMax w)).symm ▸ w

theorem no_iff (q : c < y) (h : S.child y s t) : NoIn G t y ↔ NoIn F s y := by
  refine ⟨fun n => ?_,fun n x e => n x (S.pull h e).1⟩
  rcases S.orig.parent_cases s y with w|⟨x,m⟩
  · exact w
  exact (n x ((S.max_iff q h).mpr m).edge).elim

theorem first_eq (e : F.arrow s x y) : S.first x s = S.first y s := by
  refine le_antisymm ?_ (S.bounds (S.send e (S.start x s)).1).1
  rcases lt_or_ge x c with h|h
  · rw [S.frozen h (S.start x s)]
    exact S.later (S.start y s)
  exact (S.bounds (S.shared h e (S.start y s))).1

theorem interval (m : In F x s) : S.child x s t ↔
    In G x t ∧ S.first x s ≤ t ∧ t ≤ S.last x s := by
  refine ⟨fun h => ⟨S.leaf m h,S.bounds h⟩,?_⟩
  rintro ⟨n,lo,hi⟩
  obtain ⟨r,_,p⟩ := S.cover n
  rcases lt_trichotomy s r with v|rfl|v
  · exact (hi.not_gt (S.strict (S.finish x s) p v)).elim
  · exact p
  exact (lo.not_gt (S.strict p (S.start x s) v)).elim

def refl (o : F.Ordered) (c : ℕ) : Segments F F c where
  orig := o
  post := o
  child _ s t := t = s
  first _ := id
  last _ := id
  start _ _ := rfl
  finish _ _ := rfl
  later := fun _ _ _ h => h.ge
  bounds := fun _ _ _ h => ⟨h.ge,h.le⟩
  strict := by rintro _ _ _ _ _ rfl rfl h; exact h
  leaf := by rintro _ _ _ e rfl; exact e
  cover := fun _ _ e => ⟨_,e,rfl⟩
  frozen := fun _ _ _ _ h => h
  root := fun _ _ => rfl
  send := by rintro _ _ _ _ e rfl; exact ⟨rfl,e⟩
  pull := by rintro _ _ _ _ rfl e; exact ⟨e,rfl⟩
  shared := fun _ _ _ _ _ _ h => h
  parent := fun _ _ _ _ _ _ h => h
  single := fun _ _ _ _ _ h => h
  next := fun _ _ _ e => ⟨e,rfl⟩
  limit := rfl
  top _ := rfl

def trans (T : Segments G H c) : Segments F H c where
  orig := S.orig
  post := T.post
  child x s t := ∃ r, S.child x s r ∧ T.child x r t
  first x s := T.first x (S.first x s)
  last x s := T.last x (S.last x s)
  start x s := ⟨_,S.start x s,T.start x _⟩
  finish x s := ⟨_,S.finish x s,T.finish x _⟩
  later := by
    rintro _ _ _ ⟨_,h,k⟩
    exact (S.later h).trans (T.later k)
  bounds := by
    rintro x s t ⟨r,h,k⟩
    constructor
    · rcases (S.bounds h).1.lt_or_eq with p|p
      · exact (T.strict (T.start x _) k p).le
      rw [p]; exact (T.bounds k).1
    rcases (S.bounds h).2.lt_or_eq with p|p
    · exact (T.strict k (T.finish x _) p).le
    rw [←p]; exact (T.bounds k).2
  strict := by
    rintro _ _ _ _ _ ⟨_,h,k⟩ ⟨_,m,n⟩ v
    exact T.strict k n (S.strict h m v)
  leaf := by
    rintro _ _ _ e ⟨_,h,k⟩
    exact T.leaf (S.leaf e h) k
  cover := by
    intro x t e
    obtain ⟨r,m,k⟩ := T.cover e
    obtain ⟨s,n,h⟩ := S.cover m
    exact ⟨_,n,_,h,k⟩
  frozen := by
    rintro _ _ _ q ⟨_,h,k⟩
    exact (T.frozen q k).trans (S.frozen q h)
  root := fun _ m => (T.root (S.leaf m (S.start c _))).trans (S.root m)
  send := by
    rintro _ _ _ _ e ⟨_,h,k⟩
    obtain ⟨m,f⟩ := S.send e h
    obtain ⟨n,g⟩ := T.send f k
    exact ⟨⟨_,m,n⟩,g⟩
  pull := by
    rintro _ _ _ _ ⟨_,h,k⟩ g
    obtain ⟨f,n⟩ := T.pull k g
    obtain ⟨e,m⟩ := S.pull h f
    exact ⟨e,_,m,n⟩
  shared := by
    rintro _ _ _ _ q e ⟨_,h,k⟩
    have m := S.shared q e h
    exact ⟨_,m,T.shared q (S.send e m).2 k⟩
  parent := by
    rintro _ _ _ _ q m ⟨_,h,k⟩
    exact ⟨_,S.parent q m h,T.parent q ((S.max_iff q h).mpr m) k⟩
  single := by
    rintro _ _ _ q n ⟨_,h,k⟩
    rw [T.single q ((S.no_iff q h).mpr n) k,S.single q n h]
  next := by
    intro x s d h
    obtain ⟨e,w⟩ := S.next h
    rw [w]; exact T.next e
  limit := T.limit.trans S.limit
  top x := by rw [S.top,← S.limit,T.top]

end Segments
end YNext.TreeBook

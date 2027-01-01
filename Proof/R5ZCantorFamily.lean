import R5ZCantorLocal
/-! Jointly replace every zone and compare the two full lists of names. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Cantor
open R5Z.Cantor.Small (Label score limit)
open Ordinal hiding zero
open scoped Ordinal
variable {α β γ : Type}

namespace Table
variable {f : α → Option β} {xs : List α} {ys : List β} {R : α → β → Prop}

theorem map_iff : xs.mapM f = some ys ↔ Parallel f xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Parallel]
  | cons a xs ih =>
    rw [List.mapM_cons]
    cases e : f a with
    | none => cases ys <;> simp [Parallel,e]
    | some b =>
      cases ys with
      | nil => cases xs.mapM f <;> simp [Parallel]
      | cons y ys =>
        simp only [Parallel] at ih ⊢
        cases g : xs.mapM f <;> simp [e,← ih,g]

theorem map_all : (∃ ys, xs.mapM f = some ys) ↔ ∀ x ∈ xs, ∃ y, f x = some y := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons,List.forall_mem_cons,← ih]
    cases f x <;> cases xs.mapM f <;> simp

theorem memberLeft (p : List.Forall₂ R xs ys) {x : α} (h : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction p with
  | nil => contradiction
  | cons k _ ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨_,List.mem_cons_self,k⟩
    obtain ⟨y,g,b⟩ := ih m
    exact ⟨y,List.mem_cons_of_mem _ g,b⟩

theorem memberRight (p : List.Forall₂ R xs ys) {y : β} (h : y ∈ ys) : ∃ x ∈ xs, R x y :=
  memberLeft (R:=fun a b => R b a) p.flip h

theorem reverse_map {g : β → Option α} (p : xs.mapM f = some ys)
    (h : ∀ x ∈ xs, ∀ y, f x = some y → g y = some x) : ys.mapM g = some xs := by
  apply map_iff.mpr
  have q := map_iff.mp p
  clear p
  unfold Parallel at *
  induction q with
  | nil => exact .nil
  | cons k _ ih => exact .cons (h _ List.mem_cons_self _ k) (ih (fun _ m => h _ (.tail _ m)))
end Table

namespace Codec
open Table (compress)
variable [LinearOrder α] {C : Codec α} {N : Names α} {xs ys : List α}

def directory (C : Codec α) (xs : List α) := Table.names (xs.map C.read)
def replace (C : Codec α) (xs : List α) := xs.mapM (C.lower (C.directory xs))

def Native (N : Names α) (xs : List α) := ∀ x ∈ xs, ∃ a : N.point, N.raw a = x

structure Ready (C : Codec α) (N : Names α) : Prop extends C.Correct N where
  lt : Accurate N.score (fun x y => decide (x < y))

theorem word_ready : words.Ready Y := ⟨words_ok,fun x y b c => by simpa [Ylt] using ylt x y b c⟩
theorem forest_ready : forests.Ready B := ⟨forests_ok,fun x y b c => by simpa [Blt] using blt x y b c⟩

namespace Ready
variable (p : C.Ready N) (n : Native N xs)
include p n

theorem normal_all : ∀ a ∈ xs.map C.read, Normal N.score a.term := by
  intro a m
  obtain ⟨x,l,rfl⟩ := List.mem_map.mp m
  obtain ⟨b,rfl⟩ := n x l
  exact (p.read b).1

theorem valid : Table.Valid N.score (C.directory xs) := Table.valid p.lt (p.normal_all n)

theorem replace_all : ∃ ys, C.replace xs = some ys := by
  apply Table.map_all.mpr
  intro x m
  have e := List.mem_map_of_mem (f:=C.read) m
  obtain ⟨_,k⟩ := Table.full e
  obtain ⟨_,b,_⟩ := p.toCorrect.lower_zone (p.valid n) (p.normal_all n _ e) k
  exact ⟨_,b⟩

theorem at_zone {x y : α} (m : x ∈ xs) (e : C.lower (C.directory xs) x = some y) :
    ∃ z : N.point, N.raw z = y ∧ N.rank z < limit ∧
      ∃ t, compress (C.directory xs) (C.read x) = some t ∧ N.rank z = val score t.term ∧ C.Encoded y t := by
  have o := List.mem_map_of_mem (f:=C.read) m
  obtain ⟨t,k⟩ := Table.full o
  obtain ⟨z,b,v,h,l⟩ := p.toCorrect.lower_zone (p.valid n) (p.normal_all n _ o) k
  rw [e] at b
  obtain rfl := Option.some.inj b
  exact ⟨_,rfl,l,_,k,v,h⟩

theorem unreplace (g : C.replace xs = some ys) :
    ys.mapM (C.rename (C.high (C.directory xs))) = some xs := by
  apply Table.reverse_map g
  intro x m y e
  obtain ⟨a,rfl⟩ := n x m
  obtain ⟨_,_,_,_,b,_,h⟩ := p.at_zone n m e
  exact p.toCorrect.unlower (p.valid n).order b h

theorem every (g : C.replace xs = some ys) : Native N ys ∧
    ∀ y ∈ ys, N.score y < limit := by
  have aux (y) (h : y ∈ ys) : ∃ b : N.point, N.raw b = y ∧ N.rank b < limit := by
    obtain ⟨x,m,e⟩ := Table.memberRight (Table.map_iff.mp g) h
    obtain ⟨b,i,l,_⟩ := p.at_zone n m e
    exact ⟨b,i,l⟩
  constructor
  · intro y h
    obtain ⟨b,i,_⟩ := aux _ h
    exact ⟨b,i⟩
  intro y h
  obtain ⟨b,rfl,l⟩ := aux _ h
  rwa [N.read]

theorem member (g : C.replace xs = some ys) (y : α) : y ∈ C.directory ys ↔
    ∃ i < (C.directory xs).length, y = C.tag i := by
  rw [directory,Table.inside]
  constructor
  · rintro ⟨a,m,q⟩
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,j,e⟩ := Table.memberRight (Table.map_iff.mp g) h
    obtain ⟨_,_,_,t,b,_,k⟩ := p.at_zone n j e
    obtain ⟨i,o,r,_⟩ := (p.toCorrect.exact k y).mp q
    exact ⟨i,(Table.used (p.valid n) (p.normal_all n) i).mpr
      ⟨_,List.mem_map_of_mem j,_,b,o⟩,r⟩
  rintro ⟨i,l,rfl⟩
  obtain ⟨a,h,t,b,o⟩ := (Table.used (p.valid n) (p.normal_all n) i).mp l
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨v,k,e⟩ := Table.memberLeft (Table.map_iff.mp g) m
  obtain ⟨_,_,_,u,w,_,r⟩ := p.at_zone n m e
  obtain rfl := Option.some.inj (b.symm.trans w)
  exact ⟨_,List.mem_map_of_mem k,(p.toCorrect.exact r _).mpr ⟨i,o,rfl,p.index _⟩⟩

omit n in
theorem tag_order : StrictMono C.tag := by
  intro i j l
  have h (k : ℕ) : ω ^ N.score (C.tag k) = N.score (C.tag k) := by rw [p.tag,Small.epsilon]
  have v := p.lt _ _ (h i) (h j)
  rw [decide_eq_true_eq,p.tag,p.tag] at v
  exact v.mpr (Small.increase l)

theorem exact_directory (g : C.replace xs = some ys) :
    C.directory ys = (List.range (C.directory xs).length).map C.tag := by
  apply List.Pairwise.eq_of_mem_iff (p.valid (p.every n g).1).order
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun l => p.tag_order l)
  intro y
  rw [p.member n g]
  simp only [List.mem_map,List.mem_range,eq_comm (a:=y)]

end Ready
end Codec
end R5Z.Cantor

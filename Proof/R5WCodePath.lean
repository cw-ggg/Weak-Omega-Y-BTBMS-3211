import R4Reverse
import R4ValidityCofinal

/-! External histories. No accessibility or source well-order is needed for extension. -/
set_option autoImplicit false
namespace R5WCode
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WeakE Relation
open OneY.PairPTO.ACA OmegaY.PTO.Gap

abbrev Test := Expr → Nat → Bool
abbrev Data := Nat × List Nat × Nat

def record (j : Nat) (js : List Nat) (w : Nat) := Encodable.encode (j, js, w) + 1

def read (n : Nat) (C : Test) : Nat → Option Expr
  | 0 => some (Fn n)
  | i+1 =>
    let p := Denumerable.ofNat Data i
    (walk (Fn n) (p.1 :: p.2.1)).bind fun x => if C x p.2.2 then some x else none

def carrier (n : Nat) (C : Test) (i : Nat) : Prop := (read n C i).isSome = true

def word (n : Nat) (C : Test) (i : Nat) := (read n C i).getD .nil

def earlier (n : Nat) (C : Test) (i j : Nat) : Prop :=
  ExprLt (word n C i) (word n C j) ∨ (word n C i = word n C j ∧ i < j)

/-- Completeness of a terminal check is required only on true strict descendants. -/
def Total (n : Nat) (C : Test) : Prop :=
  ∀ x, TransGen Raw.Step x (Fn n) → ∃ w, C x w = true

/-- Standard specifications of two program indices, separate from any external WO proof. -/
structure Spec (n : Nat) (C : Test) (d r : Nat) : Prop where
  dom : ∀ i, standard d i i ↔ carrier n C i
  rel : ∀ i j, standard r i j ↔ earlier n C i j

variable {n i j d r : Nat} {C : Test} {x y : Expr}

theorem read_record {k : Nat} {ks : List Nat} {w : Nat} :
    read n C (record k ks w) = some x ↔ walk (Fn n) (k :: ks) = some x ∧ C x w = true := by
  simp only [record, read, Denumerable.ofNat_encode, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨z, hz, h⟩
    split at h
    · cases h; exact ⟨hz, by assumption⟩
    · contradiction
  · rintro ⟨hx, ok⟩
    exact ⟨x, hx, by rw [if_pos ok]⟩

theorem path_iff : TransGen Raw.Step x y ↔ ∃ k ks, walk y (k :: ks) = some x := by
  constructor
  · intro h
    obtain ⟨z, rest, ne, k, hk⟩ := TransGen.tail'_iff.mp h
    obtain ⟨ks, hs⟩ := path_walk rest
    exact ⟨k, ks, by rw [walk, if_neg ne, hk, Option.bind_some, hs]⟩
  · rintro ⟨k, ks, e⟩
    rw [walk] at e
    split at e
    · contradiction
    next ne =>
      obtain ⟨z, hz, hx⟩ := Option.bind_eq_some_iff.mp e
      exact .tail' (walk_path hx) ⟨ne, k, hz⟩

theorem positive_iff : (∃ i, 0 < i ∧ read n C i = some x) ↔
    TransGen Raw.Step x (Fn n) ∧ ∃ w, C x w = true := by
  rw [path_iff]
  constructor
  · rintro ⟨_ | i, hi, e⟩
    · exact False.elim (Nat.lt_irrefl _ hi)
    let p := Denumerable.ofNat Data i
    have eq : record p.1 p.2.1 p.2.2 = i+1 := congrArg Nat.succ (Denumerable.encode_ofNat (α := Data) i)
    rw [← eq, read_record] at e
    exact ⟨⟨_, _, e.1⟩, _, e.2⟩
  · rintro ⟨⟨k,ks,h⟩,w,ok⟩
    exact ⟨record k ks w, Nat.succ_pos _, read_record.mpr ⟨h,ok⟩⟩

theorem source (h : read n C i = some x) :
    (i = 0 ∧ x = Fn n) ∨ TransGen Raw.Step x (Fn n) := by
  cases i with
  | zero => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | succ i => exact .inr (positive_iff.mp ⟨_, Nat.succ_pos i, h⟩).1

theorem generated (h : read n C i = some x) : Generated x := by
  rcases source h with ⟨_,rfl⟩ | path
  · exact generatedFn _
  · obtain ⟨m,hm⟩ := generatedFn n
    exact ⟨m,path.to_reflTransGen.trans hm⟩

theorem word_eq (h : read n C i = some x) : word n C i = x := by rw [word,h]; rfl

theorem extend (ok : Total n C) (h : read n C i = some x) (s : Raw.Step y x) :
    ∃ j, 0 < j ∧ read n C j = some y ∧ earlier n C j i := by
  have path : TransGen Raw.Step y (Fn n) := by
    rcases source h with ⟨_,rfl⟩ | p
    · exact .single s
    · exact p.head s
  obtain ⟨j,hj,e⟩ := positive_iff.mpr ⟨path,ok _ path⟩
  refine ⟨j,hj,e,.inl ?_⟩
  rw [word_eq e,word_eq h]
  obtain ⟨ne,k,hk⟩ := s
  exact R4Validity.fs_lt (generated h) ne hk

theorem Spec.extend (P : Spec n C d r) (ok : Total n C) (h : read n C i = some x)
    (s : Raw.Step y x) : ∃ j, standard d j j ∧ read n C j = some y ∧ standard r j i := by
  obtain ⟨j,_,e,l⟩ := R5WCode.extend ok h s
  exact ⟨j,(P.dom _).mpr (by rw [carrier,e]; rfl),e,(P.rel _ _).mpr l⟩

end R5WCode

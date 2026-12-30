import R5SeriesFigureGateEnd

/-! 输入结构只需从末列向上恢复一次，再核对完整输入。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank doubles)
open Affine (num)
open All (first erase Bare)
open R5PointAnchor (bare)
open Grid (dbl)
open BTBMS (Forest)
variable {p q t : Data} {K i j N r n : ℕ} {s : List ℕ} {x : Forest}

def undoY (s : List ℕ) (i : ℕ) := s.take (i+2) ++ [num s (i+2)+1]

def undoB (x : Forest) (i : ℕ) : Forest :=
  .node (x.cols.take i ++ [[(Digit.parent x i,.empty),(0,.empty)]])

theorem Roof.undoY_eq (a : Roof K i r q) : undoY (erase q i).1 i = q.1 := by
  have v := a.length
  have p := a.first_num
  rw [undoY,a.floor_digit,Nat.sub_add_cancel (by omega)]
  have e : (erase q i).1.take (i+2) = q.1.take (i+2) := by
    rw [erase,List.take_append_of_le_length (by rw [List.length_take];omega),List.take_take,min_self]
  rw [e,← All.take_digit (by omega : i+2 < q.1.length),← v,List.take_length]

theorem Roof.undoB_eq (a : Roof K i r q) (h : 0 < r) : undoB (erase q i).2 i = q.2 := by
  have f := (a.bare h).col
  have u : Digit.parent (erase q i).2 i = r := by rw [Digit.parent_eq,top,f];rfl
  have b := congrArg cols a.flat_cut
  rw [Gate.flat,if_pos h,cols_cut,cols_cut] at b
  have v := List.take_add_one (l:=cols q) (i:=i)
  rw [List.take_of_length_le a.len.le,a.mark] at v
  apply R4Validity.enc_injective;apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [undoB,u,R4Validity.columns,BTBMS.Tree.cols,List.map_append,List.map_take,← R4Validity.columns]
  change (cols (erase q i)).take i ++ _ = cols q
  rw [b]
  exact Eq.trans (by simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl) v.symm

def verify (i : ℕ) (q : Data) : Bool := decide
  (doubles.toOrdinary q.1 = some q.2 ∧ 3 ≤ i ∧ width q = i+1 ∧ top q i = 0 ∧ 0 < first q.2 i)

theorem verified (i : ℕ) (q : Data) : verify i q = true ↔ ∃ K r, Roof K i r q ∧ 0 < r := by
  rw [verify,decide_eq_true_eq,show doubles.toOrdinary = All.toOrdinary from rfl,All.graph]
  constructor
  · rintro ⟨⟨K,g⟩,d,l,z,h⟩
    change Good K q at g
    have b := (All.column g (i:=i) (by omega) (by omega)).2.2.2.2
    rw [Digit.parent_eq,z] at b
    exact ⟨K,_,⟨g,d,l,b⟩,h⟩
  rintro ⟨K,r,a,h⟩
  exact ⟨⟨K,a.good⟩,a.wide,a.len,top_dbl a.mark,a.public.1.symm ▸ h⟩

structure View (α : Type) where
  key : Data → α
  size : α → ℕ
  build : α → ℕ → Data
  eq : ∀ {K i r q}, Roof K i r q → 0 < r → size (key (erase q i)) = i ∧ build (key (erase q i)) i = q

def viewY : View (List ℕ) where
  key := Prod.fst
  size s := s.length-3
  build s i := (undoY s i,All.encode (undoY s i))
  eq a h := by rw [(a.bare h).size,a.undoY_eq,All.encode_eq a.good];simp

def viewB : View Forest where
  key := Prod.snd
  size x := x.cols.length-1
  build x i := (All.decode (undoB x i),undoB x i)
  eq a h := by rw [← Nest.Floor.wide,(a.bare h).width,a.undoB_eq h,All.decode_eq a.good];simp

def Domain (p : Data) := ∃ K i, End K i p

namespace View
variable {α : Type} [DecidableEq α]

def run (v : View α) (s : α) : Option Data :=
  let i := v.size s
  let q := v.build s i
  if verify i q ∧ v.key (erase q i) = s then some (erase q i) else none

theorem graph (v : View α) (s : α) (p : Data) : v.run s = some p ↔ Domain p ∧ v.key p = s := by
  simp only [run,ite_eq_iff,Option.some.injEq,reduceCtorEq,and_false,or_false,verified]
  constructor
  · rintro ⟨⟨⟨K,r,h,f⟩,e⟩,rfl⟩
    exact ⟨⟨K,_,r,_,h,f,rfl⟩,e⟩
  rintro ⟨⟨K,i,r,q,b,h,rfl⟩,rfl⟩
  obtain ⟨u,e⟩ := v.eq b h
  rw [u,e]
  exact ⟨⟨⟨_,_,b,h⟩,rfl⟩,rfl⟩

end View
end R5Series.Figure.Gate

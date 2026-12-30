import R5SeriesFigureAnchorBump

/-! 递归语法。整秩层用完整双头或任意正父号单出口。指标层还允许秩一、后继和原有混合幂式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank doubles)
open Nest (Matched Block)
open BTBMS (Forest)
variable {K j r i : ℕ} {p q s t : Data} {δ : Bool}

inductive Piece (K : ℕ) : Bool → Data → Prop
  | good {p : Data} {δ : Bool} (a : Good K p) : Piece K δ p
  | unit : Piece K true (Gate.unit K)
  | block {p : Data} (a : Block K true p) : Piece K true p
  | succ {p : Data} (a : Piece K true p) : Piece K true (bump p)
  | port {j r : ℕ} {p q : Data} {δ : Bool} (a : Roof K j r p) (g : 0 < r) (d : Piece K true q)
      (l : q.2 < p.2) : Piece K δ (pack j r p q)

namespace Piece

theorem short (t : Piece K δ p) : Short K p := by
  induction t with
  | good g => exact short_good g
  | unit => exact short_unit _
  | block b => exact short_block b
  | succ _ ih => exact ih.bump
  | port a g _ l ih =>
    obtain ⟨m,w⟩ := occupy a g ih.1 l
    exact ⟨.matched m,w.trans (All.double a.good).below⟩

theorem matched (t : Piece K false p) : Matched K p := by
  cases t with
  | good g => exact level g
  | port a g d l => exact (occupy a g d.short.1 l).1

theorem equal (u : Piece K δ p) (v : Piece K δ q) : p.1 = q.1 ↔ p.2 = q.2 := u.short.1.equal v.short.1

theorem tier (u : Piece K false p) : tierY p.1 = K ∧ tierB p.2 = K := by
  refine ⟨u.matched.tier,?_⟩
  cases u with
  | good g => exact g.tier.2
  | @port j r p q _ a g d l =>
    have t := (occupy a g d.short.1 l).1.rank
    have w := (show Occupied K j r p (pack j r p q) from ⟨_,d.short.1,l,rfl⟩).window a g
    have z := a.wide
    have k := a.good.tier.2
    rw [tierB,← List.getElem?_take_of_lt (by omega : 1 < j)] at k ⊢
    have e := w.before t
    unfold cols at e;rw [e];exact k

theorem band (a : Piece K false p) : Band K p := by
  refine ⟨a.matched.rank,a.matched.header.symm.trans_le (pre_le _ _),?_⟩
  exact (lt a.matched.rank (eight K)).mpr a.short.2

theorem lift (a : Piece K false p) : Piece K true p := by
  cases a with
  | good t => exact .good t
  | port w g d l => exact .port w g d l

end Piece

structure Reader (α : Type) where
  key : Data → α
  size : α → ℕ
  tier : α → ℕ
  index : α → ℕ
  head : α → Data
  body : α → α
  prev : α → α
  final : α → Bool
  check : ∀ p, final (key (bump p)) = true
  base : α → Option Data
  block : α → Option Data
  unique : ∀ {K δ p q}, Piece K δ p → Piece K δ q → key p = key q → p = q
  layer : ∀ {K p}, Piece K false p → tier (key p) = K
  base_eq : ∀ s p, base s = some p ↔ (∃ K, Good K p) ∧ key p = s
  block_eq : ∀ s p, block s = some p ↔ (∃ K, Block K true p) ∧ key p = s
  small : ∀ p, size (key (bump p)) = size (key p)+1 ∧ prev (key (bump p)) = key p
  read : ∀ {K j r p q}, Roof K j r p → 0 < r → Index K q → q.2 < p.2 →
    let s := key (pack j r p q)
    index s = j ∧ head s = p ∧ body s = key q ∧ size s = j + size (key q)

namespace Reader

theorem block_pair {α : Type} [DecidableEq α] (v : Nest.Board α) (s : α) (p : Data) :
    v.parse (v.size s) true s = some p ↔ (∃ K, Block K true p) ∧ v.key p = s := by
  refine ⟨v.sound _ _,?_⟩
  rintro ⟨⟨_,t⟩,rfl⟩;exact v.complete t le_rfl

def weak : Reader (List ℕ) where
  key := Prod.fst
  size := List.length
  tier := tierY
  index := indexY
  head := headY
  body := bodyY
  prev := List.dropLast
  final s := s.getLast? == some 2
  check p := by simp [bump]
  base s := (doubles.toOrdinary s).map (s,·)
  block s := Nest.boardY.parse s.length true s
  unique := fun a b e => Prod.ext e ((a.equal b).mp e)
  layer a := a.tier.1
  base_eq := by
    rintro s ⟨u,x⟩
    simp only [Option.map_eq_some_iff,Prod.mk.injEq,show doubles.toOrdinary = All.toOrdinary from rfl,All.graph]
    constructor
    · rintro ⟨_,h,rfl,rfl⟩;exact ⟨h,rfl⟩
    rintro ⟨h,rfl⟩;exact ⟨_,h,rfl,rfl⟩
  block_eq := block_pair Nest.boardY
  small p := by simp [bump]
  read := by
    intro K j r p q a g d l
    obtain ⟨i,_,w,_,t,_⟩ := unpack a g d l
    exact ⟨i,w,congrArg Prod.fst t,length_pack a g d l⟩

def ordinary : Reader Forest where
  key := Prod.snd
  size x := x.cols.length
  tier := tierB
  index := indexB
  head := headB
  body := bodyB
  prev x := .node x.cols.dropLast
  final x := x.cols.getLast? == some []
  check p := by simp [bump,BTBMS.Tree.cols]
  base x := (doubles.toWeak x).map (·,x)
  block x := Nest.boardB.parse x.cols.length true x
  unique := fun a b e => Prod.ext ((a.equal b).mpr e) e
  layer a := a.tier.2
  base_eq := by
    rintro x ⟨s,y⟩
    simp only [Option.map_eq_some_iff,Prod.mk.injEq,← doubles.inverse,
      show doubles.toOrdinary = All.toOrdinary from rfl,All.graph]
    constructor
    · rintro ⟨_,h,rfl,rfl⟩;exact ⟨h,rfl⟩
    rintro ⟨h,rfl⟩;exact ⟨_,h,rfl,rfl⟩
  block_eq := block_pair Nest.boardB
  small := by rintro ⟨_,⟨_⟩⟩;simp [bump,BTBMS.Tree.cols]
  read := by
    intro K j r p q a g d l
    obtain ⟨_,i,_,w,t,_⟩ := unpack a g d l
    have v := width_pack a q
    rw [Nest.Floor.wide,Nest.Floor.wide] at v
    exact ⟨i,w,congrArg Prod.snd t,v⟩

end Reader
end R5Series.Figure.Gate

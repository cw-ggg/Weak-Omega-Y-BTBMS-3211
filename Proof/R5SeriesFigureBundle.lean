import R5SeriesFigureSame

/-! 逐个检查切点，识别任意公开点的单头和任意次尾列重复。 -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace R5Series.Figure.Nest.Floor
open BTBMS (Forest Tree)
variable {K j i m n : ℕ} {p q : Data}

inductive Bundle : Data → Prop
  | tip {K : ℕ} {p : Data} (h : Reach K p) : Bundle (single p)
  | repeatAt {K : ℕ} {p : Data} (h : Reach K p) (n : ℕ) : Bundle (many p n)

theorem Bundle.rank (h : Bundle p) : R5Translator.EqualRank p.1 p.2 := by
  cases h with
  | tip a => exact (single_matched a).rank
  | repeatAt a n => exact (repeats a n).2.rank

structure View (α : Type) extends Reader α where
  take : α → ℕ → α
  tip : ∀ p, take (key (single p)) (size (key p)) = key p ∧
    size (key (single p)) = size (key p)+1
  copy : ∀ p n, take (key (many p n)) (size (key p)) = key p ∧
    size (key (many p n)) = size (key p)+n
  same : ∀ {p q}, Bundle p → Bundle q → key p = key q → p = q

def viewY : View (List ℕ) where
  toReader := readerY
  take s j := s.take j
  tip p := by simp [readerY,single]
  copy p n := by simp [readerY,many]
  same := fun h f e => Prod.ext e ((h.rank.identify f.rank).mp e)

def viewB : View Forest where
  toReader := readerB
  take x j := .node (x.cols.take j)
  tip p := by rcases p with ⟨_,⟨_⟩⟩;simp [readerB,single,Tree.cols]
  copy p n := by rcases p with ⟨_,⟨_⟩⟩;simp [readerB,many,Tree.cols]
  same := fun h f e => Prod.ext ((h.rank.identify f.rank).mpr e) e

namespace View
variable {α : Type} [DecidableEq α] {r : View α} {s : α}

def check (r : View α) (s : α) (j : ℕ) : Option Data := do
  let p ← r.read (r.take s j)
  if r.key (single p) = s then some (single p)
  else
    let t := many p (r.size s-j)
    if r.key t = s then some t else none

def run (r : View α) (s : α) : Option Data := (List.range (r.size s+1)).findSome? (r.check s)

theorem checked (e : r.check s j = some p) : Bundle p ∧ r.key p = s := by
  cases a : r.read (r.take s j) with
  | none => simp [check,a] at e
  | some q =>
    obtain ⟨⟨K,h⟩,_⟩ := (r.graph _ _).mp a
    simp only [check,a,bind,Option.bind_some] at e
    split at e
    · next z => rw [← Option.some.inj e];exact ⟨.tip h,z⟩
    split at e
    · next z => rw [← Option.some.inj e];exact ⟨.repeatAt h _,z⟩
    contradiction

theorem sound (e : r.run s = some p) : Bundle p ∧ r.key p = s := by
  obtain ⟨_,_,_,_,g,_⟩ := List.findSome?_eq_some_iff.mp e
  exact checked g

theorem known (r : View α) (a : Bundle p) : r.run (r.key p) = some p := by
  suffices r.run (r.key p) ≠ none by
    obtain ⟨q,v⟩ := Option.ne_none_iff_exists'.mp this
    obtain ⟨b,h⟩ := sound v
    rw [v,r.same b a h]
  intro z
  have fail := List.findSome?_eq_none_iff.mp z
  cases a with
  | @tip K p h =>
    have e := fail (r.size (r.key p)) (List.mem_range.mpr (by rw [(r.tip p).2];omega))
    have f := (r.graph _ _).mpr (show (∃ K, Reach K p) ∧ r.key p = r.key p from ⟨⟨K,h⟩,rfl⟩)
    simp [check,(r.tip p).1,f] at e
  | @repeatAt K p h n =>
    have e := fail (r.size (r.key p)) (List.mem_range.mpr (by rw [(r.copy p n).2];omega))
    have f := (r.graph _ _).mpr (show (∃ K, Reach K p) ∧ r.key p = r.key p from ⟨⟨K,h⟩,rfl⟩)
    simp only [check,(r.copy p n).1,(r.copy p n).2,f,bind,Option.bind_some,Nat.add_sub_cancel_left,
      if_true] at e
    split at e <;> contradiction

theorem run_graph (r : View α) (s : α) (p : Data) :
    r.run s = some p ↔ Bundle p ∧ r.key p = s := by
  refine ⟨sound,?_⟩
  rintro ⟨a,rfl⟩;exact r.known a

end View
end R5Series.Figure.Nest.Floor

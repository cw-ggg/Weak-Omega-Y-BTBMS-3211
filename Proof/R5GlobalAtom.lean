import R5GlobalPrincipal

/-! 任意双向保秩程序可直接截到主项，取右乘 ω 的有限闭包。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data raw)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {p : Data} {s : List ℕ} {x : Forest}

theorem Head.atom (h : Head p) : Atom p.1 := by
  obtain ⟨s,b,rfl,r⟩ := h
  obtain ⟨y,m⟩ := r.weak
  have ne : s.val.val ≠ [] := by
    have k := m.peak.left
    rw [R5Series.board,OmegaY.Normalization.Scale.code_n] at k
    exact List.length_pos_iff.mp k
  have a := positive ne
  have c : Atom y.val.val := (atom_iff _).mpr (by
    rw [m.rank];exact ⟨mul_pos a omega0_pos,cap_principal _ a⟩)
  rw [m.raw,Atom,List.tail_append_of_ne_nil ne] at c
  exact ⟨ne,fun e => c.2 (List.mem_append_left _ e)⟩

theorem head_iff : Head p ↔ EqualRank p.1 p.2 ∧ Atom p.1 := by
  refine ⟨fun h => ⟨h.rank,h.atom⟩,?_⟩
  rintro ⟨⟨s,b,e,f,l⟩,a⟩
  exact ⟨s,b,Prod.ext e.symm f.symm,Ordinary.matched l (by rw [e];exact a)⟩

theorem Head.cap (h : Head p) : Head (R5Global.cap p) := by
  refine head_iff.mpr ⟨cap_rank h,?_⟩
  change Atom (p.1 ++ [2])
  simp [Atom,List.tail_append_of_ne_nil h.atom.1,h.atom.2]

namespace Closure
variable (g : Translation)

def atomY (s : List ℕ) : Option Forest :=
  if s ≠ [] ∧ 1 ∉ s.tail then g.toOrdinary s else none

def atomB (x : Forest) : Option (List ℕ) := do
  let s ← g.toWeak x
  if s ≠ [] ∧ 1 ∉ s.tail then some s else none

theorem atom_graph : atomY g s = some x ↔ Atom s ∧ g.toOrdinary s = some x := by
  unfold atomY Atom;split <;> simp_all

theorem atom_back : atomB g x = some s ↔ Atom s ∧ g.toOrdinary s = some x := by
  rw [g.inverse]
  constructor
  · intro e
    obtain ⟨t,v,h⟩ := Option.bind_eq_some_iff.mp e
    split at h
    · next u => obtain rfl := Option.some.inj h;exact ⟨u,v⟩
    contradiction
  rintro ⟨h,u⟩
  unfold Atom at h
  simp [atomB,u,h]

def atoms : Support where
  toOrdinary := atomY g
  toWeak := atomB g
  inverse _ _ := (atom_graph g).trans (atom_back g).symm
  sound e := g.sound ((atom_graph g).mp e).2
  room e := head_iff.mpr ⟨g.sound ((atom_graph g).mp e).2,((atom_graph g).mp e).1⟩

def lift (f : Support) : Support where
  toTranslation := f.limit
  room := by
    intro s x e
    obtain ⟨p,h,a⟩ := (endY_iff _ _ _ _ _).mp e
    rw [h];exact Head.cap (p:=p) (f.room a)

def first := atoms (g.merge (after nil))

def iter (n : ℕ) := Nat.rec (motive:=fun _ => Support) (first g)
  (fun _ f => (first g).combine (lift f)) n

inductive Power : Data → Prop
  | start {p : Data} : (first g).Pair p → Power p
  | up {p : Data} : Power p → Power (cap p)

theorem step (n : ℕ) : (iter g (n+1)).Pair p ↔ (first g).Pair p ∨
    ∃ a, p = cap a ∧ (iter g n).Pair a := by
  rw [show iter g (n+1) = (first g).combine (lift (iter g n)) from rfl]
  unfold Support.Pair Support.combine
  rw [Translation.merge_iff];exact or_congr_right (endY_iff _ _ _ _ _)

theorem accepts {n : ℕ} (h : (iter g n).Pair p) : Power g p := by
  induction n generalizing p with
  | zero => exact .start h
  | succ n ih =>
    rcases (step g n).mp h with a|⟨a,rfl,e⟩
    · exact .start a
    exact .up (ih e)

theorem complete {n : ℕ} (h : Power g p) (w : p.1.length ≤ n ∨ p.2.cols.length ≤ n) :
    (iter g n).Pair p := by
  induction h generalizing n with
  | start e =>
    cases n with
    | zero => exact e
    | succ n => exact (step g n).mpr (.inl e)
  | @up a _ ih =>
    change (a.1 ++ [2]).length ≤ n ∨ (a.2.cols ++ [([(0,.empty)] : BTBMS.Column)]).length ≤ n at w
    simp only [List.length_append,List.length_singleton] at w
    cases n with
    | zero => omega
    | succ n => exact (step g n).mpr (.inr ⟨_,rfl,ih (by omega)⟩)

def powers : Support where
  toOrdinary s := (iter g s.length).toOrdinary s
  toWeak x := (iter g x.cols.length).toWeak x
  inverse s x := by
    rw [← (iter g x.cols.length).inverse]
    exact ⟨fun e => complete g (p:=(s,x)) (accepts g (p:=(s,x)) (n:=s.length) e) (.inr le_rfl),
      fun e => complete g (p:=(s,x)) (accepts g (p:=(s,x)) (n:=x.cols.length) e) (.inl le_rfl)⟩
  sound := by intro s x e;exact (iter g s.length).sound e
  room := by intro s x e;exact (iter g s.length).room e

theorem power_graph : (powers g).Pair p ↔ Power g p :=
  ⟨accepts g (n:=p.1.length),fun h => complete g (n:=p.1.length) h (.inl le_rfl)⟩

end Closure
end R5Global

import R5GlobalInterval

/-! 在原输入上切分，只运行已证的首项、后段译码器。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global
open R5Series.Figure (Data raw)
open R5Translator (Translation EqualRank)
open BTBMS (Forest)

structure Support extends Translation where
  room : ∀ {s x}, toOrdinary s = some x → Head (s,x)

namespace Support
variable (f : Support) (g : Translation) (s : List ℕ) (x : Forest)

def Pair (p : Data) := f.toOrdinary p.1 = some p.2

theorem size {p : Data} (h : f.Pair p) : 0 < p.1.length ∧ 0 < p.2.cols.length := by
  have a : Head p := f.room h
  obtain ⟨s,b,rfl,r⟩ := a
  obtain ⟨v,q⟩ := r.weak
  obtain ⟨z,t⟩ := r.ordinary
  obtain ⟨cs,w⟩ := t.head
  have m := q.peak.left
  rw [R5Series.board,OmegaY.Normalization.Scale.code_n] at m
  refine ⟨m,?_⟩
  have k := congrArg List.length w
  rw [R5PointAnchor.code,R4Validity.columns,List.length_map,List.length_cons] at k
  change 0 < b.val.val.cols.length;omega

def Step (p : Data) := ∃ a b : Data, p = join a b ∧ f.Pair a ∧ g.toOrdinary b.1 = some b.2 ∧
  b.1 < a.1 ++ [2]

theorem soundStep {p : Data} (h : f.Step g p) : EqualRank p.1 p.2 := by
  obtain ⟨a,b,rfl,c,d,l⟩ := h
  exact Head.join (p:=a) (q:=b) (f.room c) (g.sound d) l

def ypart (j : ℕ) : Option Forest := do
  let a ← f.toOrdinary (s.take j)
  if s.drop j < s.take j ++ [2] then
    let b ← g.toOrdinary (s.drop j)
    some (plus a b)
  else none

def bpart (j : ℕ) : Option (List ℕ) := do
  let a ← f.toWeak (.node (x.cols.take j))
  let y := suffix j x
  if plus (.node (x.cols.take j)) y = x then
    let b ← g.toWeak y
    if b < a ++ [2] then some (a ++ b) else none
  else none

theorem ypart_iff : (∃ j, j ≤ s.length ∧ f.ypart g s j = some x) ↔ f.Step g (s,x) := by
  constructor
  · rintro ⟨j,_,e⟩
    obtain ⟨a,v,z⟩ := Option.bind_eq_some_iff.mp e
    split at z
    · next l =>
        obtain ⟨b,u,k⟩ := Option.bind_eq_some_iff.mp z
        exact ⟨(s.take j,a),(s.drop j,b),Prod.ext (List.take_append_drop _ _).symm
          (Option.some.inj k).symm,v,u,l⟩
    contradiction
  rintro ⟨⟨w,a⟩,⟨r,b⟩,e,k,v,l⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  change f.toOrdinary w = _ at k
  dsimp only at v l
  refine ⟨w.length,by simp,?_⟩
  simp [ypart,k,v,l]

theorem bpart_iff : (∃ j, j ≤ x.cols.length ∧ f.bpart g x j = some s) ↔ f.Step g (s,x) := by
  constructor
  · rintro ⟨j,_,e⟩
    obtain ⟨a,v,z⟩ := Option.bind_eq_some_iff.mp e
    dsimp only at z
    split at z
    · next h =>
        obtain ⟨b,u,k⟩ := Option.bind_eq_some_iff.mp z
        split at k
        · next l =>
            exact ⟨(a,.node (x.cols.take j)),(b,suffix j x),Prod.ext (Option.some.inj k).symm h.symm,
              (f.inverse _ _).mpr v,(g.inverse _ _).mpr u,l⟩
        contradiction
    contradiction
  rintro ⟨⟨w,a⟩,⟨r,b⟩,e,k,v,l⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have m : f.toWeak a = some w := (f.inverse _ _).mp k
  have h : g.toWeak b = some r := (g.inverse _ _).mp v
  dsimp only at l
  refine ⟨a.cols.length,by rw [plus_cols];exact Nat.le_add_right _ _,?_⟩
  have t : BTBMS.Tree.node ((plus a b).cols.take a.cols.length) = a := by
    rw [plus,BTBMS.Tree.cols,List.take_left];cases a;rfl
  simp [bpart,t,m,h,l,suffix_plus]


private theorem search {α : Type} (p : ℕ → Option α) (N : ℕ) (a : α)
    (h : ∀ b, (∃ j, j ≤ N ∧ p j = some b) → (∃ j, j ≤ N ∧ p j = some a) → b = a) :
    (List.range (N+1)).findSome? p = some a ↔ ∃ j, j ≤ N ∧ p j = some a := by
  have one {b} (e : (List.range (N+1)).findSome? p = some b) :
      ∃ j, j ≤ N ∧ p j = some b := by
    obtain ⟨l,j,r,t,v,_⟩ := List.findSome?_eq_some_iff.mp e
    exact ⟨j,Nat.le_of_lt_succ (List.mem_range.mp (by rw [t];simp)),v⟩
  refine ⟨one,fun v => ?_⟩
  cases e : (List.range (N+1)).findSome? p with
  | some b => rw [h b (one e) v]
  | none =>
    obtain ⟨j,l,k⟩ := v
    rw [List.findSome?_eq_none_iff.mp e j (List.mem_range.mpr (Nat.lt_succ_of_le l))] at k
    contradiction

def toB := (List.range (s.length+1)).findSome? (f.ypart g s)
def toY := (List.range (x.cols.length+1)).findSome? (f.bpart g x)

theorem forward : f.toB g s = some x ↔ f.Step g (s,x) := by
  apply Iff.trans (search _ _ _ _) (f.ypart_iff g s x)
  intro b v e
  exact ((f.soundStep g ((f.ypart_iff g s b).mp v)).identify
    (f.soundStep g ((f.ypart_iff g s x).mp e))).mp rfl

theorem backward : f.toY g x = some s ↔ f.Step g (s,x) := by
  apply Iff.trans (search _ _ _ _) (f.bpart_iff g s x)
  intro b v e
  exact ((f.soundStep g ((f.bpart_iff g b x).mp v)).identify
    (f.soundStep g ((f.bpart_iff g s x).mp e))).mpr rfl

def prepend : Translation where
  toOrdinary := f.toB g
  toWeak := f.toY g
  inverse a b := (f.forward g a b).trans (f.backward g a b).symm
  sound e := f.soundStep g ((f.forward g _ _).mp e)

end Support
end R5Global

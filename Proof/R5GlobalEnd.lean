import R5GlobalSucc
import R5GlobalJoin

/-! 余位上界与后继的单侧可执行末列算子。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data raw)
open BTBMS (Forest)
variable {p : Data}

def endAt (d : ℕ) (c : BTBMS.Column) (p : Data) : Data := (p.1 ++ [d],.node (p.2.cols ++ [c]))

def cap := endAt 2 [(0,.empty)]

theorem cap_rank (h : Head p) : EqualRank (cap p).1 (cap p).2 := by
  obtain ⟨s,b,rfl,r⟩ := h
  obtain ⟨y,a⟩ := r.weak
  obtain ⟨t,v⟩ := r.ordinary
  refine ⟨y,t,a.raw,?_,by rw [a.rank,v.rank,r.eq]⟩
  apply R4Validity.enc_injective
  change R5PointAnchor.code t = R4Validity.enc (.node (b.val.val.cols ++ [[(0,.empty)]]))
  rw [v.extra,R4Validity.enc_snoc,show BTBMS.Tree.node b.val.val.cols = b.val.val by cases b.val.val;rfl]
  simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl

variable (g : Translation) (d : ℕ) (c : BTBMS.Column) (s : List ℕ) (x : Forest)

def endY : Option Forest := do
  if s.dropLast ++ [d] = s then
    let b ← g.toOrdinary s.dropLast
    some (.node (b.cols ++ [c]))
  else none

def endB : Option (List ℕ) := do
  if BTBMS.Tree.node (x.cols.dropLast ++ [c]) = x then
    let a ← g.toWeak (.node x.cols.dropLast)
    some (a ++ [d])
  else none

def Last (p : Data) := ∃ q, p = endAt d c q ∧ g.toOrdinary q.1 = some q.2

theorem endY_iff : endY g d c s = some x ↔ Last g d c (s,x) := by
  constructor
  · unfold endY;split
    · next t =>
        intro e
        obtain ⟨b,u,r⟩ := Option.bind_eq_some_iff.mp e
        exact ⟨(s.dropLast,b),Prod.ext t.symm (Option.some.inj r).symm,u⟩
    simp
  rintro ⟨⟨a,b⟩,e,h⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  change g.toOrdinary a = some b at h
  simp [endY,h]

theorem endB_iff : endB g d c x = some s ↔ Last g d c (s,x) := by
  constructor
  · unfold endB;split
    · next t =>
        intro e
        obtain ⟨a,u,r⟩ := Option.bind_eq_some_iff.mp e
        exact ⟨(a,.node x.cols.dropLast),Prod.ext (Option.some.inj r).symm t.symm,(g.inverse _ _).mpr u⟩
    simp
  rintro ⟨⟨a,⟨b⟩⟩,e,h⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have u : g.toWeak (.node b) = some a := (g.inverse _ _).mp h
  simp [endB,BTBMS.Tree.cols,u]

def extend (ok : ∀ p, g.toOrdinary p.1 = some p.2 →
    EqualRank (endAt d c p).1 (endAt d c p).2) : Translation where
  toOrdinary := endY g d c
  toWeak := endB g d c
  inverse a b := (endY_iff g d c a b).trans (endB_iff g d c a b).symm
  sound := by
    intro a b h
    obtain ⟨p,e,t⟩ := (endY_iff _ _ _ _ _).mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ok p t

def Support.limit (f : Support) := extend f.toTranslation 2 [(0,.empty)]
  (fun p e => cap_rank (p:=p) (f.room e))

def after := extend g 1 [] fun _ e => successor (g.sound e)

def nil : Translation where
  toOrdinary s := if s = [] then some .empty else none
  toWeak x := if x = .empty then some [] else none
  inverse := by intro a b;by_cases h : a = [] <;> by_cases v : b = .empty <;> simp_all [eq_comm]
  sound := by
    intro a b h
    split at h
    · subst a;obtain rfl := Option.some.inj h;exact empty
    contradiction

end R5Global

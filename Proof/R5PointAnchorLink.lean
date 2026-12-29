import R5PointAnchor
import R4PrefixArchive
/-! 在任意完整前缀之后，从指向已有公开点的一头沿裸头父链回到双头。 -/
set_option autoImplicit false
namespace R5PointAnchor
open R5WReselectReview TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw Ordinal
open R5TriProbe (R)
open scoped Ordinal
noncomputable section

noncomputable def duo := (bare 1).snoc 1 .nil

theorem of_path {x : Cut} {b : Expr} (h : R4Prefix.Path b (code x)) :
    ∃ y : Cut, code y = b ∧ R y ≤ R x := by
  generalize e : code x = a at h
  induction h generalizing x with
  | refl => exact ⟨x,e,le_rfl⟩
  | tail _ s ih =>
    obtain ⟨ne,n,t⟩ := s
    rw [← e] at t ne
    obtain ⟨y,g,l⟩ := ih (next_code t)
    exact ⟨y,g,l.trans (smaller ne n).le⟩

theorem carry {b : Expr} {p : ℕ} {c : Column} (pos : 0 < p) (atp : b.columns[p-1]? = some c)
    (g : Generated (b.snoc (bare p)))
    (clean : ∀ e ∈ c.entries, e.2 = Expr.nil) :
    R4Prefix.Path (b.snoc c) (b.snoc (bare p)) := by
  have hp := List.getElem?_eq_some_iff.mp atp
  have l : p ≤ b.columns.length := by have := hp.1; omega
  let d := b.columns.length+1-p
  let a := Expr.ofColumns (b.columns.drop p)
  have src : Expr.ofColumns ((b.snoc (bare p)).columns.drop p) = a.snoc (bare p) := by
    apply Scope.cols_inj
    rw [TBMSY.Band.list_columns,Expr.columns,List.drop_append_of_le_length l,Expr.columns]
    simp [a,TBMSY.Band.list_columns]
  have bnd : ¬(p ≤ 0 ∨ 0+(b.snoc (bare p)).columns.length < p ∨ b.columns.length+1 ≤ p) := by
    simp only [Expr.columns,List.length_append,List.length_singleton]; omega
  have ls : ((b.snoc (bare p)).columns[p-1]?).getD .nil = c := by
    rw [Expr.columns,List.getElem?_append_left hp.1,atp]; rfl
  have rt : retain p d c.entries [] = c.entries := by cases c.entries <;> rw [retain]
  have m : c.entries.map (fun z => (z.1,raise p d z.2)) = c.entries := by
    conv => rhs; rw [← List.map_id c.entries]
    apply List.map_congr_left
    intro x hx
    change (_,_) = x
    rw [clean x hx,raise,← clean x hx]
  let y := Expr.ofColumns (b.columns ++ c :: (raise p d a).columns)
  have st : Raw.fs (b.snoc (bare p)) 1 = some y := by
    rw [Raw.fs,bare,run,locate,Nat.zero_add]
    change splice 0 (b.snoc (bare p)) ⟨p,b.columns.length+1,.nil,0,false⟩ 1 = _
    simp only [splice,bnd,ite_false,Nat.sub_zero,ls,src,Column.entries,show b.columns.length+1-p = d by rfl,rt]
    rw [if_neg (by simp)]
    simp only [loop,prepend,Column.entries,List.map_nil,List.nil_append,reduceCtorEq,ite_false,
      Nat.zero_add,one_mul,show b.columns.length+1-p = d by rfl,m,listed,replace,fixed0,List.append_nil,TBMSY.Band.list_columns]
    rfl
  have h : R4Prefix.Path y (b.snoc (bare p)) := .single ⟨by simp,1,st⟩
  apply Relation.ReflTransGen.trans _ h
  apply R4Prefix.columns (R4Prefix.generated g h)
  rw [Expr.columns,show y.columns = _ from TBMSY.Band.list_columns _]
  exact ⟨(raise p d a).columns,by simp⟩

inductive Link (cs : List Column) : ℕ → Prop
  | stop {p : ℕ} : 0 < p → cs[p-1]? = some duo → Link cs p
  | follow {p q : ℕ} {c : Column} : 0 < p → cs[p-1]? = some c →
      (∀ e ∈ c.entries, e.2 = Expr.nil) → (bare q).entries <+: c.entries → Link cs q → Link cs p

theorem Link.more {cs : List Column} {p : ℕ} (l : Link cs p) (xs : List Column) : Link (cs ++ xs) p := by
  induction l with
  | stop h e => exact .stop h (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1,e])
  | follow h e g a _ ih =>
    exact .follow h (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1,e]) g a ih

theorem Link.path {b : Expr} {p : ℕ} (l : Link b.columns p) (g : Generated (b.snoc (bare p))) :
    R4Prefix.Path (b.snoc duo) (b.snoc (bare p)) := by
  induction l with
  | stop h e => exact carry h e g (by simp [duo,bare,Column.entries])
  | follow h e clean pre _ ih =>
    have v := carry h e g clean
    have z := (R4Prefix.heads (R4Prefix.generated g v) (by simp [bare]) pre).trans v
    exact (ih (R4Prefix.generated g z)).trans z

variable {x y : Cut}
theorem Link.back {p : ℕ} {c : Column} (l : Link (code x).columns p)
    (pre : (bare p).entries <+: c.entries) (cols : ((code x).snoc c).columns <+: (code y).columns) :
    R4Prefix.Path ((code x).snoc duo) (code y) := by
  have v := R4Prefix.columns (gen y) cols
  have z := (R4Prefix.heads (R4Prefix.generated (gen y) v) (by simp [bare]) pre).trans v
  exact (l.path (R4Prefix.generated (gen y) z)).trans z
end
end R5PointAnchor

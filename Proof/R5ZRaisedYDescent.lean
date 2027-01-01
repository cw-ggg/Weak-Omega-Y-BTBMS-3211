import R5ZRaisedYNames
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5ZRaisedY
open R5Z R5ZZoneYRun R5ZYZone R5ZTreeY R5Z.Cantor
open R5Z.Letter hiding Stop
open R5Z.Outer.Y (initial State star star_cons star_nil star_one hat_cons hat_one delta advance lower_three)
variable {u v w t d e h : Word} {xs ys ds es : Blocks} {s : Tree} {c : State}

theorem sizes (a : Graph ds v s) (k : h ∈ Named.heads s) : h.length ≤ ds.flatten.length := by
  induction a with
  | tail => contradiction
  | @node f es z s ds v r _ _ _ i j =>
    rw [List.flatten_cons,List.length_append,List.length_append,raw_eq,List.length_append,List.length_map]
    rcases List.mem_cons.mp k with rfl|m
    · omega
    rcases List.mem_append.mp m with m|m
    · have := i m;omega
    have := j m;omega

def book (w : Word) := Named.books Codec.words w.length (trees w)

theorem high_size (i : Internal w) (a : h ∈ (book w).high) :
    RealHead h ∧ h < w ∧ h.length < w.length := by
  obtain ⟨r,g⟩ := (directory i).2 _ a
  obtain ⟨t,m,k⟩ := List.mem_flatMap.mp (((directory i).1.high _).mp a)
  obtain ⟨⟨ds,v⟩,p,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,b⟩ := R5ZTreeY.member.mp p
  exact ⟨r,g,(sizes (real_packet i p).1 k).trans_lt (size i b)⟩

theorem changed_star (h : High c v) : (Outer.Y.hat c v = v ↔ star c v = false) ∧
    star c (Outer.Y.hat c v) = false := by
  induction v generalizing c with
  | nil => exact ⟨by simp,rfl⟩
  | cons x v ih =>
    obtain ⟨l,_,h⟩ := high_cons.mp h
    cases v with
    | nil =>
      rw [hat_one,star_one,star_one];split
      · next e => simp only [e,(lower_three e).2];simp;omega
      next e => simp [e]
    | cons y v =>
      rw [hat_cons,star_cons,List.cons.injEq,and_iff_right (Eq.refl x)]
      refine ⟨(ih h).1,?_⟩
      have z := (ih h).2
      have b := hat_length (advance c x) (y::v)
      cases e : Outer.Y.hat (advance c x) (y::v) with
      | nil => rw [e] at b;contradiction
      | cons => rw [star_cons,←e];exact z

def bit (w : Word) := star initial w.tail

theorem head_only (a : RealHead h) : Named.heads (tree h) = [h] := by
  have j := joined a.2 (ds:=[]) (by simp [Pieces]) zero
  rw [show R5ZTreeY.raw [] [] = [] from rfl,List.append_nil] at j
  rw [tree_eq a.1,j.2.1,j.2.2];rfl

theorem Frame.small (a : Frame t v xs ds) (m : d ∈ topped v ds) :
    d.length < (4 :: t).length ∨ d = cap t ∧ topped v ds = [cap t] ∧ High initial t := by
  rcases R5ZRaisedY.member m with y|⟨n,rfl⟩
  · have l : d.length ≤ ds.flatten.length := by
      obtain ⟨r,s,e⟩ := List.append_of_mem y
      rw [e,List.flatten_append,List.flatten_cons,List.length_append,List.length_append];omega
    left;rw [a.eq,List.length_cons,List.length_append,(pairs a.paired).2.2.2.2];omega
  cases k : xs with
  | nil =>
    have l := a.eq;rw [k,List.flatten_nil,List.append_nil] at l
    have f := a.paired;rw [k] at f;cases f
    right;rw [l,topped,if_neg n];exact ⟨rfl,rfl,a.high⟩
  | cons u ys =>
    have g := a.seven;rw [k] at g
    obtain ⟨_,rfl,_⟩ := g _ List.mem_cons_self
    left;rw [a.eq,k,cap,List.length_cons,hat_length,List.length_cons,List.length_append,
      List.flatten_cons,List.length_append,List.length_cons];omega

theorem Frame.descend (a : Frame t v xs ds) (m : d ∈ topped v ds) (i : Internal d)
    (y : h ∈ Named.heads (tree d)) (n : topped v ds ≠ [4 :: t]) :
    h.length < (4 :: t).length ∨
      h.length = (4 :: t).length ∧ bit h = false ∧ bit (4 :: t) = true := by
  rcases a.small m with l|⟨rfl,b,k⟩
  · left
    have z := sizes (single i) y
    rw [List.flatten_singleton] at z;exact z.trans_lt l
  have p := (hat_data k (by decide)).1
  have r : RealHead (cap t) := ⟨i,_,rfl,fun _ g => (by decide : 6 < 7).trans (p _ g)⟩
  rw [head_only r,List.mem_singleton] at y
  subst h
  right
  refine ⟨by rw [cap,List.length_cons,hat_length,List.length_cons],(changed_star k).2,?_⟩
  apply Bool.eq_true_of_not_eq_false
  intro e
  have j := (changed_star k).1.mpr e
  exact n (b.trans (by rw [cap,j]))

theorem Frame.self (a : Frame t v xs ds) : topped v ds = [4 :: t] ↔
    t ≠ [] ∧ Above 7 t ∧ bit (4 :: t) = false := by
  constructor
  · intro e
    have k := a.small (d:=4::t) (by rw [e];simp)
    obtain ⟨g,_,p⟩ := k.resolve_left (lt_irrefl _)
    exact ⟨fun z => by have := a.empty.mpr z;rw [e] at this;contradiction,p.1,
      (changed_star p).1.mp (List.cons.inj g.symm).2⟩
  rintro ⟨n,b,k⟩
  have z : xs = [] := by
    cases h : xs with
    | nil => rfl
    | cons x ys =>
      have m := a.seven;rw [h] at m
      obtain ⟨_,rfl,_⟩ := m _ List.mem_cons_self
      have l := b 7 (by rw [a.eq,h];simp);omega
  have e := a.eq;rw [z,List.flatten_nil,List.append_nil] at e;subst t
  have p := a.paired;rw [z] at p;cases p
  have j := (changed_star a.high).1.mpr k
  rw [topped,if_neg n,cap,j];rfl
end R5ZRaisedY

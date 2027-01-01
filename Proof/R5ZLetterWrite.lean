import R5ZLetterChunks

/-! 真实前向字母图，按字典序严格省帽，相等时保留。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r : Expr} {d e : Word} {w v : Blocks}

def addCap (d : Word) : Blocks → Blocks
  | [] => [d]
  | e :: v => if Earlier d e then e :: v else d :: e :: v

def Letters (s : Expr) (w : Blocks) :=
  if (headWord s).val = [1,2] then w = chunks s else
    ∃ d, Cap (headWord s) d ∧ w = addCap d (chunks s)

theorem head_relative (q : Relative s) : Relative (headWord s) := by
  unfold Relative headWord;rw [code_take];exact trim q _

theorem letters_total (u : Strong s) : ∃! w, Letters s w := by
  unfold Letters
  split
  · exact ⟨_,rfl,fun _ f => f⟩
  next h =>
    obtain ⟨d,p,k⟩ := cap_total ((decompose u).2.2.2.resolve_left h)
    refine ⟨_,⟨d,p,rfl⟩,?_⟩
    rintro _ ⟨e,v,rfl⟩;rw [k e v]

theorem addCap_head (d : Word) (w : Blocks) : ∃ e v, addCap d w = e :: v ∧
    (d = e ∨ Earlier d e) ∧ (d = e ∨ w = e :: v) := by
  cases w with
  | nil => exact ⟨_,_,rfl,.inl rfl,.inl rfl⟩
  | cons e v =>
    rw [addCap];split
    · next h => exact ⟨_,_,rfl,.inr h,.inr rfl⟩
    exact ⟨_,_,rfl,.inl rfl,.inl rfl⟩

theorem addCap_equal (d : Word) (w : Blocks) : addCap d (d :: w) = d :: d :: w :=
  if_neg (List.lex_irrefl lt_irrefl _)

theorem letters_spec (u : Strong s) (q : Relative s) (f : Letters s w) :
    Pieces w ∧ w ≠ [] := by
  obtain ⟨_,p,z,h⟩ := decompose u
  unfold Letters at f
  split at f
  · next b =>
      subst w
      refine ⟨p,fun e => ?_⟩
      have a := u.wide
      rw [b,e] at z
      unfold len at a; rw [z] at a;contradiction
  next b =>
    obtain ⟨d,y,rfl⟩ := f
    have m := (cap_spec (h.resolve_left b) (head_relative q) y).1
    have k : Pieces (d :: chunks s) := by
      intro i z
      rcases List.mem_cons.mp z with rfl|z
      · exact m
      exact p i z
    cases a : chunks s with
    | nil => rw [a] at k; exact ⟨k,by simp [addCap]⟩
    | cons i v =>
      rw [a] at k p;rw [addCap];split
      · exact ⟨p,by simp⟩
      exact ⟨k,by simp⟩

theorem addCap_strict (d : Word) (k : Before w v) : Before (addCap d w) (addCap d v) := by
  cases k with
  | nil =>
    rw [addCap,addCap];split
    · next y => exact .rel y
    exact .cons .nil
  | cons h =>
    rw [addCap,addCap];split
    · exact .cons h
    exact .cons (.cons h)
  | rel h =>
    rw [addCap,addCap];split
    · next y => rw [if_pos (List.lex_trans (r:=fun a b : ℕ => a < b) (fun j k => j.trans k) y h)];exact .rel h
    split
    · next y => exact .rel y
    exact .cons (.rel h)

theorem header (u : Strong s) : ∃ h, (headWord s).val = 1 :: 2 :: h ∧ ∀ i ∈ h, 4 < i := by
  obtain ⟨z,_,_,f⟩ := decompose u
  rcases f with e|e
  · exact ⟨[],e,by simp⟩
  refine ⟨_,z,?_⟩
  intro i b
  have m : i ∈ (headWord s).val.drop 2 := by rw [z];exact b
  obtain ⟨j,y,rfl⟩ := List.mem_drop_iff_getElem.mp m
  exact e.strict (by omega) _

theorem below_head (u : Strong s) (h : AllHigh r) (l : Dynamics.Lex (headWord s) r) : Dynamics.Lex s r := by
  obtain ⟨_,p,z,_⟩ := decompose u
  obtain ⟨_,a,_⟩ := header u
  obtain ⟨v,b⟩ := h.start
  have f : ∀ i ∈ v, 4 < i := by
    intro i m
    have k : i ∈ r.val.drop 2 := by rw [b];exact m
    obtain ⟨_,_,rfl⟩ := List.mem_drop_iff_getElem.mp k
    exact h.strict (by omega) _
  change Earlier (headWord s).val r.val at l
  change Earlier s.val r.val
  rw [a,b] at l;rw [z,a,b]
  exact .cons (.cons (by simpa using append_strict p f (List.lex_cons_iff.mp (List.lex_cons_iff.mp l)) []))

theorem next_high (u : Strong s) (v : Strong t) (l : Dynamics.Lex (headWord s) (headWord t)) :
    AllHigh (headWord t) := by
  rcases (decompose v).2.2.2 with e|e
  · obtain ⟨_,a,_⟩ := header u
    change Earlier (headWord s).val (headWord t).val at l
    rw [a,e] at l
    have z := List.lex_cons_iff.mp (List.lex_cons_iff.mp l)
    cases z
  exact e

theorem head_strict (u : Strong s) (v : Strong t) (l : Dynamics.Lex (headWord s) (headWord t)) :
    Dynamics.Lex s t := by
  have y := below_head u (next_high u v l) l
  change Earlier s.val t.val
  rw [(decompose v).2.2.1]
  exact y.append_right _ _
end R5Z.Letter

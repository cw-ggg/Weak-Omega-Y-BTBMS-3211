import R5ZCantorSupport
import R5ZCantorComplete
import R5ZLetterUnpack
/-! Strict length decrease for every double letter of every leaf in a thin logarithm. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Letter
open OmegaY.Expansion.Dynamics (Expr)
open OmegaY.Normalization.Scale (len)
variable {s t : Expr} {w : Blocks} {d c : Word}

theorem flatten_length {xs : Blocks} (m : d ∈ xs) : d.length ≤ xs.flatten.length := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp m with rfl|m
    · omega
    exact (ih m).trans (Nat.le_add_left _ _)

theorem addCap_mem (m : d ∈ addCap c w) : d = c ∨ d ∈ w := by
  cases w with
  | nil => exact .inl (List.mem_singleton.mp m)
  | cons e v =>
    rw [addCap] at m
    split at m
    · exact .inr m
    · exact List.mem_cons.mp m

theorem shorter (u : Strong t) (q : Relative t) (g : Letters t w) (m : d ∈ w) :
    d.length < t.val.length := by
  obtain ⟨a,_,e,h⟩ := decompose u
  have l := congrArg List.length e
  rw [List.length_append] at l
  have b := congrArg List.length a
  simp only [List.length_cons] at b
  have j (k : d ∈ chunks t) : d.length < t.val.length := by
    have := flatten_length k;omega
  unfold Letters at g
  split at g
  · exact j (g ▸ m)
  next v =>
    obtain ⟨c,r,rfl⟩ := g
    rcases addCap_mem m with rfl|m
    · have y := (cap_spec (h.resolve_left v) (head_relative q) r).2.1
      unfold len at y;omega
    exact j m

end R5Z.Letter

namespace R5Z.Cantor.Weak
open OmegaY.Expansion.Dynamics (Expr)
open OmegaY.Normalization (normal normal_iff)
open Letter (Loop Entry Epsilon Relative Strong Blocks)
variable {t s a : Expr} {w : Blocks} {d x : Word}

theorem loop_eq (h : t.val = [1,2] ∨ Strong t) (q : Relative t) :
    Loop t s ↔ canonical t.val = s.val := by
  rw [canonical_eq,Subtype.val_inj]
  constructor
  · exact fun f => (normal_iff _ _).mpr (Letter.loop_sound h q f)
  intro e
  obtain ⟨b,v,_⟩ := Letter.loop_exists h q
  have r := (normal_iff _ _).mpr (Letter.loop_sound h q v)
  rwa [← e,r]

theorem loop_prefix {p : Word → Word} (m : ∀ ⦃u : Expr⦄, Strong u → Relative u →
    ∃ a : Expr, p u.val = a.val ∧ Loop u a) : Primitive p := by
  intro u h q
  obtain ⟨a,f,g⟩ := m h q
  exact f.trans (((loop_eq (.inr h) q).mp g).symm.trans (canonical_eq u))

theorem entry_spelling (e : Epsilon a) (p : Entry a w) :
    ∀ d ∈ w, d.length < (StrongRun.strong a.val).length := by
  obtain ⟨b,o,g⟩ := (Letter.entry_iff e).mp p
  obtain ⟨h,q,_⟩ := (Letter.strong_iff e).mp o
  rw [(StrongRun.graph e).mpr o]
  exact fun _ m => Letter.shorter h q g m

theorem short_leaves (v : Thin.Shape s) (q : Relative s)
    (m : x ∈ leaves (thinLog canonical s.val).term) :
    ∃ a : Expr, a.val = x ∧ Epsilon a ∧ (StrongRun.strong x).length ≤ s.val.length ∧
      ∀ w, Entry a w → ∀ d ∈ w, d.length < s.val.length := by
  obtain ⟨t,g,rfl⟩ := (occurrence prefix_ok v q).mp m
  obtain ⟨u,k,r⟩ := g.bound
  rw [canonical_eq]
  have z : (StrongRun.strong (OmegaY.Normalization.normal t).val).length ≤ s.val.length := by
    rw [StrongRun.inverse u k];exact r
  exact ⟨_,rfl,u.image,z,fun _ p d y => (entry_spelling u.image p d y).trans_le z⟩

end R5Z.Cantor.Weak

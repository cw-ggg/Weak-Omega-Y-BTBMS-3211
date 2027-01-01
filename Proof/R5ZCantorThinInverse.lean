import R5ZCantorThin
import R5ZLetterStrong
/-! Connection to the cut-at-two and moved-predecessor definition of strong.
Conversion in both directions uses the same native relative representatives. -/
set_option autoImplicit false
namespace R5Z.Cantor.Weak
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open OmegaY.Normalization (rank generated_rank)
open R5Z.Thin (Piece expo Shape Head)
open R5Z.Letter (Relative Strong Epsilon OpenStrong)
open Ordinal hiding zero
open scoped Ordinal
variable {a b : Pack} {s t : Expr} {f p : Word → Word}

theorem strong_map_iff : StrongMap f ↔ ∀ ⦃s : Expr⦄, Epsilon s →
    ∃ t : Expr, f s.val = t.val ∧ OpenStrong s t := by
  constructor
  · intro m s e
    obtain ⟨t,h,z⟩ := m e
    exact ⟨t,h,(Letter.strong_iff e).mpr z⟩
  · intro u s e
    obtain ⟨t,h,z⟩ := u e
    exact ⟨t,h,(Letter.strong_iff e).mp z⟩

theorem strong_primitive (hp : Primitive p) (hf : StrongMap f) (u : Strong t) (v : Relative t) :
    f (p t.val) = t.val := by
  rw [hp u v]
  obtain ⟨s,h,z,w,q⟩ := hf u.image
  exact h.trans (congrArg Subtype.val
    ((Letter.epsilon_iff.mp u.image).unique ⟨z,w,q⟩ ⟨u,v,rfl⟩))

theorem primitive_strong (hp : Primitive p) (hf : StrongMap f) (e : Epsilon s) :
    p (f s.val) = s.val := by
  obtain ⟨t,h,z,w,q⟩ := hf e
  rw [h,hp z w,q]

theorem thin_log (hp : Primitive p) (hf : StrongMap f) (v : Shape t) (k : Relative t) :
    thin f (thinLog p t.val) = t.val := by
  obtain ⟨h,q⟩ := read_log hp v k
  obtain ⟨s,u,m,w,z⟩ := write hf h
  exact w.trans (congrArg Subtype.val (u.unique m v k (z.trans q)))

theorem log_thin (hp : Primitive p) (hf : StrongMap f) (h : Normal Y.score a.term) :
    (thinLog p (thin f a)).term = a.term := by
  obtain ⟨s,u,m,w,z⟩ := write hf h
  rw [w]
  obtain ⟨k,q⟩ := read_log hp u m
  exact Normal.unique Y.identify k h (q.trans z)

theorem thin_iff (hf : StrongMap f) (v : Shape t) (k : Relative t) (h : Normal Y.score a.term) :
    thin f a = t.val ↔ val Y.score a.term = expo t := by
  obtain ⟨s,u,m,w,z⟩ := write hf h
  rw [w,← z]
  exact ⟨fun e => congrArg expo (Subtype.ext e),fun e => congrArg Subtype.val (u.unique m v k e)⟩

theorem thin_order (hf : StrongMap f) (h : Normal Y.score a.term) (k : Normal Y.score b.term) :
    thin f a ≤ thin f b ↔ val Y.score a.term ≤ val Y.score b.term := by
  obtain ⟨s,u,m,w,z⟩ := write hf h
  obtain ⟨t,v,q,c,d⟩ := write hf k
  rw [w,c,← z,← d,u.compare m v q]

theorem thin_compare (hf : StrongMap f) (h : Normal Y.score a.term) (k : Normal Y.score b.term) :
    before Ylt a b = true ↔ thin f a < thin f b := by
  rw [before_iff ylt h k,← not_le,← thin_order hf k h,not_le]

theorem thin_inj (hf : StrongMap f) (h : Normal Y.score a.term) (k : Normal Y.score b.term) :
    thin f a = thin f b ↔ a.term = b.term := by
  rw [le_antisymm_iff,thin_order hf h k,thin_order hf k h,← le_antisymm_iff]
  exact ⟨Normal.unique Y.identify h k,congrArg (val Y.score)⟩

end R5Z.Cantor.Weak

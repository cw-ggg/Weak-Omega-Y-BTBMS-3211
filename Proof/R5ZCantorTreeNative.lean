import R5ZCantorTails
/-! The native weak and ordinary codecs specialize the head and leaf exchange. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Named
open R5Z.Cantor.Codec (words forests word_ready forest_ready forward_ordinal reverse_ordinal)
open R5Translator (Translation)
open BTBMS (Forest)
open Weak (Word)
variable {H J : Type} [LinearOrder H] [LinearOrder J] {n : ℕ}
variable {ts : List (Named H Word)} {rs : List (Named J Forest)}
variable {f : H → Option J} {r : J → Option H}

def toOrdinary (t : Translation) (f : H → Option J) (n : ℕ) (ts : List (Named H Word)) :=
  across words forests f t.toOrdinary n ts

def toWeak (t : Translation) (r : J → Option H) (n : ℕ) (rs : List (Named J Forest)) :=
  across forests words r t.toWeak n rs

theorem weak_domain (t : Translation) (s : Admissible Y n ts) (u : Rising f (books words n ts).high) :
    (∃ rs, toOrdinary t f n ts = some rs) ↔ (∀ h ∈ ts.flatMap heads, ∃ y, f h = some y) ∧
    ∀ x ∈ words.directory (ts.flatMap values), ∃ y, t.toOrdinary x = some y :=
  across_iff word_ready forest_ready words_order forests_order s
    (respect_of_keeps forest_ready (covers word_ready s.toInput).valid (forward_ordinal t) u)

theorem ordinary_domain (t : Translation) (s : Admissible B n rs) (u : Rising r (books forests n rs).high) :
    (∃ ts, toWeak t r n rs = some ts) ↔ (∀ h ∈ rs.flatMap heads, ∃ y, r h = some y) ∧
    ∀ x ∈ forests.directory (rs.flatMap values), ∃ y, t.toWeak x = some y :=
  across_iff forest_ready word_ready forests_order words_order s
    (respect_of_keeps word_ready (covers forest_ready s.toInput).valid (reverse_ordinal t) u)

theorem from_weak (t : Translation) (s : Admissible Y n ts) (u : Rising f (books words n ts).high)
    (i : Undo f r (books words n ts).high) (e : toOrdinary t f n ts = some rs) :
    Admissible B n rs ∧ toWeak t r n rs = some ts ∧
    ts.mapM (mapAt f (Direct.forward t) n) = some rs ∧ rs.mapM (mapAt r (Direct.backward t) n) = some ts ∧
    Equivalent words Y forests B (books words n ts) (books forests n rs) ts rs := by
  have z := respect_of_keeps forest_ready (covers word_ready s.toInput).valid (forward_ordinal t) u
  obtain ⟨a,_,b,c,d⟩ := exchange word_ready forest_ready words_order forests_order s z i
    (fun _ _ _ g => (t.inverse _ _).mp g) e
  exact ⟨a,b,(across_eq word_ready forest_ready words_order forests_order s z).symm.trans e,c,d⟩

theorem from_ordinary (t : Translation) (s : Admissible B n rs) (u : Rising r (books forests n rs).high)
    (i : Undo r f (books forests n rs).high) (e : toWeak t r n rs = some ts) :
    Admissible Y n ts ∧ toOrdinary t f n ts = some rs ∧
    ts.mapM (mapAt f (Direct.forward t) n) = some rs ∧ rs.mapM (mapAt r (Direct.backward t) n) = some ts ∧
    Equivalent words Y forests B (books words n ts) (books forests n rs) ts rs := by
  have z := respect_of_keeps word_ready (covers forest_ready s.toInput).valid (reverse_ordinal t) u
  obtain ⟨a,_,b,c,d⟩ := exchange forest_ready word_ready forests_order words_order s z i
    (fun _ _ _ g => (t.inverse _ _).mpr g) e
  exact ⟨a,b,c,(across_eq forest_ready word_ready forests_order words_order s z).symm.trans e,d.reverse⟩

end R5Z.Cantor.Named

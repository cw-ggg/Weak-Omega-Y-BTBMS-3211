import R5WRenderWeight
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace R5WRender
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool R5WFreeze R5WChanges R5WKeys Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B K : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B] [LinearOrder K]
variable {m : ℕ} {D : R5WCode.Decoder m} {x : Old V} {a b i j w v : Num V}
variable {R} (laws : Laws R D) (sound : Sound R D)
  (strict : StrictMonoOn (lookup R H x) (used R H x))
variable {d : TextOrder R H A} (s : Scale R d K)

def alive (R : RawModel (Tests V)) (H : HeadData V) (x : Old V) (a : Num V) :=
  Valid R H x a ∧ R.zero < len R a

def nodeKey (x : Old V) (a : Num V) : WithBot K :=
  if alive R H x a then ↑(s.value (x,.node a)) else ⊥

include laws sound strict

theorem firstCol (u : Valid R H x a) (v : Valid R H x b) (la : R.zero < len R a)
    (lb : R.zero < len R b) (lt : First R (EntryLT R D) (title R a) (title R b)) :
    Diff (topRow R d (x,.node a)) (topRow R d (x,.node b)) := by
  obtain ⟨i,l,pre,h⟩ := lt
  refine ⟨i,fun j t => ?_,?_⟩
  · have z := t.trans_le (h.elim Eq.le fun q => q.1.le)
    rw [topRow,topRow,if_pos (show existsAt R H (x,.node a) j from z),
      if_pos (show existsAt R H (x,.node b) j from t.trans l)]
    simp only [distance,colour,upper,atCell,pre j t]
  rw [topRow,topRow,if_pos (show existsAt R H (x,.node b) i from l)]
  rcases h with h|⟨h,e⟩
  · rw [if_neg (show ¬existsAt R H (x,.node a) i from h.not_lt)];exact WithBot.bot_lt_coe _
  rw [if_pos (show existsAt R H (x,.node a) i from h)]
  apply WithBot.coe_lt_coe.mpr
  apply Prod.Lex.lt_iff.mpr
  obtain ⟨p,f⟩ := nested laws u la h
  obtain ⟨q,g⟩ := nested laws v lb l
  rcases e with l|⟨e,w⟩
  · exact .inl (colour_lt laws sound strict p q l)
  exact .inr ⟨congrArg (colourAt R H x) e,expr_lt laws sound strict f g w⟩

theorem node_mono (u : Valid R H x a) (v : Valid R H x b) (l : Tests V (indexOf D.compare.program) a b) :
    nodeKey s x a < nodeKey s x b := by
  have c := (laws (max a b) a b).2.1
  obtain ⟨i,t,pre,h⟩ := ((c a (le_max_left ..)).2 b (le_max_right ..)).mp l
  have hb := (R5WBlocks.zero_le R _).trans_lt t
  rw [nodeKey,nodeKey,if_pos (show alive R H x b from ⟨v,hb⟩)]
  by_cases ha : R.zero < len R a
  case neg => rw [if_neg fun q => ha q.2];exact WithBot.bot_lt_coe _
  rw [if_pos (show alive R H x a from ⟨u,ha⟩),WithBot.coe_lt_coe,s.lt]
  rcases (R5WBlocks.zero_le R i).eq_or_lt with rfl|p
  · exact .inl (firstCol laws sound strict u v ha hb (h.resolve_left ha.ne).2)
  refine .inr ⟨?_,i,fun j r => ?_,?_⟩
  · funext j
    by_cases e : j < len R (title R b) <;> simp only [topRow,existsAt,distance,colour,upper,atCell,show title R a = title R b from pre _ p,e,if_true,if_false]
  · have z := r.trans_le (h.elim Eq.le fun q => q.1.le)
    simp only [lowRow,existsBelow,z,r.trans t,and_true,lower,pre _ r]
  simp only [lowRow,existsBelow,p,true_and,if_pos t,lower]
  rcases h with h|⟨h,w⟩
  · rw [if_neg h.not_lt];exact WithBot.bot_lt_coe _
  rw [if_pos h]
  exact WithBot.coe_lt_coe.mpr (col_lt laws sound strict (Clean.part u ((laws a a a).1.1 _ h))
    (Clean.part v ((laws b b b).1.1 _ t)) w)

theorem node_iff (u : Valid R H x a) (v : Valid R H x b) :
    nodeKey s x a < nodeKey s x b ↔ Tests V (indexOf D.compare.program) a b := by
  refine ⟨fun h => ?_,node_mono laws sound strict s u v⟩
  rcases (laws a b a).2.2.1 with q|rfl|q
  · exact q
  · exact h.false.elim
  exact (lt_asymm h (node_mono laws sound strict s v u q)).elim
end
end R5WRender

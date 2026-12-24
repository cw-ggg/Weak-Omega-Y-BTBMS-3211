import R5WRenderDomain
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

abbrev colourAt (R : RawModel (Tests V)) (H : HeadData V) (x : Old V) (i : Num V) :=
  toLex (gap R (originAt R H x) i,ink R H x i)

include laws sound strict

theorem colour_lt (q : BoundAt R H x i) (r : BoundAt R H x j) (l : i < j) :
    colourAt R H x i < colourAt R H x j := by
  let t := originAt R H x
  apply Prod.Lex.lt_iff.mpr
  by_cases p : t < i
  · exact .inl ((laws i j _).2.2.2 p l)
  have u : gap R t i = R.zero := (sound i t).2.2.2.2.mp (le_of_not_gt p)
  by_cases z : t < j
  · exact .inl (u.trans_lt ((R5WBlocks.zero_le R _).lt_of_ne fun h => z.not_ge ((sound j t).2.2.2.2.mpr h.symm)))
  have s := strict (q.supported.resolve_left p) (r.supported.resolve_left z) l
  rw [q.label (le_of_not_gt p),r.label (le_of_not_gt z)] at s
  exact .inr ⟨u.trans ((sound j t).2.2.2.2.mp (le_of_not_gt z)).symm,WithBot.coe_lt_coe.mp s⟩

theorem weight_lt {d : TextOrder R H A} (c : Clean R H x a) (e : Clean R H x b)
    (plain' : ∀ i < len R b, R.left (get R b i) = R.S R.one ∨ R.right (get R b i) = R.zero)
    (lt : First R (smaller R) a b) : d.weight x a < d.weight x b := by
  obtain ⟨k,l,pre,first⟩ := lt
  apply (d.cmp ..).mpr
  refine ⟨k,fun j t => ?_,?_⟩
  · have u := t.trans_le (first.elim Eq.le fun h => h.1.le)
    rw [R5WKeys.text,R5WKeys.text,if_pos u,if_pos (t.trans l),pre j t]
  rw [R5WKeys.text,R5WKeys.text,if_pos l]
  rcases first with h|⟨h,w⟩
  · rw [if_neg h.not_lt];exact WithBot.bot_lt_coe _
  rw [if_pos h]
  apply WithBot.coe_lt_coe.mpr
  rw [glyph,glyph,Prod.Lex.lt_iff,ofLex_toLex,ofLex_toLex]
  rcases w with u|⟨u,p⟩
  · exact .inl (Prod.Lex.lt_iff.mpr (.inl u))
  have two := (plain' _ l).resolve_right (fun q => (R5WBlocks.zero_le R _).not_gt (p.trans_eq q))
  have q := colour_lt laws sound strict (c _ h (u.trans two)) (e _ l two) p
  rcases Prod.Lex.lt_iff.mp q with f|⟨f,g⟩
  · exact .inl (Prod.Lex.lt_iff.mpr (.inr ⟨u,f⟩))
  exact .inr ⟨congrArg toLex (Prod.ext u f),g⟩

variable {d : TextOrder R H A}

theorem expr_lt (c : Valid R H x a) (e : Valid R H x b) (l : Tests V (indexOf D.compare.program) a b) :
    d.weight x (expr R a) < d.weight x (expr R b) :=
  weight_lt laws sound strict c e (laws b b b).1.2.2.1 ((sound a b).1.1 l)

theorem col_lt (c : Clean R H x (column R a)) (e : Clean R H x (column R b))
    (l : First R (EntryLT R D) a b) : d.weight x (column R a) < d.weight x (column R b) :=
  weight_lt laws sound strict c e (laws b b b).1.2.2.2
    ((sound a b).1.2 (R5WBlocks.earlier_col R (laws a a a).2.1 le_rfl l))
end
end R5WRender

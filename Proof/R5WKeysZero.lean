import R5WKeysAudit
import R5WKeysRow
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WKeys
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool R5WFreeze R5WChanges Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B]
variable {x y : Old V} {w v i j t z q : Num V} {m : ℕ} {D : R5WCode.Decoder m}

def Mono (H : HeadData V) (x : Old V) := ∀ i a, Slot R H x i a → a = zero H

theorem mono (h : Step R z w) : Mono R H (numeral H w) := by
  intro i a l
  exact (one_entry.mp ((Load.slot R (zero_load R h)).mp l)).2

variable {R}

theorem Mono.ink (h : Mono R H x) (v : Num V) : ink R H x v = zero H := by
  unfold R5WKeys.ink
  split
  · rename_i hit
    obtain ⟨_,_,e⟩ := hit.choose_spec
    exact h _ _ e
  rfl

theorem Mono.parent (h : Mono R H x) (i : Num V) : parent R H x i = zero H := by
  unfold R5WKeys.parent
  rcases R5WFreeze.support R x i (H := H) with q|⟨_,_,s,q⟩
  · rw [q];rfl
  rw [q,h _ _ s];rfl

abbrev dist (R : RawModel (Tests V)) (t i : Num V) := R5WHistory.diff R (R.pair (R.right i) t)

theorem same_glyph (a : Mono R H x) (b : Mono R H y)
    (p : Painted R (phys R (address R H x)) i w) (r : Painted R (phys R (address R H y)) j w) :
    glyph R H x i = glyph R H y j := by
  rw [glyph,glyph,a.ink,b.ink,← p.1,← r.1]
  have s : dist R (phys R (address R H x)) i = dist R (phys R (address R H y)) j := by
    rcases p.2 with ⟨l,f⟩|⟨l,_,f⟩ <;> rcases r.2 with ⟨u,g⟩|⟨u,_,g⟩
    · exact R.succ_injective (f.symm.trans g)
    · exact (u l).elim
    · exact (l u).elim
    exact f.trans g.symm
  unfold dist at s; rw [s]

theorem less_glyph (a : Mono R H x) (b : Mono R H y)
    (p : Painted R (phys R (address R H x)) i w) (r : Painted R (phys R (address R H y)) j v)
    (e : smaller R w v) : glyph R H x i < glyph R H y j := by
  rw [glyph,glyph,a.ink,b.ink,← p.1,← r.1]
  apply Prod.Lex.lt_iff.mpr
  left
  apply Prod.Lex.lt_iff.mpr
  rcases e with l|⟨l,h⟩
  · exact .inl l
  refine .inr ⟨l,?_⟩
  rcases p.2 with ⟨d,f⟩|⟨d,f,_⟩ <;> rcases r.2 with ⟨u,g⟩|⟨u,g,_⟩
  · rw [f,g] at h
    exact (R5WBlocks.next R).mp ((R5WBlocks.lt_next R).mp h)
  · exact (u (l.symm.trans d)).elim
  · exact (d (l.trans u)).elim
  exact (h.ne (f.trans g.symm)).elim

variable {d : TextOrder R H A} (a : Mono R H x) (b : Mono R H y)
  (p : Paint R (phys R (address R H x)) i w) (r : Paint R (phys R (address R H y)) j v)
include a b p r

theorem weight_equal (e : w = v) : d.weight x i = d.weight y j := by
  subst v
  apply (d.same ..).mpr
  funext k
  rw [text,text,p.1,r.1]
  split
  · rename_i h
    rw [same_glyph a b (p.2 _ h) (r.2 _ h)]
  rfl

theorem weight_less (l : First R (smaller R) w v) : d.weight x i < d.weight y j := by
  obtain ⟨k,s,e,h⟩ := l
  apply (d.cmp ..).mpr
  refine ⟨k,fun u t => ?_,?_⟩
  · have q : u < len R w := t.trans_le (h.elim Eq.le fun g => g.1.le)
    have f := p.2 _ q
    rw [e _ t] at f
    rw [text,text,p.1,r.1,if_pos q,if_pos (t.trans s),same_glyph a b f (r.2 _ (t.trans s))]
  rw [text,text,p.1,r.1,if_pos s]
  rcases h with h|⟨h,z⟩
  · rw [if_neg h.not_lt];exact WithBot.bot_lt_coe _
  rw [if_pos h];exact WithBot.coe_lt_coe.mpr (less_glyph a b (p.2 _ h) (r.2 _ s) z)
end
end R5WKeys

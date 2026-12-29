import R5HighEventsChange
import R5HighEventsClock
import R5HighBodyRead

/-! 第一表按整体切片读，后续各行按严格较早的表格位置读。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5HighEvents
open OmegaY.PTO.Gap Thin Reduct HeadClock BoundedDef HullTriangle Function
open HeadClock.OldDef (Base Obj ordObj)
open R5HighAux.Old R5HighCuts R5WDescent
noncomputable section
variable {B : Base} {K n : ℕ} {G : Grid K n B}

theorem Grid.first_iff (e : G.E) : (ofLex e.val).1.val = 0 ↔ e = G.first := by
  refine ⟨fun h => ?_,fun f => by rw [f]; rfl⟩
  rcases G.casesE e with rfl|rfl|rfl|⟨q,b,a,rfl⟩
  · rfl
  · change (2 : Fin (n+6)).val = 0 at h
    rw [Grid.two_val] at h; contradiction
  · change n+5 = 0 at h; omega
  obtain ⟨i|p,rfl⟩ := toLex.surjective q
  · change (1 : Fin (n+6)).val = 0 at h
    rw [Fin.val_one] at h; contradiction
  change (ofLex p).1.val + 3 = 0 at h; omega

structure History (G : Grid K n B) where
  start : Slice B.H
  table : Oracle K (n+6) B

namespace History
variable (A : History G)

def marks (a : O B.H) (e : G.E) : Prop :=
  if (ofLex e.val).1.val = 0 then A.start.kept a
  else A.table (ofLex e.val).1 (ofLex e.val).2 (R5HighBody.flag B a)

def pick (e : G.E) (x : Obj B) : Prop :=
  if (ofLex e.val).1.val = 0 then A.start.selected x
  else A.table (ofLex e.val).1 (ofLex e.val).2 (R5HighBody.chosen B x)

def pool (e : G.E) (x : Obj B) : Prop := ∀ u, u < e → A.pick u x

theorem base {e : G.E} (l : G.first < e) (x : Obj B) (h : A.pool e x) : A.start.selected x :=
  (if_pos ((Grid.first_iff G.first).mpr rfl) : A.pick G.first x = _ ) ▸ h G.first l

theorem consult (u e : G.E) (j : Fin ((ofLex e.val).1.val+1))
    (p : R5HighAux.index (ofLex e.val).1 j = (ofLex u.val).1) (x : Obj B) :
    earlier A.table (ofLex e.val).1 (ofLex e.val).2 j (ofLex u.val).2 x ↔
      u < e ∧ A.table (ofLex u.val).1 (ofLex u.val).2 x := by
  unfold earlier
  rw [p]
  apply and_congr_left'
  change _ ↔ u.val < e.val
  rw [Prod.Lex.lt_iff]
  have le : (ofLex u.val).1 ≤ (ofLex e.val).1 := by rw [← p]; exact Nat.le_of_lt_succ j.isLt
  constructor
  · intro h; exact le.lt_or_eq.imp_right fun z => ⟨z,h z⟩
  rintro (l|⟨_,l⟩) q
  · exact (l.ne q).elim
  exact l

theorem past (u e : G.E) (l : u < e) :
    ∃ j : Fin ((ofLex e.val).1.val+1), ∀ x,
      earlier A.table (ofLex e.val).1 (ofLex e.val).2 j (ofLex u.val).2 x ↔
        A.table (ofLex u.val).1 (ofLex u.val).2 x := by
  have le := (Prod.Lex.lt_iff.mp (show u.val < e.val from l)).elim le_of_lt (fun t => t.1.le)
  exact ⟨⟨_,Nat.lt_succ_of_le le⟩,fun x => (A.consult u e _ rfl x).trans (and_iff_right l)⟩

variable {T : Obj B → Oracle K (n+6) B} {z : Obj B} (D : G.Detectable)
  (st : Stored B T) (eq : A.table = T z)
include st eq

theorem small (p : Def B.V {mark} A.start.kept) :
    Def B.V (up {D.events.code} mark) (fun z => A.marks z.2 z.1) := by
  have u : Term {D.events.code} D.events.code := .inl rfl
  refine D.via (e:=Prod.fst) (u.fst mark) (fun y s => if (ofLex s).1.val = 0 then
    A.start.kept y.2 else A.table (ofLex s).1 (ofLex s).2 (R5HighBody.flag B y.2)) ?_
  intro Y Δ π m i t l
  dsimp only [ofLex_toLex]
  by_cases h : i.val = 0 <;> simp only [h,if_true,if_false]
  · apply p.comp (Prod.snd ∘ π)
    rintro _ (rfl : _ = mark)
    exact m.term (Term.snd _ _)
  rw [eq]
  exact R5HighBody.flag_bound st i (t:=t) (z:=fun _ => z) (f:=Prod.snd ∘ π) l
    (Term.const _) (m.term (Term.snd _ _))

theorem pick_def (p : Def B.V {old} A.start.selected) :
    Def B.V (up {D.events.code} old) (fun z => A.pick z.1 z.2) := by
  have u : Term {D.events.code} D.events.code := .inl rfl
  refine D.via (e:=Prod.fst) (u.fst old) (fun y s => if (ofLex s).1.val = 0 then
    A.start.selected y.2 else A.table (ofLex s).1 (ofLex s).2 (R5HighBody.chosen B y.2)) ?_
  intro Y Δ π m i t l
  dsimp only [ofLex_toLex]
  by_cases h : i.val = 0 <;> simp only [h,if_true,if_false]
  · apply p.comp (Prod.snd ∘ π)
    rintro _ (rfl : _ = old)
    exact m.term (Term.snd _ _)
  rw [eq]
  exact R5HighBody.chosen_bound st i (t:=t) (z:=fun _ => z) (x:=Prod.snd ∘ π) l
    (Term.const _) (m.term (Term.snd _ _))

end History
end
end R5HighEvents

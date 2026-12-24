import R5WKeysJoint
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
variable {m : ℕ} {D : R5WCode.Decoder m} {x y : Old V} {z v i j : Num V}
  {f : Num V → Num V} {u : Num V → Old V}

structure Checked (D : R5WCode.Decoder m) : Prop where
  sound : Sound R D
  total : ∀ a, Total R D a

theorem checked (names : BareRun.Named H) (ad : Admissible H (OldInduction.old H ∘ f))
    (fall : ∀ i j, i < j → Earlier R (f j) (f i)) (ok : ∀ n, (extra D).check R (f n)) : Checked R D := by
  refine ⟨sound D R names ad fall (fun n => (ok n).1),?_⟩
  intro a X p b q i l Y t c r j k
  obtain ⟨n,g⟩ := R5WMixedRows.unbounded R names ad fall a
  exact (ok n).2 _ (p.trans g) _ (q.trans g) _ l _ (t.trans g) _ (r.trans g) _ k

variable {R} (s : Checked R D) (a : Origin R H x z) (b : Origin R H y v)
  {d : TextOrder R H A} {p : Parts H A B} (c : Complete R d p)
  {K : Type} [LinearOrder K] {k : Keys V K} (r : Reads R p k)

include a b s in
theorem compare_or_equal :
    R5WMixed.Before R D (loc R z) (loc R v) ∨ R5WMixed.Before R D (loc R v) (loc R z) ∨
    Equal R (loc R z) (loc R v) ∧ Equal R (loc R v) (loc R z) := by
  let u := max (word R z) (R5WBranches.base R z)
  let t := max (word R v) (R5WBranches.base R v)
  have g := s.total (max u t) _ ((le_max_left ..).trans (le_max_left ..)) _
    ((le_max_right ..).trans (le_max_left ..)) _ a.real _ ((le_max_left ..).trans (le_max_right ..)) _
    ((le_max_right ..).trans (le_max_right ..)) _ b.real
  simpa only [site,word,R5WBranches.base,col,layer,R5WPool.bottom,R.pair_unpair] using g

include a b s c r in
theorem mixed_iff : k.value x (start R z) < k.value y (start R v) ↔ R5WMixed.Before R D (loc R z) (loc R v) := by
  refine ⟨fun l => ?_,mixed s.sound a b c r⟩
  rcases compare_or_equal s a b with t|t|⟨t,q⟩
  · exact t
  · exact (l.not_ge (mixed s.sound b a c r t).le).elim
  have e := root_equal s.sound a b c (t _ ((R5WBlocks.zero_le R _).trans_lt a.real) (at_zero R a.real)).2
  have g : p.body x = p.body y := by
    apply (c.eq ..).mpr
    funext i
    rw [bodyRow,bodyRow]
    split
    · rename_i h
      rw [a.eq] at h
      obtain ⟨m,f⟩ := t i ((R5WBlocks.shift_ge R _ _).trans_lt h.2.1) h.2
      rw [if_pos (show has R (address R H y) i by rw [b.eq];exact ⟨h.1,m⟩)]
      exact congrArg WithBot.some (weight_equal a.ink b.ink (body_paint s.sound a h.1)
        (body_paint s.sound b h.1) (congrArg (column R) f))
    rename_i h
    rw [if_neg]
    intro m
    rw [b.eq] at m
    rw [a.eq] at h
    exact h ⟨m.1,(q _ ((R5WBlocks.shift_ge R _ _).trans_lt m.2.1) m.2).1⟩
  unfold rootRow at e
  rw [r.compare,e,g,Before] at l
  exact ((l.resolve_left (diff_irrefl _)).2.false).elim

variable (src : Source R D f) (w : ∀ i, R5WBlocks.member H R f (u i))
include src w in
theorem ticket_origin (t : R5WBranches.Ticket R H u (numeral H z)) :
    Origin R H (numeral H z) z ∧ ∃ g j, Load R H (numeral H z) z g ∧ Reply R (head R z) j := by
  obtain ⟨i,root,_,st,c⟩ := R5WFreeze.ticket src w t
  obtain ⟨_,e,q⟩ := c.resolve_right fun h => h.1.false
  obtain rfl := OldInduction.old_inj H q
  have g := zero_load R (H := H) st
  have l : col R z < len R (word R z) := by rw [← (same_step st).1];exact st.2.1
  refine ⟨⟨address_eq R g,mono R st,l,?_⟩,_,_,g,st.2.2.2.2⟩
  have j := w i
  rw [e] at j
  have rootRead := src.atRoot R ((inPool_iff H R f root).mpr j)
  obtain ⟨n,eq,_⟩ := (inPool_iff H R f root).mpr j
  have seen := rootRead.listed
  rw [eq,(same_step st).1,(same_step st).2] at seen
  obtain ⟨line,listed,attach⟩ := seen
  have lt : phys R z < len R line := by rw [attach.1];exact R5WBlocks.shift_strict R _ l
  have test := (((src.inspect n).layer listed).2 _ lt (base_le R _ _)).1
  rw [show get R line (phys R z) = head R z from attach.2.2 _ l] at test
  intro j h
  obtain ⟨u,b,par,_⟩ := test.2.2 j h
  rw [stored,par.2];exact (R5WBlocks.next R).mpr b
end
end R5WKeys

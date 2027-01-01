import R5ZEvenYNative
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace R5ZEvenY
open R5Z R5ZStableScanY R5ZHeadWF R5ZStableY
open R5ZZoneYRun (fullHead treeHead RealHead supportLeaves)
open R5Z.Cantor.Queries (weak Fixed)
open R5Z.Cantor.Queries.Heads (weak_model)
open R5Z.Cantor.Queries.LiftRun (toB)
open OmegaY.Expansion.Dynamics (Expr)
open R5ZTipStruct (resolveTrees)
open BTBMS (Forest)

/-- 任意单枚双裸块，若补锚后的表还满足根 1 返回许可，回冠不改变它。 -/
theorem direct {s : Expr} {w : Y} (e : s.val = fullHead w) (d : Letter.Double w)
    (l : Letter.Relative s) :
    Letter.Epsilon s ∧ Letter.Entry s [w] ∧ StrongRun.strong s.val = s.val ∧
    LetterRun.letters s.val = [w] ∧ LetterRun.entry s.val = [w] ∧
    YRestore.support w = [1,2] ∧ YRestore.joinLetters [w] = s.val ∧
    CrownThin.crown s.val = s.val ∧ YRestore.restoreY [w] = s.val ∧
    YRestore.read? [w] = some s.val := by
  have a := Letter.SupportY.input_raw e d
  obtain ⟨b,v,g⟩ := Letter.crown_four a.strong l a.first
  have r := StrongRun.strong_eq v g
  have u : LetterRun.letters s.val = [w] := by
    obtain ⟨xs,rfl,k⟩ := d
    have cut : Letter.cut4 xs = (xs,[]) := by
      clear * - k
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [Letter.cut4_cons,ih (fun i m => k i (.tail _ m)),Letter.splitDigit,
          if_neg (k _ List.mem_cons_self).ne']
    rw [e,LetterRun.letters_cut4,fullHead,Letter.cut4_cons,Letter.cut4_cons,Letter.cut4_cons,cut];rfl
  have h : LetterRun.entry s.val = [w] := by rw [LetterRun.entry,r,u]
  have i := (LetterRun.graph v).mp h
  refine ⟨v,i,r,u,h,?_,(YRestore.join_entry v i).trans r,?_,YRestore.restore_entry v i,
    YRestore.read_iff.mpr ⟨s,rfl,v,i⟩⟩
  · rw [YRestore.head_eq v i ((Letter.direct_strong v).mpr g)]
    change s.val.take (s.val.idxOf 4) = _
    obtain ⟨xs,rfl,_⟩ := d
    rw [e];rfl
  rw [CrownThin.crownMap (.inr a.strong.toThin) l,b]

theorem external (p : Bool) :
    (∃ s : Expr, s.val = original p ∧ Letter.Epsilon s ∧ Letter.Entry s [head p]) ∧
    Cantor.Weak.valid (original p) = true ∧ Fixed Cantor.Y (original p) ∧
    StrongRun.strong (original p) = original p ∧ LetterRun.letters (original p) = [head p] ∧
    LetterRun.entry (original p) = [head p] ∧ YRestore.support (head p) = [1,2] ∧
    YRestore.joinLetters [head p] = original p ∧ CrownThin.crown (original p) = original p ∧
    YRestore.restoreY [head p] = original p ∧ YRestore.read? [head p] = some (original p) := by
  obtain ⟨s,e,_,l,_⟩ := native_trace p
  have f := (permission p).1
  obtain ⟨v,i,h,u,r,a,j,b,c,d⟩ := direct e f.1.1.1 l
  have k := (recoverY f).1
  rw [c] at k
  rw [←e]
  exact ⟨⟨s,rfl,v,i⟩,(Cantor.Weak.valid_iff _).mpr ⟨⟨s,v.1⟩,rfl⟩,k,h,u,r,a,j,b,c,d⟩

theorem domain (p : Bool) (r : Y → Option Forest) :
    RealHead (head p) ∧ yFace.Fin (head p) ∧ stable (head p) = true ∧
    treeHead (head p) = head p ∧ supportLeaves (head p) = [] ∧
    weak.blocks (original p) = [head p] ∧ weak.calls (original p) = [] ∧
    yFace.dense (head p) = some (head p) ∧
    toB r (head p) = (r (head p)).filter R5ZStableBT.stable := by
  obtain ⟨f,h,_⟩ := permission p
  obtain ⟨_,_,_,_,_,a,_⟩ := external p
  obtain ⟨_,_,_,_,_,_,b,_⟩ := R5ZStableEntryY.entry f h
  have k : supportLeaves (head p) = [] := by cases p <;> rfl
  refine ⟨f.1,f,h,b,k,a,?_,?_,Cantor.Queries.LiftRun.terminalY r h⟩
  · change (LetterRun.entry _).flatMap supportLeaves = _
    rw [a,List.flatMap_singleton,k]
  apply weak_model.law.identity _ f.1
  change ∀ x ∈ supportLeaves (head p), _
  rw [k];simp
end R5ZEvenY

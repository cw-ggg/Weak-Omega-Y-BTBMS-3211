import R5ZFeeRelativeCall
/-! 从实格投回首锚，再由唯一字母得到完整强代表。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Fee.Pieces.Forest.Relative.Cert
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5ZChain (Law pieces pieces_iff fee)
noncomputable section
variable {A : Table} {G : Grid} {n i x j d r : ℕ} {h g H : Addr}


theorem lookup (a : A.bit = bit G) (w : (h,i) ∈ G j)
    (v : ∀ p ∈ G j, p.2 = i → p.1 ≤ h) : Letter.Slot A i j (some h) := by
  rw [Letter.Slot,a];exact ⟨w,fun g t => v (g,i) t rfl⟩

theorem along {B : Table} {p : Option Addr} (a : A.Same B n) (b : j < n) (k : Letter.Slot A i j p) :
    Letter.Slot B i j p := by
  cases p with
  | none => exact fun _ u => k _ ((a b).mpr u)
  | some _ => exact ⟨(a b).mp k.1,fun _ u => k.2 _ ((a b).mpr u)⟩

theorem adj (a : A.bit = bit G) (w : (h,i) ∈ G (i+1)) : A.Child i (i+1) := by
  refine ⟨⟨h,by rw [a];exact w⟩,?_⟩
  intro k l y;exact l.not_ge (Nat.lt_succ_iff.mp y.lt)

theorem anchor_word {s : Expr} (u : s.val = shortY true) (v : (code s).bit = bit (shortGrid true)) :
    Letter.SupportY.AnchorY (head true) s := by
  obtain ⟨t,e,b,_,_⟩ := actual_grid true
  let y := OmegaY.Expansion.Dynamics.take s 3
  have z : y.val = [1,2,7] := by change s.val.take 3 = _;rw [u];rfl
  have p : (code s).Same (code y) 3 := by unfold y;rw [code_take];exact (take_same _ _).symm
  have c : Letter.Slot (code t) 2 3 (some (single 2 3)) := lookup b (by decide +kernel) (by decide +kernel)
  refine ⟨t,y,3,e,⟨by decide,by rw [len,z];rfl,by rw [z];rfl,?_,?_,?_⟩,?_⟩
  · intro j l h;have : j = 2 := by omega
    subst j;exact along p (by decide) (lookup v (by decide +kernel) (by decide +kernel))
  · intro i j o l a h w
    have : j = 2 := by omega
    subst j;have : i = 1 := by omega
    subst i;rw [Letter.slot_unique w c]
    exact along p (by decide) (lookup (h:=single 1 3) v (by decide +kernel) (by decide +kernel))
  · intro j l h;have : j = 2 := by omega
    subst j;refine ⟨by rw [e];decide,?_⟩
    rintro i (⟨l,h,t⟩|⟨_,_,t⟩)
    · have : i = 2 := by omega
      subst i;exact (show some (single 2 3) ≠ some secondRow by decide) (Letter.slot_unique c t)
    exact (show some (single 2 3) ≠ some ground by decide) (Letter.slot_unique c t)
  have l : 3+1 < len t := by rw [len,e];decide
  refine .inr (.inr ⟨l,by rw [e];decide,2,2,1,⟨.inl ⟨by decide,by decide,
    lookup b (by decide +kernel) (by decide +kernel)⟩,?_⟩,adj (h:=secondRow) b (by decide +kernel),?_,?_⟩)
  · intro k m;have := YRestore.mark_range (by decide) m;omega
  · exact ⟨⟨secondRow,(p (show 2 < 3 by decide)).mp (by rw [v,bit];decide +kernel)⟩,
      fun t a => t.not_ge (Nat.lt_succ_iff.mp a.lt)⟩
  rw [z,u];rfl

theorem anchor_value : YRestore.support (head true) = [1,2,7,13] := by
  obtain ⟨s,u,v⟩ := small_grid true
  rw [YRestore.support,YRestore.anchor_eq (anchor_word u v),u];decide +kernel

theorem strong_value : YRestore.joinLetters [head true] = [1,2,7,13,4,11,19,31,62,93,102] := by
  obtain ⟨s,u,v⟩ := small_grid true
  have l := (YRestore.member_support singleton List.mem_cons_self).mp (anchor_value.trans u.symm)
  have a := ((Letter.SupportY.actual_level singleton).mp l).1.resolve_left (by rw [u];decide)
  have k := LetterRun.capY_length a.1
  rw [u] at k
  have q : LetterRun.capY [1,2,7,13] ≠ head true := by
    intro w
    change (LetterRun.capY [1,2,7,13]).length + 1 = 4 at k
    rw [w] at k;contradiction
  rw [YRestore.joinLetters,anchor_value,if_neg (by simp [YRestore.jump,q])];rfl
end
end R5Z.Fee.Pieces.Forest.Relative.Cert

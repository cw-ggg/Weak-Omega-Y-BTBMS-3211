import R5ZSupportYClip
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}
variable {bs cs : Blocks}

def JoinLetters (bs : Blocks) (s : Expr) :=
  match bs with
  | [] => s.val = [1,2]
  | d :: tail => ∃ a, Support d a ∧
      ((Jump a d ∧ s.val = a.val ++ tail.flatten) ∨ (¬Jump a d ∧ s.val = a.val ++ bs.flatten))

theorem joins (p : Admissible bs) : JoinLetters bs s ↔ Join bs s := by
  cases bs with
  | nil => obtain ⟨_,_,_,⟨_,_,_,e,_⟩,_⟩ := p;contradiction
  | cons d tail =>
    have eq (a : Expr) (l : Level d a) : Jump a d ↔ Skip a d :=
      and_congr_right (fun k => direct_cap (l.1.resolve_left k).1)
    constructor
    · rintro ⟨a,y,b⟩
      have h := (support_level p).mp y
      exact ⟨_,_,_,rfl,h,by rw [←eq a h];exact b⟩
    rintro ⟨_,_,a,e,h,b⟩
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨_,(support_level p).mpr h,by rw [eq a h];exact b⟩

def Restore (bs : Blocks) (s : Expr) := ∃ t, JoinLetters bs t ∧ Loop t s

theorem restore_unpack (p : Admissible bs) : Restore bs s ↔ Unpack bs s := by
  simp only [Restore,Unpack,joins p,assemble_join p]

theorem entry_restore (e : Epsilon s) (h : Entry s bs) : Restore bs s :=
  (restore_unpack (entry_spec e h).2.2.2).mpr (entry_unpack e h)

theorem restore_iff (p : Admissible bs) : Restore bs s ↔ Epsilon s ∧ Entry s bs :=
  (restore_unpack p).trans (unpack_iff p)

theorem restore_leaf (p : Admissible bs) : Restore bs s ↔ Leaf bs s :=
  (restore_iff p).trans leaf_inverse.symm

theorem restore_total (p : Admissible bs) : ∃! s, Restore bs s := by
  simp only [restore_iff p];exact entry_image.mp p

theorem restore_order (p : Admissible bs) (q : Admissible cs) (f : Restore bs s) (g : Restore cs t) :
    Before bs cs ↔ Dynamics.Lex s t :=
  unpack_order p q ((restore_unpack p).mp f) ((restore_unpack q).mp g)
end R5Z.Letter.SupportY

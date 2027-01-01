import R5ZFeeTreeTag
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q f m i j u v k : ℕ} {h g H : Addr} {σ : Atlas}
open OY.Projection
variable {x d : ℕ}

theorem strict (o : A.Ordered) (r : B.Ordered) (s : A.Same B x)
    (a : A.BelowCol q x) (b : B.BelowCol q x) (v : records A x < records B x) :
    physical A q < physical B q := by
  have l := a.left
  have u := (((block o (l.trans (Table.bound a.choose_spec))).span _).mp a).2
  have w := (((block r (l.trans (Table.bound b.choose_spec))).span _).mp b).2
  rw [physical,physical,rows_split A l u.le,rows_split B l w.le,common_rows s le_rfl,
    rows_cons u,rows_cons w]
  exact List.Lex.append_left _ (.rel v) _

theorem weak (o : A.Ordered) (r : B.Ordered) (s : A.Same B x)
    (a : A.BelowCol q x) (b : B.BelowCol q x) (v : records A x ≤ records B x) (n : A.n = x+1)
    (σ τ : Atlas) : tagged σ A q ≤ tagged τ B q := by
  have l := a.left
  have w := (((block r (l.trans (Table.bound b.choose_spec))).span _).mp b).2
  have t : rows A (q+1) (x+1) ≤ physical B q := by
    rw [physical,rows_split A l (Nat.le_succ _),rows_split B l w.le,common_rows s le_rfl,
      rows_cons (Nat.lt_succ_self _),rows_cons w]
    suffices ∀ W : Word, W ++ (records A x :: rows A (x+1) (x+1)) ≤ W ++ (records B x :: rows B (x+1) (endpoint B q)) from this _
    intro W
    induction W with
    | cons a W ih => exact List.cons_le_cons a ih
    | nil =>
      rw [show rows A (x+1) (x+1) = [] by simp [rows]]
      exact consLe.mpr (v.lt_or_eq.imp_right (fun k => ⟨k,bot_le⟩))
  rw [complete o a n,tagged]
  exact Prod.Lex.le_iff.mpr (t.lt_or_eq.imp_right (fun k => ⟨k,pure_min _⟩))

def shift (q d : ℕ) : Piece → Piece := pair (moveWord q d) (pair id (PacketMap.packet q d))

theorem shift_mono (q d : ℕ) : StrictMono (shift q d) := by
  unfold shift
  apply pair_strict (map_strict (map_strict (moved_strict q d)))
  apply pair_strict strictMono_id
  rw [←packet_rank]
  exact packet_strict (pushMono _ _)

theorem copy (w : Window A B q d g) (o : A.Ordered) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (σ τ : Atlas) : tagged τ B (q+d) = shift q d (tagged σ A q) := by
  obtain ⟨_,p,_⟩ := w.raised
  have l := w.last.earlier
  rw [complete w.ord (w.site l le_rfl) b,complete o (show A.BelowCol q (q+d) from ⟨_,p.bit⟩) a,
    Nat.add_right_comm q d 1,Nat.add_right_comm (q+d) d 1,moved_rows w a b (Nat.lt_succ_self _),Nat.add_right_comm q 1 d]
  rfl

def Expanded (C A B : Table) (q d j : ℕ) : Prop :=
  let L := tagged (left q d) A q
  let R := tagged (right q d) B (q+d)
  let U := tagged (left q d) C q
  let V := tagged (right q d) C (q+d)
  R = shift q d L ∧ U < L ∧ R ≤ V ∧ (j < q+d → R < V) ∧ shift q d U < V

variable {s a b : Expr} {n : ℕ}

theorem expanded (f : FirstFrom (code s) 2 q d j) (top : SlotMax (code s) (q+d) q g)
    (t : ActualTrial s a b q d j g n) : Expanded (code s) (code a) (code b) q d j := by
  have w := t.window
  have o := code_order s
  have k := copy w (code_order _) t.width t.width' (left q d) (right q d)
  obtain ⟨_,p,y,pre⟩ := t.certificate
  have h := (virtual_smaller y)
  rw [← records_before (pre.trans y.start.symm) (Nat.lt_succ_self _)] at h
  have up : tagged (left q d) (code s) q < tagged (left q d) (code a) q :=
    Prod.Lex.lt_iff.mpr (.inl (strict o (code_order _) t.same ⟨_,top.bit⟩ ⟨_,p.bit⟩ h))
  have br := f.branch o ⟨_,top.bit⟩
  have r := (f.within o).2
  have l := f.over.start
  have c := star_cut f o p y pre t.width'
  have u := w.site l (by omega)
  have lt (v : j < q+d) : tagged (right q d) (code b) (q+d) < tagged (right q d) (code s) (q+d) :=
    Prod.Lex.lt_iff.mpr (.inl (strict w.ord o c.common u br (c.strict (by rw [t.width'];omega))))
  have le : tagged (right q d) (code b) (q+d) ≤ tagged (right q d) (code s) (q+d) := by
    rcases lt_or_ge j (q+d) with j0|j0
    · exact (lt j0).le
    exact weak w.ord o c.common u br c.last (by rw [t.width'];omega) _ _
  exact ⟨k,up,le,lt,((shift_mono q d up).trans_eq k.symm).trans_le le⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree

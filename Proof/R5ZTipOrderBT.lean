import R5ZTipOrderLine
import R5ZRenameBTCompare

namespace R5ZTipOrder

theorem replicate_mono {A : Type} [LinearOrder A] (a : A) :
    StrictMono (fun n => List.replicate (n+1) a) := by
  have h (n m : ℕ) (l : n < m) : List.replicate n a < List.replicate m a := by
    induction n generalizing m with
    | zero => cases m with | zero => omega | succ => rw [List.replicate_succ];exact List.Lex.nil
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m => rw [List.replicate_succ,List.replicate_succ (n:=m)];exact List.Lex.cons (ih m (by omega))
  exact fun _ _ e => h _ _ (Nat.succ_lt_succ e)

open BTBMS R5ZZoneBTRun R5ZTipCompress.BT R5ZRenameBT
noncomputable def ordinary : Side Forest :=
  ⟨frame,Regular,Positive,fun n => .node (List.replicate (n+1) [])⟩

theorem back {x : Forest} (r : Regular x) : frame.install (frame.body x) (values x) = some x := by
  rw [install_body,replace,zones_plain,Prod.mk.eta,r.install];cases x;rfl

theorem align {x y : Forest} {R : Forest → Forest → Prop} (a : Regular x) (b : Regular y)
    (e : frame.body x = frame.body y) (p : List.Forall₂ R (values x) (values y)) :
    Align R [some 0] [some 0] id 1 x.cols y.cols := by
  obtain ⟨z,c⟩ := a.again (positive y) p.length_eq.symm
  have t : some z = some y := c.run.symm.trans
    ((install_body _ _).symm.trans (by rw [e]; exact back b))
  obtain rfl := Option.some.inj t
  exact align_changed a c p

theorem ordinary_sound : Sound ordinary := by
  constructor
  · intro n;exact ⟨_,List.replicate_succ⟩
  · intro n m l
    change (Tree.node (List.replicate (n+1) []) : Forest) < Tree.node (List.replicate (m+1) [])
    simp only [R5Z.Phys.board_lt,R5Z.Phys.board,List.map_replicate]
    exact replicate_mono _ l
  · rintro b xs ⟨d,i,rfl,e⟩ h
    obtain ⟨y,c⟩ := Regular.again i h e.symm
    exact ⟨y,(install_body d _).trans c.run,c.regular,congrArg encode c.body,c.values⟩
  intro R a b x y k i j l m e f u v
  have c := compare_all (R:=R) k (align i l e u) root_link (align j m f v)
  simpa only [R5ZPaste.node_cols] using (board_cmp.mpr c).lt
end R5ZTipOrder

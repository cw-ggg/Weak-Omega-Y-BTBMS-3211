import R5SeriesRowsEnd

/-! 单向比较原理。闭段的无损对齐和有效公开切割。。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Rows
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (Ready code child Live rank_limit smaller)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Layer (EndPoint Points After)
open Grid (H GH)
open Ordinal
open scoped Ordinal
noncomputable section
variable {A B : Table} {e r x n a i j k d m v : ℕ} {h g : Addr} {f : ℕ → ℕ}
  {u : Family} {δ : Bool} {P : Points} {cs : List TBMS.Native.Column} {y : Cut}

open Socket R5PointAnchor R5WReselectReview TBMS.Native in
theorem shrink {x t : Cut} (h : v < cs.length) (eq : code y = Socket.out cs v (code x))
    (l : R t ≤ R x) : ∃ b, R b ≤ R y ∧ code b = Socket.out cs v (code t) := by
  have walk {k : Cut} (s : R t ≤ R k) (g : Generated (out cs v (code k))) :
      R4Prefix.Path (out cs v (code t)) (out cs v (code k)) := by
    induction k using R5WEqualityWindow.orderF.wf.induction with
    | h k ih =>
      rcases s.eq_or_lt with same|lt
      · have q : t = k := by
          letI := R5WEqualityWindow.orderF
          apply Ordinal.typein_injective below;rw [← R5TriProbe.position,← R5TriProbe.position,same]
        subst t;exact .refl
      have ne : code k ≠ .nil := fun e => by rw [rank_nil e] at lt; exact (not_lt_of_ge bot_le) lt
      obtain ⟨m,l⟩ := cofinal lt
      have p : R4Prefix.Path (out cs v (code (child k m))) (out cs v (code k)) := by
        rcases split_word (code k) with blank|⟨c,last⟩|h
        · contradiction
        · apply R4Prefix.columns g
          rw [drop _ last,last,out_snoc,Expr.columns]
          exact List.prefix_append _ _
        exact .single ⟨(out_live h).ne,m,out_step (by assumption) h m⟩
      exact (ih _ (prior ne _) l (R4Prefix.generated g p)).trans p
  have u := walk l (by rw [← eq];exact gen _)
  rw [← eq] at u
  obtain ⟨b,r,c⟩ := of_path u
  exact ⟨b,c,r⟩

theorem exact_part {x : Cut} (w : e ≤ A.n) (t : Trace δ (A.take e) cs P) (a : After A e r)
    (s : P r v) (f : wt e A = R x) (q : (code y).columns = Socket.run cs v (code x))
    (h : Smaller δ A) (ih : Smaller δ (A.take e) → ∀ {z}, (code z).columns = cs → Rel δ (wt 2 (A.take e)) (R z)) :
    Rel δ (wt 2 A) (R y) := by
  have b := (t.info s).2.1
  have d := a.root.trans a.early
  have eq : code y = Socket.out cs v (code x) := by apply Scope.cols_inj;rw [q,Socket.out_cols]
  rcases R5PointAnchor.split_word (code x) with z|⟨c,z⟩|z
  · have j : A.n ≤ e := le_of_not_gt fun k => (wt_pos k).not_ge (f.le.trans_eq (R5PointAnchor.rank_nil z))
    rw [take_long j] at ih
    apply ih h
    rw [q,z,Socket.run];simp [TBMS.Native.Expr.columns]
  · rw [R5PointAnchor.rank_last z] at f
    obtain ⟨j,l,w',m,p⟩ := a.succ f
    have r0 : Trace δ (A.take j) (Socket.run cs v (code (child x 0))) P := by
      apply Trace.part (le_min l w) _ (a.take _) s (.eq m)
      rw [take_take _ l];exact t
    have col : (code y).columns = Socket.run cs v (code (child x 0)) ++ [R5PointAnchor.bare (v+1)] := by
      rw [q,z,R5PointAnchor.drop _ z,Socket.run,Socket.run,TBMS.Native.Expr.columns,List.map_append,
        List.map_singleton,Socket.port_nil,List.append_assoc]
    have live : Live (code y) := by
      rw [eq,z,Socket.out_snoc,Socket.port_nil];exact ⟨_,_,_,_,rfl⟩
    have u (n : ℕ) : Rel δ (wt 2 (term p n)) (R (child y n)) := by
      obtain ⟨_,b'⟩ := r0.expose s a.root (Trace.part w t a s (.eq (f.trans (R5PointAnchor.rank_last z).symm))).cross p col n
      exact h (lt_wt (term_step p w' a.root.le n)) b' rfl
    rw [wt_limit p w' a.root.le,rank_limit live]
    exact Rel.lim u
  · have live : Live (code y) := by rw [eq];exact Socket.out_live z
    cases δ with
    | false =>
      change R y ≤ wt 2 A
      rw [rank_limit live]
      apply Ordinal.iSup_le
      intro n
      have c := (smaller z.ne n).trans_eq f.symm
      obtain ⟨B,k,l,p,m,_,u⟩ := a.reach w c.le
      have r : R (child y n) ≤ wt 2 B := h (u c) (y:=child y n) (.part l (p ▸ t) k s (.eq m))
        (by rw [Socket.step b z eq n,Socket.out_cols])
      exact r.trans (u c).le
    | true =>
      change wt 2 A ≤ R y
      obtain ⟨j,g,i,w',p,l⟩ := a.active f z
      rw [wt_limit p w' (d.le.trans l)]
      apply Ordinal.iSup_le
      intro n
      have c := lt_wt (term_step p w' l n)
      obtain ⟨x',u⟩ := lowerAt (c.trans_eq f)
      obtain ⟨y',v',m⟩ := Socket.realized b z eq (u.trans_lt (c.trans_eq f))
      have l' := l.trans p.left.le
      exact (show wt 2 (term p n) ≤ R y' from h (lt_wt (term_step p w' (d.le.trans l) n)) (y:=y')
        (.part (by rw [term_n];exact l'.trans (border_ge _ _ _))
          (by rw [term_cut _ _ l'];exact t) (a.next p l n) s (.eq u.symm)) (by rw [m,Socket.out_cols])).trans v'.le

theorem part_solve {x : Cut} (w : e ≤ A.n) (t : Trace δ (A.take e) cs P) (a : After A e r)
    (s : P r v) (f : Rel δ (wt e A) (R x)) (q : (code y).columns = Socket.run cs v (code x))
    (h : Smaller δ A) (ih : Smaller δ (A.take e) → ∀ {z}, (code z).columns = cs → Rel δ (wt 2 (A.take e)) (R z)) :
    Rel δ (wt 2 A) (R y) := by
  cases δ with
  | false =>
    obtain ⟨B,v',g,e',m,d,_⟩ := a.reach w (show R x ≤ wt e A from f)
    have u : R y ≤ wt 2 B := exact_part g (e'.symm ▸ t) v' s m q
      (fun {_} b => h (b.trans_le d)) (by rw [e'];exact ih)
    exact u.trans d
  | true =>
    rcases (show wt e A ≤ R x from f).eq_or_lt with g|g
    · exact exact_part w t a s g q h ih
    obtain ⟨z,l⟩ := lowerAt g
    have eq : code y = Socket.out cs v (code x) := by apply Scope.cols_inj;rw [q,Socket.out_cols]
    obtain ⟨b,m,u⟩ := shrink (t.info s).2.1 eq (l.trans_lt g).le
    have k : wt 2 A ≤ R b := exact_part w t a s l.symm (by rw [u,Socket.out_cols]) h ih
    exact k.trans m

theorem solve (δ : Bool) (A : Table) : Sound δ A := by
  induction A using (InvImage.wf (wt 2) Ordinal.lt_wf).induction with
  | h A ih =>
    have small : Smaller δ A := fun {_} u => ih _ u
    clear ih
    intro P cs y t q
    induction t generalizing y with
    | @base A x w c g r b =>
      have e : y = x := R5PointAnchor.code_inj (Scope.cols_inj q)
      rw [e];exact b
    | mark w c t p s => exact mark_solve w c t p s q small
    | part w t a s e ih => exact part_solve w t a s e q small (fun h _ u => ih h u)

end
end R5Series.Rows

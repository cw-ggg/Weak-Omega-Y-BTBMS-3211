import R5GlobalInterval

/-! 在整个标准域内，后继的字面形式和精确消去，不要求余位。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Global
open R5Translator (Translation EqualRank)
open OmegaY.PTO (rho Before)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Series
open R5Series.Figure (Data raw)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open BTBMS (Forest)

variable {s y : GeneratedExpr} {b t : Cut} {w : List ℕ} {x : Forest}

def succ (p : Data) : Data := (p.1 ++ [1],.node (p.2.cols ++ [[]]))

theorem exists_succ (s : GeneratedExpr) : ∃ y, rho y = Order.succ (rho s) := by
  obtain ⟨k,p⟩ := s.property
  have a := OmegaY.PTO.rho_le_path (s:=OmegaY.PTO.root k) (t:=s) p
  have l : rho s < OmegaY.PTO.b (k+1) := a.trans_lt (OmegaY.PTO.b_strict (Nat.lt_succ_self _))
  obtain ⟨t,e,_⟩ := OmegaY.PTO.below (s:=OmegaY.PTO.root (k+2))
    ((Order.succ_le_iff.mpr l).trans_lt (OmegaY.PTO.b_strict (Nat.lt_succ_self _)))
  exact ⟨t,e⟩

open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table in
theorem weak_succ (e : rho y = Order.succ (rho s)) : y.val.val = s.val.val ++ [1] := by
  have p := (Order.lt_succ _).trans_eq e.symm
  have z : y.val.val ≠ [] := fun v => p.not_ge ((OmegaY.PTO.rho_empty v).trans_le bot_le)
  obtain ⟨i,w⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr z).ne'
  have u : (board y).n = i+1 := (code_n y.val).trans w
  rw [← core y] at e p
  rcases split_last (board y) i with q|⟨g,a,q⟩
  · rw [wt_blank u (Nat.zero_le _) (fun _ v => q v),board,← code_take] at e
    let v : GeneratedExpr := ⟨_,y.property.take i⟩
    have m : rho v = rho s := (core v).symm.trans (Order.succ_injective e)
    have a : v = s := (Ordinal.typein_inj Before).mp m
    rw [last_blank w q,← a];rfl
  rw [wt_limit q u (Nat.zero_le _)] at p
  obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp p
  exact (Order.lt_succ_iff.mp ((lt_wt (term_step q u (Nat.zero_le _) n)).trans_eq e)).not_gt h |>.elim

open R5PointAnchor (child code) in
theorem ordinary_succ (e : R t = Order.succ (R b)) :
    t.val.val = BTBMS.Tree.node (b.val.val.cols ++ [[]]) := by
  have p := (Order.lt_succ _).trans_eq e.symm
  rcases R5PointAnchor.split_word (code t) with n|⟨q,v⟩|l
  · exact (p.not_ge ((R5PointAnchor.rank_nil n).trans_le bot_le)).elim
  · rw [R5PointAnchor.rank_last v] at e
    have m := Order.succ_injective e
    rw [R5TriProbe.position,R5TriProbe.position] at m
    letI := R5WEqualityWindow.orderF
    have u : child t 0 = b := (Ordinal.typein_inj R5WReselectReview.below).mp m
    have a := R5PointAnchor.drop _ v 0
    rw [u] at a
    apply R4Validity.enc_injective
    change code t = _
    rw [v,← a,R4Validity.enc_snoc]
    have h : BTBMS.Tree.node b.val.val.cols = b.val.val := by cases b.val.val;rfl
    rw [h];rfl
  rw [R5PointAnchor.rank_limit l] at p
  obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp p
  exact (Order.lt_succ_iff.mp ((R5PointAnchor.smaller l.ne n).trans_eq e)).not_gt h |>.elim

theorem successor (h : EqualRank w x) : EqualRank (w ++ [1]) (.node (x.cols ++ [[]])) := by
  obtain ⟨s,b,rfl,rfl,r⟩ := h
  obtain ⟨y,e⟩ := exists_succ s
  have u := R5HighIntegrate.rank R5WEquality.iso y
  exact ⟨y,_,weak_succ e,ordinary_succ (b:=b) (by rw [u,e,r]),u.symm⟩

theorem empty : EqualRank [] .empty := by
  let v : GeneratedExpr := ⟨_,(OmegaY.PTO.root 0).property.take 0⟩
  obtain ⟨t,u,_⟩ := R5PointAnchor.of_path (x:=R5TriProbe.node 1) (b:=.nil)
    (R4Prefix.columns (R5PointAnchor.gen _) List.nil_prefix)
  exact ⟨v,t,rfl,R4Validity.enc_injective (u.trans R4Validity.enc_empty.symm),
    (OmegaY.PTO.rho_empty rfl).trans (R5PointAnchor.rank_nil u).symm⟩

open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table in
theorem succ_iff (w : List ℕ) (x : Forest) :
    EqualRank (w ++ [1]) (.node (x.cols ++ [[]])) ↔ EqualRank w x := by
  refine ⟨?_,successor⟩
  rintro ⟨y,t,h,k,r⟩
  let s : GeneratedExpr := ⟨_,y.property.take w.length⟩
  have e : s.val.val = w := by change y.val.val.take _ = _;rw [h,List.take_left]
  have u : (board y).n = w.length+1 := by rw [board,code_n,len,h,List.length_append];rfl
  have a : rho y = Order.succ (rho s) := by
    rw [← core y,wt_blank u (Nat.zero_le _) (fun _ v => at_one h v),board,← code_take]
    exact congrArg Order.succ (core s)
  have b : R5PointAnchor.code t = (R4Validity.enc x).snoc .nil := by
    rw [R5PointAnchor.code,k,R4Validity.enc_snoc]
    rw [show BTBMS.Tree.node x.cols = x by cases x;rfl];rfl
  exact ⟨s,_,e,R4Validity.enc_injective (R5PointAnchor.drop _ b 0),Order.succ_injective
    (a.symm.trans (r.trans (R5PointAnchor.rank_last b)))⟩

end R5Global

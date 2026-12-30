import R5GlobalWord

/-! 有一个最低活动列作为上界时，可将其下任意标准点接到前缀之后。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Translator (EqualRank)
open scoped Ordinal

open BTBMS BTBMS.Scan in
def plus (x y : Forest) : Forest := .node (x.cols ++ (shift 0 x.cols.length y).cols)

noncomputable section
variable {s t u y : GeneratedExpr} {b c z : Cut} {d : ℕ}

theorem follow (g : Free d (board s) (board t)) (n : ℕ) (v : s.val.val ≠ []) :
    Free d (board (child s n)) (board (child t n)) ∧
      (board (child t n)).take d = (board t).take d := by
  have pos : 0 < (board s).n := by rw [board,code_n];exact List.length_pos_iff.mpr v
  obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have w' : (board t).n = x+d+1 := by rw [← g.len,w];omega
  rcases split_last (board s) x with h|⟨k,i,p⟩
  · rw [show board (child s n) = (board s).take x from
        blank_code ((code_n s.val).symm.trans w) h n,
      show board (child t n) = (board t).take (x+d) from
        blank_code ((code_n t.val).symm.trans w') (g.blank h) n]
    exact ⟨g.cut x,take_take _ (by omega)⟩
  have e : mv 0 d x = x+d := by simp [mv]
  rw [native s w p,native t (w'.trans (congrArg Nat.succ e.symm)) (g.peak p)]
  exact ⟨g.step p n,term_cut _ _ (by omega)⟩

theorem descend (g : Free d (board s) (board t)) (l : rho u ≤ rho s) :
    ∃ v, Free d (board u) (board v) ∧ (board v).take d = (board t).take d := by
  induction s using OmegaY.PTO.generated_order.wf.induction generalizing t with
  | h s ih =>
    rcases l.eq_or_lt with e|l
    · obtain rfl := (Ordinal.typein_inj OmegaY.PTO.Before).mp e
      exact ⟨_,g,rfl⟩
    have v : s.val.val ≠ [] := fun e => (OmegaY.PTO.rho_empty (s:=s) e ▸ l : rho u < 0).not_ge bot_le
    obtain ⟨n,h⟩ : ∃ n, rho u ≤ rho (child s n) := by
      by_contra! bad
      exact l.not_ge ((OmegaY.PTO.first_cofinal s v).2
        (fun _ ⟨i,e⟩ => e ▸ Order.succ_le_iff.mpr (bad i)))
    obtain ⟨f,c⟩ := follow g n v
    obtain ⟨b,a,k⟩ := ih _ ((Ordinal.typein_lt_typein OmegaY.PTO.Before).mp
      (OmegaY.PTO.child_lt s v n)) f h
    exact ⟨b,a,k.trans c⟩

structure WeakRoom (s y : GeneratedExpr) : Prop where
  head : (board y).take (board s).n = board s
  len : (board y).n = (board s).n+1
  peak : (board y).Peak (board s).n G 0

theorem WeakRoom.rank (g : WeakRoom s y) : rho y = rho s * ω := by
  rw [← core,wt_single g.peak g.len (cross_zero _ _),g.head,core]

theorem WeakRoom.add (g : WeakRoom s y) (l : rho u < rho y) :
    ∃ v : GeneratedExpr, v.val.val = s.val.val ++ u.val.val ∧ rho v = rho s + rho u := by
  have l' := l
  rw [← core y,wt_limit g.peak g.len le_rfl] at l'
  obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp l'
  have f := Free.copy g.peak n
  rw [← native y g.len g.peak,← native y g.len g.peak] at f
  rw [← native y g.len g.peak,core] at h
  obtain ⟨v,a,e⟩ := descend f h.le
  rw [native y g.len g.peak,term_cut _ _ le_rfl,g.head] at e
  have p := code_injective (show code (OmegaY.Expansion.Dynamics.take v.val (board s).n) = code s.val by
    rw [code_take];exact e)
  refine ⟨v,?_,?_⟩
  · have k : v.val.val.take (board s).n = s.val.val := congrArg Subtype.val p
    exact (List.take_append_drop (board s).n v.val.val).symm.trans
      (congrArg₂ List.append k (words a))
  have m : Separate (board v) 0 (board s).n := fun ⦃_ _ _⦄ _ r t b => r.not_ge (a.no t b)
  rw [← core v,wt_add (cross_zero _ _) (Nat.zero_le _) m,e,a.weight,core,core]

open R5PointAnchor (code child) in
structure RoomB (b z : Cut) : Prop where
  head : ∃ cs, (code b).columns = .nil :: cs
  extra : code z = (code b).snoc (R5PointAnchor.bare 1)

open R4Validity TBMS.Native in
theorem enc_plus (x y : BTBMS.Forest) : enc (plus x y) = R5PointAnchor.plus (enc x) (enc y) := by
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [R5PointAnchor.plus,R5PointAnchor.join,Expr.columns_append,R5PointAnchor.free_enc,
    R4Validity.raise_enc 0,columns,columns,columns,List.length_map,plus,BTBMS.Tree.cols,List.map_append]

theorem RoomB.rank (g : RoomB b z) : R z = R b * ω := by
  obtain ⟨_,a⟩ := g.head
  exact R5PointAnchor.single_rank g.extra a

open R5PointAnchor (child code) in
theorem RoomB.add (g : RoomB b z) (l : R c < R z) :
    ∃ v : Cut, v.val.val = plus b.val.val c.val.val ∧ R v = R b + R c := by
  obtain ⟨_,a⟩ := g.head
  obtain ⟨n,e⟩ := R5PointAnchor.cofinal l
  have h := R5PointAnchor.single_succ g.extra a n
  have p := (R5PointAnchor.free (code b).columns.length).lift_le (b:=code b) rfl e
    (by change TBMSY.BTBMS.NER.Raw.Generated (R5PointAnchor.plus (code b) (code (child z n)))
        rw [← h];exact R5PointAnchor.gen _)
  change R4Prefix.Path (R5PointAnchor.plus (code b) (code c))
    (R5PointAnchor.plus (code b) (code (child z n))) at p
  rw [← h] at p
  obtain ⟨v,f,_⟩ := R5PointAnchor.of_path p
  exact ⟨v,R4Validity.enc_injective (f.trans (enc_plus _ _).symm),R5PointAnchor.rank_add f⟩

structure Room (s : GeneratedExpr) (b : Cut) : Prop where
  eq : rho s = R b
  weak : ∃ y, WeakRoom s y
  ordinary : ∃ z, RoomB b z

theorem Room.add (g : Room s b) (e : rho u = R c) (l : rho u < rho s * ω) :
    EqualRank (s.val.val ++ u.val.val) (plus b.val.val c.val.val) := by
  obtain ⟨y,a⟩ := g.weak
  obtain ⟨z,h⟩ := g.ordinary
  obtain ⟨v,r,p⟩ := a.add (l.trans_eq a.rank.symm)
  obtain ⟨w,k,t⟩ := h.add (c:=c) (by rw [← e,h.rank,← g.eq];exact l)
  exact ⟨v,w,r,k,by rw [p,t,g.eq,e]⟩

theorem WeakRoom.raw (g : WeakRoom s y) : y.val.val = s.val.val ++ [2] := by
  obtain ⟨t,m,v,o,r⟩ := last_peak ((code_n _).symm.trans g.len) g.peak
  have b : (code t).Blank (board s).n := by
    rw [← v];intro h i l
    have z := (g.peak.right_iff (Nat.zero_le _)).mp l
    exact z.2.not_ge (minG z.1)
  have k := last_blank ((code_n _).symm.trans (by rw [← v];rfl)) b
  have m0 : m = 0 := by
    have w := congrArg List.getLast? (o.symm.trans k)
    simpa using w
  have e : y.val.val.take (board s).n = s.val.val := congrArg Subtype.val
    (code_injective (show code (OmegaY.Expansion.Dynamics.take y.val (board s).n) = code s.val by
      rw [code_take];exact g.head))
  rw [r,e,m0]

theorem Room.less (g : Room s b) (u : GeneratedExpr) :
    rho u < rho s * ω ↔ u.val.val < s.val.val ++ [2] := by
  obtain ⟨y,a⟩ := g.weak
  rw [← a.rank,← a.raw];exact Ordinal.typein_lt_typein OmegaY.PTO.Before

end
end R5Global

import R5ExpPair

/-! 不试探分割位置。弱词读第 4 位以后的首个 2，普通局部指数读首个内空列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Global.Exponents
open R5Series
open R5Series.Figure (Data tierB)
open R5Global.Level (place unplace)
open R5Global.Power (Window liftY Can tag pullY)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5Translator (EqualRank)
open BTBMS (Forest)
variable {K : ℕ} {s t : GeneratedExpr} {p q : Data} {x y : Cut}

def marker {α : Type} [DecidableEq α] (a : α) (n : ℕ) (w : List α) :=
  n + ((w.drop n).takeWhile (fun b => decide (b ≠ a))).length

theorem mark {α : Type} [DecidableEq α] {a : α} {n : ℕ} {w v : List α}
    (u : n ≤ w.length) (h : a ∉ w.drop n) (e : v = [] ∨ ∃ z, v = a :: z) :
    marker a n (w ++ v) = w.length := by
  have k : ∀ b ∈ w.drop n, decide (b ≠ a) = true := by
    intro b m;exact decide_eq_true (fun t => h (t ▸ m))
  have g : (v.takeWhile (fun b => decide (b ≠ a))) = [] := by
    rcases e with rfl|⟨z,rfl⟩
    · rfl
    simp
  rw [marker,List.drop_append_of_le_length u,List.takeWhile_append_of_pos k,g,List.append_nil,
    List.length_drop];omega

theorem tail (b : Window K s.val.val) : s.val.val.drop 2 = [] ∨ ∃ z, s.val.val.drop 2 = 2 :: z := by
  obtain ⟨_,f⟩ := Power.span b
  cases e : s.val.val.drop 2 with
  | nil => exact .inl rfl
  | cons i t =>
    have u := (List.take_append_drop 2 s.val.val).symm
    rw [(Power.header f).2,e] at u
    have z := b.2.2
    rw [u] at z
    have q : i ≤ 2 := le_of_not_gt fun l => z.asymm (.cons (.cons (.rel l)))
    have j := b.1.2
    rw [u] at j
    have h : i ≠ 1 := fun r => j (by simp [r])
    obtain ⟨l,a,g⟩ := s.val.property.resolve_left b.1.1
    have k : i ∈ l := by rw [(List.cons.inj (a.symm.trans u)).2];simp
    have := g i k
    exact .inr ⟨t,by rw [show i = 2 by omega]⟩

def readY (w : List ℕ) :=
  let n := marker 2 3 w
  (pullY (w.take n),w.take 2 ++ w.drop n)

theorem readY_eq (a : Window K s.val.val) (b : Window K t.val.val) :
    readY (putY s.val.val t.val.val) = (s.val.val,t.val.val) := by
  obtain ⟨_,f⟩ := Power.span a
  obtain ⟨_,g⟩ := Power.span b
  have l : 3 ≤ (liftY s.val.val).length := by rw [liftY,(Power.header f).2];simp
  have z : 2 ≤ s.val.val.length := (Power.lengthY (show EqualRank s.val.val (R5WEquality.iso s).val.val from
    ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso s).symm⟩) a)
  have e : (liftY s.val.val).take 2 = t.val.val.take 2 := by
    rw [liftY,(Power.header f).2,(Power.header g).2];rfl
  unfold readY putY;dsimp only
  rw [mark l (Level.no_two a) (tail b),List.take_left,List.drop_left,Power.unY z,
    List.take_append_of_le_length (by omega : 2 ≤ (liftY s.val.val).length),e,List.take_append_drop]

theorem blank (x : Cut) : x.val.val.cols = [] ∨ ∃ z, x.val.val.cols = [] :: z := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ R x) with q|q
  · obtain ⟨s,rfl⟩ := R5WEquality.iso.surjective x
    have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
    have a : EqualRank s.val.val (R5WEquality.iso s).val.val := ⟨_,_,rfl,rfl,e⟩
    let t : GeneratedExpr := ⟨_,s.property.take 0⟩
    have same : s = t := (Ordinal.typein_inj OmegaY.PTO.Before).mp
      ((e.trans q.symm).trans (OmegaY.PTO.rho_empty (s:=t) rfl).symm)
    have f := (a.identify empty).mp (show s.val.val = [] from congrArg (fun u : GeneratedExpr => u.val.val) same)
    rw [f];exact .inl rfl
  obtain ⟨cs,e⟩ := Ordinary.front q
  rw [R5PointAnchor.code,R4Validity.columns] at e
  cases h : x.val.val.cols with
  | nil => exact .inl rfl
  | cons c l =>
    rw [h,List.map_cons] at e
    exact .inr ⟨_,by rw [(R4Validity.col_nil _).mp (List.cons.inj e).1]⟩

theorem cutB (h : Power.WindowB K x) (y : Cut) :
    marker ([] : BTBMS.Column) 1 (plus x.val.val y.val.val).cols = x.val.val.cols.length := by
  obtain ⟨⟨cs,b⟩,q⟩ := h.1
  rw [R5PointAnchor.code,R4Validity.columns] at b q
  have v := congrArg List.length b
  rw [List.length_map,List.length_cons] at v
  rw [plus,BTBMS.Tree.cols]
  apply mark (by omega)
  · intro e
    rw [List.drop_one] at e
    apply q
    rw [← List.map_tail]
    exact List.mem_map.mpr ⟨_,e,rfl⟩
  rcases blank y with c|⟨z,c⟩ <;>
    generalize y.val.val = f at c ⊢ <;> cases f with
  | node l =>
    simp only [BTBMS.Tree.cols] at c
    subst l
    simp [BTBMS.Scan.shift,BTBMS.Tree.map,BTBMS.Tree.cols,BTBMS.Scan.treeMapCols_eq_map,BTBMS.Scan.treeMapCol_eq_map]

def readB (f : Forest) : Forest × Forest :=
  let x := unplace f
  let j := marker ([] : BTBMS.Column) 1 x.cols
  (.node (x.cols.take j), place (tierB f) (suffix j x))

theorem splitY (a : EqualRank p.1 p.2) (b : EqualRank q.1 q.2) (l : Fits p.1 q.1) :
    readY (put p q).1 = (p.1,q.1) := by
  obtain ⟨s,x,e,_,_⟩ := a
  obtain ⟨t,y,f,_,_⟩ := b
  unfold put;dsimp only
  rw [← e,← f] at l ⊢
  exact readY_eq l.1 l.2.1

theorem splitB (a : EqualRank p.1 p.2) (b : EqualRank q.1 q.2) (l : Fits p.1 q.1) :
    readB (put p q).2 = (p.2,q.2) := by
  have z := sound a b l
  have k := (wide (p:=put p q) z.1 z.2.1).2.2.2.2
  have r := (wide (p:=q) b l.2.1).2.2.2.1
  have m : marker ([] : BTBMS.Column) 1 (plus p.2 (unplace q.2)).cols = p.2.cols.length := by
    obtain ⟨s,x,e,f,i⟩ := a
    obtain ⟨t,y,u,v,j⟩ := b
    rw [← e,← u] at l
    obtain ⟨o,_,_,d,_⟩ := Level.all ((Power.window_iff j).mp l.2.1)
    rw [← f,← v,d]
    exact cutB ((Power.window_iff i).mp l.1) o
  have head : BTBMS.Tree.node ((plus p.2 (unplace q.2)).cols.take p.2.cols.length) = p.2 := by
    rw [plus,BTBMS.Tree.cols,List.take_left];cases p.2;rfl
  unfold readB;dsimp only
  rw [k,put,putB];dsimp only
  rw [Level.recover,m,head,suffix_plus,← r]

end R5Global.Exponents

import R5ZFeeForestRename
/-! 对每棵有名树，首列和高段组成内头，余下为它的末低片。严格记录给出可逆的有序表示。 -/
set_option autoImplicit false
set_option maxHeartbeats 2650000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {u v m f q d r n i j x y k w z : ℕ} {g h : Addr} {a b : Side}
    {W U V : Word} {s t : Symbol}

def fence (x : ℕ) : Symbol := [entry x ground,entry x ground]

def high (s : Symbol) (U : Word) := U.takeWhile (fun a => decide (s < a))
def lowEnd (s : Symbol) (U : Word) := U.dropWhile (fun a => decide (s < a))

def splitAt (s : Symbol) (U : Word) : Lex (Word × Word) :=
  match U with
  | [] => toLex ([],[])
  | a::V => toLex (a::high s V,lowEnd s V)

theorem cut_high (s : Symbol) (U : Word) :
    high s U ++ lowEnd s U = U ∧ (∀ z ∈ high s U, s < z) ∧ Exit s (lowEnd s U) := by
  induction U with
  | nil => exact ⟨rfl,fun _ h => by contradiction,fun _ _ h => by contradiction⟩
  | cons z U ih =>
    by_cases h : s < z
    · simp only [high,lowEnd,List.takeWhile_cons,List.dropWhile_cons,decide_eq_true h,if_true]
      exact ⟨congrArg (List.cons z) ih.1,fun _ e => (List.mem_cons.mp e).elim (fun t => t.symm ▸ h)
        (ih.2.1 _),ih.2.2⟩
    simp only [high,lowEnd,List.takeWhile_cons,List.dropWhile_cons,decide_eq_false h,Bool.false_eq_true,if_false]
    exact ⟨rfl,fun _ y => by contradiction,fun _ _ e => (List.cons.inj e).1 ▸ le_of_not_gt h⟩

theorem split_strict (s : Symbol) : StrictMono (splitAt s) := by
  intro U V e
  cases U with
  | nil =>
    cases V with
    | nil => exact (lt_irrefl _ e).elim
    | cons => exact Prod.Lex.lt_iff.mpr (.inl (List.nil_lt_cons _ _))
  | cons a U =>
    cases V with
    | nil => exact ((List.nil_lt_cons _ _).not_gt e).elim
    | cons b V =>
      apply Prod.Lex.lt_iff.mpr
      rcases List.cons_lt_cons_iff.mp e with l|⟨rfl,e0⟩
      · exact .inl (.rel l)
      obtain ⟨eu,hu,xu⟩ := cut_high s U
      obtain ⟨ev,hv,xv⟩ := cut_high s V
      rw [← eu,← ev] at e0
      exact ((extract hu hv xu xv).mp e0).imp (fun t => List.Lex.cons t)
        (fun t => ⟨congrArg (List.cons _) t.1,t.2⟩)

def endpoint (A : Table) (i : ℕ) :=
  if p : ∃ j, RootRange A (records A i) i j then p.choose else i

theorem end_at (p : RootRange A (records A i) i j) : endpoint A i = j := by
  rw [endpoint,dif_pos (show ∃ v, RootRange A (records A i) i v from ⟨_,p⟩)]
  exact RootRange.unique (Classical.choose_spec _) p

def Atlas.read (σ : Atlas) (A : Table) (i : ℕ) : Lex (Word × Word) :=
  match records A i with
  | a::b::_ =>
    let k := (ofLex b).1
    splitAt (fence (σ.name k k+2)) (σ.tree A (ofLex a).1 i (endpoint A i) k)
  | _ => toLex ([],[])

def Atlas.data (σ : Atlas) (A : Table) : PiecesAt Word Word :=
  ⟨fun i => (ofLex (σ.read A i)).1,fun i => (ofLex (σ.read A i)).2⟩

def Atlas.parts (σ : Atlas) (A : Table) : Parts Word Word Word := (σ.data A).parts A

def Atlas.fill (σ : Atlas) (A : Table) := Forest.fill A (σ.parts A)

theorem Stem.read (p : Stem A u i j k) (σ : Atlas) :
    σ.read A i = splitAt (fence (σ.name k k+2)) (σ.tree A u i j k) := by
  obtain ⟨_,_,e⟩ := p.pair
  rw [Atlas.read,e,end_at p.block];rfl

theorem compare_tree (σ : Atlas) (l : Stem A u i j k) (r : Stem A v x y k)
    (fix : k < q ∨ d = 0) (fix' : k < f ∨ n = 0) (cut : q ≤ i ∨ d = 0) (cut' : f ≤ x ∨ n = 0)
    (p : push q d u = push f n v) (e : i+d = x+n) :
    σ.read A i < σ.read A x ↔ run A q d i j < run A f n x y := by
  have byName : k < push f n v := by have := r.before;unfold push;split <;> omega
  have pos := r.direct.1.left
  have root : push f n v < x+n := by unfold push;split <;> omega
  have s := rename_mono (restore_strict byName root)
  rw [l.read,r.read,(split_strict _).lt_iff_lt,Atlas.tree,Atlas.tree,Atlas.coding,Atlas.coding,
    ← rename_comp,← rename_comp,(rename_mono (σ.mono _)).lt_iff_lt,← l.expansion fix cut,
    ← r.expansion fix' cut',p,e,s.lt_iff_lt]

theorem Atlas.single (σ : Atlas) (t : Aligned A a b) : Single A (σ.parts A) a b := by
  intro i j x y k l h same ca cb r u cmp _
  have a0 := l.whole.nonempty.trans_le l.last
  have b0 := h.whole.nonempty.trans_le h.last
  have p := t.left.stem l.direct l.whole l.last r
  have z := t.right.stem h.direct h.whole h.last u
  have f := equal_shift t.left t.right l.direct a0 h.direct b0 t.positive t.positive' t.old t.same r u
    (leading l.whole.nonempty h.whole.nonempty cmp)
  have e := compare_tree σ p z f.1 f.2 ca cb t.same same
  have e' := compare_tree σ z p f.2 f.1 cb ca t.same.symm same.symm
  change Keeps _ _ (σ.read A i) (σ.read A x)
  rcases cmp.lt_or_eq with k|k
  · exact .inl (e.mpr k)
  exact .inr ⟨le_antisymm (le_of_not_gt (fun h => k.not_gt (e'.mp h)))
    (le_of_not_gt (fun h => k.not_lt (e.mp h))),k⟩

theorem Atlas.input (σ : Atlas) (q d : ℕ) (c : Returns A) (s : Anchors A) (o : A.Ordered)
    (e : Inactive A) : Input A q d (σ.parts A) :=
  ⟨c,e,fun ⦃_ _⦄ h => σ.single (h.aligned c e s o),fun ⦃_ _⦄ h => tail_order c s o e (σ.data A) h⟩

theorem Atlas.review (σ : Atlas) (c : Returns A) (s : Anchors A) (o : A.Ordered)
    (e : Inactive A) (q0 : 2 ≤ q) (w : Short A q d j) : BodyReview A q d j (σ.fill A) :=
  (σ.input q d c s o e).review s o q0 w
end
end R5Z.Fee.Pieces.Forest

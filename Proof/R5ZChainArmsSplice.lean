import R5ZChainArmsSearch

/-! 同一原生改写同时保留供体和工作列的全部低价要求。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open TBMS.Native TBMSY.BTBMS.NER WordPrice LetterBridge WeakE.Cover WeakE.Cover.Search
open LetterHeight (Row letters physical survivors move)
open WeakE (Segment)
open R4Splice (seam)
variable {X Y : Segment} {i j x c p y n k : ℕ} {s P Q : Row} {w β δ : List Letter} {b : Expr}

def raisePrice (x c k : ℕ) (w : List Letter) := w.map (move c (k*(x-c)))

structure Response (X Y : Segment) (x c n : ℕ) (δ : List Letter) : Prop where
  path : Relation.TransGen Raw.Step Y.val X.val
  left : c < x
  shape : Shape Y
  size : Y.val.columns.length = x+n*(x-c)
  keep : ∀ i, i < x → Y.val.columns[i]? = X.val.columns[i]?
  body : ∀ {k i j w}, k < n → c < i → i < x → Head X i j w →
    Head Y (slide x c (k+1) i) (slide x c (k+1) j) (raisePrice x c (k+1) w)
  root : ∀ {k j w}, k < n → Head X c j w → Head Y (x+k*(x-c)) j w ∨
    Head Y (x+k*(x-c)) (slide x c k c) w
  low : ∀ {k p w}, k < n → w ≠ [] → w ≤ δ → Route X w x p →
    ∃ j, j < x ∧ Head Y (x+k*(x-c)) (slide x c k j) (raisePrice x c k w) ∧ Tail X w j p

theorem respond (f : Budget x δ β) (sh : Shape X) (len : X.val.columns.length = x+1)
    (path : Route X β x c) (hn : 0 < n) : ∃ Y, Response X Y x c n δ := by
  obtain ⟨b,Q,base,t⟩ := prepare f sh len path
  obtain ⟨last,orig⟩ := R4Splice.snoc_of_keep len base.size base.keep
  obtain ⟨past,body,s,rs,donor,decomp,pos,gap⟩ := R4Splice.split_base sh orig base.size t.earlier
  have span : c + (x-c) = x := by have := t.earlier;omega
  let out := Expr.ofColumns (b.columns ++ R4Splice.copies c (x-c) Q (survivors s Q) body 0 n)
  have run : Raw.fs (R4Splice.bare b x c Q) n = some out := by
    have eq := LetterHeight.fs_blocks past body decomp pos gap rs.good (q:=Q) (by rw [span];exact t.read.good) n
    rw [span] at eq;exact eq
  have nul : R4Splice.Preserves 0 X x c [] Q := by
    intro p q _ _ h;exact (List.not_lt_nil _ h).elim
  obtain ⟨_,e,drop,cert⟩ := R4Splice.ordinary_cut sh orig base.size t.earlier hn t.read t.last nul
  obtain rfl := Option.some.inj (e.symm.trans run)
  have step : Raw.Step out (R4Splice.bare b x c Q) := ⟨by simp [R4Splice.bare],n,run⟩
  have reach : Relation.TransGen Raw.Step out X.val := Relation.TransGen.head' step t.path
  have lt : ExprLt out X.val := _root_.trans drop (R4Splice.bare_lt_of_safe t.safe c)
  have bound : ExprLt out WeakE.E := X.property.2.elim (fun l => _root_.trans lt l) (fun e => e ▸ lt)
  obtain ⟨d,h⟩ := X.property.1
  let Y : Segment := ⟨out,⟨d,reach.to_reflTransGen.trans h⟩,.inl bound⟩
  have r := cert Y rfl
  have inside := (R4Splice.fs_geometry past decomp pos gap t.earlier (rs.read _ (List.prefix_refl _))
    (t.read.read _ (List.prefix_refl _)) run).2.2
  have atSeam {k} (u : k < n) : Y.val.columns[x+k*(x-c)]? =
      some (physical (x+k*(x-c)) (seam c (k*(x-c)) s Q)) :=
    R4Splice.seam_get base.size span gap u (TBMSY.Band.list_columns _)
  refine ⟨Y,reach,t.earlier,r.shape,r.size,r.keep,?_,?_,?_⟩
  · intro k i j w l g m v
    apply head_raise _ _ g _ v
    rw [← base.keep _ m];exact inside k l i g m
  · intro k j w l v
    have k' := R4Splice.seam_readable t.earlier rs t.read t.ne (k*(x-c))
    rw [head_iff k' (atSeam l),head_iff k' (atSeam l)]
    exact R4Splice.donor_or_shell rs.good t.last ((head_iff rs donor).mp v) _
  intro k p w l ne le u
  obtain ⟨j,hj,tail⟩ := t.kept ne le u
  refine ⟨j,?_,?_,tail⟩
  · obtain ⟨v,a,pre,_⟩ := hj
    exact t.read.parent (j,a) (pre.subset (by simp))
  rw [head_iff (R4Splice.seam_readable t.earlier rs t.read t.ne _) (atSeam l)]
  exact R4Splice.shell_qualifies hj s c _
end R5ZChainArms

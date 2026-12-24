import R5WReselectSendStandard
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5WReselectSend
open OneY.PairPTO.ACA R5WCode R5WInternal R5WBlocks R5WBranches R5WHistory R5WPool
open R5WChanges (query_pr count_pr child_pr whole_pr suffix)
open R5WMixedRows (terminal)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {a b c d e f g h i j k : Raw.Func}

theorem bill_pr (s : Raw.PR a) (w : Raw.PR b) (t : Raw.PR c) (u : Raw.PR d)
    (v : Raw.PR e) (r : Raw.PR f) (l : Raw.PR g) :
    Raw.PRPred (fun A z => Bill A D (a A z) (b A z) (c A z) (d A z) (e A z) (f A z) (g A z)) := by
  have price := (l.lt (len_pr (get_pr s u))).imp (R5WLinkPrices.law_pr D s t v u l)
  have col := get_pr s t
  have path := query_pr s t v
  have ans := answer_pr col v.succ (respond_pr.comp (path.pair u))
  have y := whole_pr w u ((show Raw.PR suffix from compute_pr _ _).comp
    ((get_pr w u).pair (count_pr s t v u)))
  have test := call_pr _ D.compare.bounded (child_pr s t v) (move_pr u.succ (diff_pr.comp (t.pair u)) y).left
  exact price.and ((parent_pr col v r).imp ((reaches_pr path r u).imp (ans.imp test)))

theorem test_pr (x : Raw.PR a) (s : Raw.PR b) (w : Raw.PR c) (v : Raw.PR d) (n : Raw.PR e)
    (p : Raw.PR f) (u : Raw.PR g) (y : Raw.PR h) (t : Raw.PR i) (r : Raw.PR j) (l : Raw.PR k) :
    Raw.PRPred (fun A z => Test A D (a A z) (b A z) (c A z) (d A z) (e A z) (f A z) (g A z)
      (h A z) (i A z) (j A z) (k A z)) := by
  have hi := levels_pr.comp (v.pair n)
  have lo := levels_pr.comp (v.pair p)
  have top := (v.pair n).lookup.left
  have low := (v.pair p).lookup
  have addr := add_pr hi u
  have price := bill_pr D s w addr (add_pr lo y) t r l
  have pos := ((p.eq n).and (y.lt u)).or ((p.lt n).and (low.right.left.lt y).neg)
  have last := pos.imp ((u.lt (len_pr top)).imp ((t.lt (len_pr (get_pr s addr))).imp price))
  have older := (R5WRender.listed_pr x lo w).imp ((attached_pr w lo low.left w).imp last)
  have later := (R5WRender.listed_pr x hi s).imp ((attached_pr s hi top s).imp older)
  refine ((walk_pr x v n).imp ((R5WCrossStep.follows_pr s v n).imp later)).of_iff ?_
  intro M _ _ Y A z
  simp only [Test,not_lt];rfl

def Scan (x z : N) := Test R D x (R.left (R.left (R.left z))) (R.right (R.left (R.left z)))
  (R.left (R.right (R.left z))) (R.right (R.right (R.left z)))
  (R.left (R.left (R.right z))) (R.right (R.left (R.right z)))
  (R.left (R.left (R.right (R.right z)))) (R.right (R.left (R.right (R.right z))))
  (R.left (R.right (R.right (R.right z)))) (R.right (R.right (R.right (R.right z))))

def Check (u : N) := ∀ h < R.S u, terminal R m h ≠ R.zero → ∀ z < R.S u, Scan R D (terminal R m h) z

theorem check_pr : Raw.PRPred (fun A z => Check A D z) := by
  have x := Raw.PR.id.left
  have z := Raw.PR.id.right
  have t := ((frame_pr m).comp (z.pair (time_pr.comp z))).right
  have test := test_pr D (t.comp x) z.left.left.left z.left.left.right z.left.right.left z.left.right.right
    z.right.left.left z.right.left.right z.right.right.left.left z.right.right.left.right
    z.right.right.right.left z.right.right.right.right
  refine ((((t.eq Raw.PR.zero).neg.imp (test.allBound x.succ)).allBound Raw.PR.id.succ)).of_iff ?_
  intro M _ _ Y A u
  simp only [Check,Scan,terminal,atTime,A.left_pair,A.right_pair]

def check : Extra m where
  check A := Check A D
  pr := check_pr D
  std := by
    intro u _ h _ ne z _
    obtain ⟨E,e,std⟩ := R5WCrossOpen.source_std ne
    rw [e];exact test_std D std
end
end R5WReselectSend

import R5WRenderShift
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WRender
open R5WInternal R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open R5WKeys (column expr Token Tape spool spool_cells traverse traverse_eq tape)
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {m : ℕ} (D : Decoder m) {f g h a b : Raw.Func}
open R5WHistory R5WPool R5WBranches R5WFreeze
open R5WChanges (whole whole_pr suffix)
open R5WKeys (has sheet)
open R5WMixedRows (terminal)
variable {s t k r : Raw.Func}

abbrev entire (s i k : N) := whole R s i (suffix R (R.pair (get R s i) k))

def Layout (z k j a : N) :=
  let c := get R a R.zero
  R.zero < len R a ∧ (j < len R c ↔ add R k j < len R (row R z)) ∧
  (j < len R c → get R c j = get R (row R z) (add R k j)) ∧
  (R.zero < j → (j < len R a ↔ present R (loc R z) j) ∧
    (j < len R a → column R (get R a j) = sheet R z j))

def Covered (s i a : N) := ∀ j < len R (expr R a), let w := get R (expr R a) j
  R.left w = R.S R.one → ∃ p < R.right w, R.right w = R.S p ∧ (p < i → Prior R s i i p)

def Witness (m : ℕ) (h s z : N) :=
  let u := terminal R m h
  u ≠ R.zero ∧ Listed R u (base R z) s ∧ Attached R s (base R z) (word R z) s ∧ col R z < len R (word R z)

def InspectAt (m : ℕ) (h s z k j : N) := Witness R m h s z →
  let t := phys R z
  let a := entire R s t k
  Layout R z k j a ∧ ((R.zero < k ∨ R.right (get R (row R z) R.zero) ≠ R.zero) → Covered R s t a)

theorem loc_num (p : Raw.PR f) : Raw.PR (fun A z => phys A (f A z)) :=
  add_pr (loc_pr.comp p).left.right (loc_pr.comp p).right

theorem layout_pr (u : Raw.PR f) (v : Raw.PR k) (l : Raw.PR g) (p : Raw.PR a) :
    Raw.PRPred (fun A z => Layout A (f A z) (k A z) (g A z) (a A z)) := by
  have x := loc_pr.comp u
  have y := get_pr x.left.left x.right
  have c := get_pr p Raw.PR.zero
  have i := add_pr v l
  have e := l.lt (len_pr c)
  have q := l.lt (len_pr p)
  exact (Raw.PR.zero.lt (len_pr p)).and ((e.iff (i.lt (len_pr y))).and
    ((e.imp ((get_pr c l).eq (get_pr y i))).and ((Raw.PR.zero.lt l).imp ((q.iff (present_pr x l)).and
       (q.imp ((col_pr.comp (get_pr p l)).eq (R5WKeys.sheet_pr u l)))))))

theorem covered_pr (u : Raw.PR s) (v : Raw.PR t) (p : Raw.PR a) :
    Raw.PRPred (fun A z => Covered A (s A z) (t A z) (a A z)) := by
  have i := Raw.PR.id.left
  have j := Raw.PR.id.right
  have w := get_pr ((word_pr.comp p).comp i) j
  have t := v.comp i.left
  have a := ((w.right.comp i).eq j.succ).and ((j.lt t).imp (prior_pr (u.comp i.left) t t j))
  refine (((w.left.eq Raw.PR.zero.succ.succ).imp (a.exBound w.right)).allBound
    (len_pr (word_pr.comp p))).of_iff ?_
  intro M _ _ V B n
  simp only [Covered,B.left_pair,B.right_pair,RawModel.one]

theorem listed_pr (u : Raw.PR f) (v : Raw.PR g) (p : Raw.PR s) :
    Raw.PRPred (fun A z => Listed A (f A z) (g A z) (s A z)) := by
  have a := index_pr.comp u
  have i := Raw.PR.id.left
  refine (((get_pr (a.comp i) Raw.PR.id.right).eq ((v.pair p).comp i)).exBound (len_pr a)).of_iff ?_
  intro M _ _ V B n
  simp only [Listed,B.left_pair,B.right_pair]

theorem inspect_pr (m : ℕ) (p : Raw.PR h) (q : Raw.PR s) (u : Raw.PR f) (v : Raw.PR k) (l : Raw.PR g) :
    Raw.PRPred (fun A z => InspectAt A m (h A z) (s A z) (f A z) (k A z) (g A z)) := by
  have x := loc_pr.comp u
  have o := ((frame_pr m).comp (p.pair (time_pr.comp p))).right
  have w := (o.eq Raw.PR.zero).neg.and ((listed_pr o x.left.right q).and
    ((attached_pr q x.left.right x.left.left q).and (x.right.lt (len_pr x.left.left))))
  have t := loc_num u
  have a := whole_pr q t ((show Raw.PR suffix from compute_pr _ _).comp ((get_pr q t).pair v))
  have e := (get_pr (get_pr x.left.left x.right) Raw.PR.zero).right.eq Raw.PR.zero
  exact w.imp ((layout_pr u v l a).and (((Raw.PR.zero.lt v).or e.neg).imp (covered_pr q t a)))

def scan (m : ℕ) (u : N) := ∀ z ≤ u, InspectAt R m (R.left z) (R.left (R.right z))
  (R.left (R.right (R.right z))) (R.left (R.right (R.right (R.right z)))) (R.right (R.right (R.right (R.right z))))

theorem scan_pr (m : ℕ) : Raw.PRPred (fun A u => scan A m u) := by
  have z := Raw.PR.id.right
  refine ((inspect_pr m z.left z.right.left z.right.right.left z.right.right.right.left
    z.right.right.right.right).allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ V B n
  simp only [scan,B.right_pair,B.s,B.M.lt_next_iff]
end
end R5WRender

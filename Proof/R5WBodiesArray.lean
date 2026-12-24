import R5WBodiesSlices
import R5WBlocksRows

/-! Actual internal arrays. One scan starts immediately after the mother,
compares stored first parents with its number and reads the next boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5WBodies.Array
open R5WInternal R5WCode OneY.PairPTO.ACA R5WBlocks
noncomputable section
variable {N B : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)

/-- The input is ((word, start), (width, stored parent)). -/
def code (x lo n p : N) := R.pair (R.pair x lo) (R.pair n p)
def width : Raw.Func := fun T z => T.left (T.right z)
def owner (z : N) := R.right (R.right z)
def rawCol (z i : N) := get R (R.left (R.left z)) (add R (R.right (R.left z)) i)
def head (z i : N) := R.left (get R (rawCol R z i) R.zero)

def sons : Scan where
  hit T u := head T (T.left u) (T.right u) = owner T (T.left u)
  test := (get_pr (get_pr Raw.PR.id.left.left.left (add_pr Raw.PR.id.left.left.right
    Raw.PR.id.right)) Raw.PR.zero).left.eq Raw.PR.id.left.right.right

theorem sees (z i : N) : sons.sees R z i ↔ head R z i = owner R z := by
  simp only [Scan.sees,sons,R.left_pair,R.right_pair]

def body (z : N) (read : N → B) : Row N B :=
  ⟨sons.size R width z,width R z,sons.pos R width z,fun i => sons.pos R width z (R.S i),
    fun i => read (rawCol R z i)⟩

theorem partition (z : N) (read : N → B) (level : B → N)
    (first : R.zero < width R z → head R z R.zero = owner R z)
    (label : ∀ i, i < width R z → (level (read (rawCol R z i)) = R.zero ↔ head R z i = owner R z)) :
    Layout R.zero R.S level (body R z read) := by
  let p := sons.pos R width z
  let n := sons.size R width z
  have s (i) (l : i < n) := sons.pos_spec R width (x := z) l
  have outside (i) (l : n ≤ i) : p i = width R z := by
    rw [show p i = sons.pos R width z i from rfl,Scan.pos,dif_neg l.not_gt]
  have active (i) (l : i < n) (k) (t : k < width R z) (e : sons.sees R z k)
      (lt : p i < k) : p (R.S i) ≤ k := by
    have a := sons.strict R (s i l).2.1 lt
    rw [(s i l).2.2] at a
    have b : R.S i ≤ sons.count R z k := (next R).mpr a
    have c := s _ (b.trans_lt (sons.strict R e t))
    exact le_of_not_gt fun u => (sons.strict R e u).not_ge (c.2.2.trans_le b)
  have step (i) (l : i < n) : p i < p (R.S i) ∧ p (R.S i) ≤ width R z := by
    rcases lt_or_ge (R.S i) n with b|b
    · have a := s _ b
      refine ⟨lt_of_not_ge fun t => ?_,a.1.le⟩
      have c := sons.mono R z t
      rw [a.2.2,(s i l).2.2] at c
      exact lt_irrefl _ ((next R).mp c)
    rw [outside _ b]; exact ⟨(s i l).1,le_rfl⟩
  refine ⟨?_,fun _ => rfl,outside n le_rfl,step,?_,?_⟩
  · rcases (zero_le R (width R z)).eq_or_lt with e|l
    · have a : n = R.zero := by rw [show n = sons.count R z (width R z) from rfl,← e,sons.init R]
      exact (outside _ a.le).trans e.symm
    have c := sons.invert R width l ((sees R z _).mpr (first l))
    rw [sons.init R] at c; exact c
  · intro i l; exact (label _ (s i l).1).mpr ((sees R z _).mp (s i l).2.1)
  intro i l k lo hi
  have t := hi.trans_le (step i l).2
  exact (zero_le R _).lt_of_ne (fun e => hi.not_ge (active i l k t
    ((sees R z _).mpr ((label k t).mp e.symm)) lo))

/-- In a nonempty actual body, the first nonempty column is forced to
start at the mother by the bound on every stored parent. -/
theorem start {m : Nat} {x b lo w : N} {p : N → N → Prop}
    (bounds : ∀ i, i < len R x → ∀ j, j < len R (get R x i) →
      ValidSlot R m p (add R b i) (get R (get R x i) j))
    (inside : lo < len R x) (nonempty : R.zero < len R (get R x lo))
    (low : add R b lo ≤ R.left (get R (get R x lo) R.zero)) :
    head R (code R x lo w (add R b lo)) R.zero = owner R (code R x lo w (add R b lo)) := by
  simp only [head,code,owner,rawCol,R.left_pair,R.right_pair,add,Second.PA.Arithmetic.add_zero]
  exact le_antisymm (bounds _ inside _ nonempty).2.1 low

open OmegaY.PTO.Gap Thin Reduct Second Formula Function R5WRead
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (M : RawModel (Tests V))

theorem oldStop (names : BareRun.Named H) (z : Num V) (read : Num V → B) :
    NumGraph V (body M z read).stop := by
  obtain ⟨G⟩ := Scan.grid sons width M names Raw.PR.id.right.left
  let n := sons.size M width z
  let o := OldInduction.old H
  let f := BareRun.formula
  let q := bounded 10 6 (.and ((f Raw.succIndex).form 6 0 10) (Graph.either
    (bounded 11 6 (.and (Graph.entry 7 10 11) ((f Raw.sndIndex).form 6 11 5)))
    (.and (.neg (bel 10 8)) (.eq 5 9))))
  have m : Matrix false q := .bd _ _ (by decide) (.both ((f _).small ..) (.neg (.both
    (.neg (.bd _ _ (by decide) (.both (Pure.entry_matrix ..) ((f _).small ..))))
    (.neg (.both (.neg (.mem _ _)) (.eq _ _))))))
  have fr (i) (h : q.free false i) : i = 0 ∨ i = 5 ∨ 6 ≤ i := by
    have a := (f Raw.succIndex).slots 6 0 10 i
    have b := (f Raw.sndIndex).slots 6 11 5 i
    have c := Pure.entry_slots 7 10 11 i
    simp only [q,Graph.either,Formula.imp,bounded,bel,free] at h
    grind
  let σ := update (update (update (fun _ => NatPlus.wObj H) 7 (G.row z)) 8 (o n)) 9 (o (width M z))
  refine RowMatrix.unary H _ q m fr σ (by simp [σ]) ?_
  intro i y
  have l : Mem (part V) (o (M.S i)) (o n) ↔ M.S i < n := by
    rw [← congrFun (congrFun M.less (M.S i)) n]; exact (num_lt names _ _).symm
  simp (disch := decide) only [q,σ,Real,bounded,bel,Graph.either_real,Graph.entry_real,
    (f Raw.succIndex).read,(f Raw.sndIndex).read,update_self,update_of_ne]
  constructor
  · rintro ⟨u,mu,e,alt⟩
    obtain ⟨k,rfl⟩ := NatPlus.numbers H _ mu
    obtain rfl := (M.succ_graph _ _).mp ((names.ok _ _ _).mp e)
    rcases alt with ⟨t,mt,w,b⟩|⟨no,eq⟩
    · obtain ⟨_,rfl⟩ := (G.exactAt z _ _).mp w
      have v := (M.snd_graph _ _).mp ((names.ok _ _ _).mp b)
      rw [Scan.record,M.right_pair] at v
      exact v
    · change y = sons.pos M width z (M.S i)
      rw [Scan.pos,dif_neg (mt l.mpr no)]
      exact OldInduction.old_inj H eq
  intro yy
  change y = sons.pos M width z (M.S i) at yy
  refine ⟨_,NatPlus.mem H (M.S i),(names.ok _ i _).mpr ((M.succ_graph _ _).mpr rfl),?_⟩
  rcases lt_or_ge (M.S i) n with a|a
  · refine .inl ⟨_,NatPlus.mem H _,(G.exactAt z _ _).mpr ⟨a,rfl⟩,?_⟩
    apply (names.ok _ _ _).mpr
    rw [M.snd_graph,Scan.record,M.right_pair]; exact yy
  rw [Scan.pos,dif_neg a.not_gt] at yy
  exact .inr ⟨mt l.mp a.not_gt,congrArg o yy⟩

/-- Parent numbers are in the native convention. Empty columns are
placed before every nonempty column, even outside the used intervals. -/
def level (p c : N) :=
  if len R c = R.zero ∨ R.left (get R c R.zero) ≤ p then R.zero else R.S R.zero

variable {m : Nat} (D : Decoder m)

theorem col_mono (p a b : N) (e : R5WInternal.First R (EntryLT R D) a b) :
    level R p a ≤ level R p b := by
  unfold level
  split
  · exact zero_le R _
  rename_i no
  split
  · rename_i right
    obtain ⟨i,hi,s,d⟩ := e
    have large := lt_of_not_ge (fun h => no (.inr h))
    have lo := right.resolve_left (((zero_le R _).trans_lt hi).ne')
    rcases (zero_le R i).eq_or_lt with rfl|l
    · obtain ⟨_,step⟩ := d.resolve_left (fun u => no (.inl u.symm))
      exact (large.not_ge ((step.elim LT.lt.le (fun t => t.1.le)).trans lo)).elim
    exact (large.not_ge (by rw [s _ l]; exact lo)).elim
  exact le_rfl

structure Window (z : N) : Prop where
  first : R.zero < width R z → head R z R.zero = owner R z
  inner : ∀ i, i < width R z → R.zero < len R (rawCol R z i) ∧ owner R z ≤ head R z i

theorem layout {z p : N} (h : Window R z) (e : owner R z = p) :
    Layout R.zero R.S (level R p) (body R z id) := by
  subst p
  apply partition R _ _ _ h.first
  intro i l
  obtain ⟨v,u⟩ := h.inner i l
  change owner R z ≤ R.left (get R (rawCol R z i) R.zero) at u
  simp [level,v.ne',head,le_iff_eq_or_lt,u.not_gt,((lt_next R).mpr (le_refl R.zero)).ne']

/-- Internally computed whole-column first difference inside two bodies.
The common owner can also be a common rebase. No order on column codes
and no external induction on the model's numbers are needed. -/
theorem first (names : BareRun.Named H) {x y : Num V}
    (vx : Window M x) (vy : Window M y) (same : owner M x = owner M y)
    (d : DiffBy (R5WInternal.First M (EntryLT M D)) (body M x id) (body M y id)) :
    let X := body M x id
    let Y := body M y id
    ∃ i, i < Y.count ∧ (∀ j, j < i → j < Y.count ∧ j < X.count ∧
      X.start j = Y.start j ∧ Match X Y j) ∧
      (i < X.count → X.start i = Y.start i ∧ BeforeBy (R5WInternal.First M (EntryLT M D)) X Y i) := by
  refine divideBy _ (zero_le M) M.cases_num (fun _ _ => lt_next M) (col_mono M D _)
    (layout M vx same) (layout M vy rfl) ?_ d
  intro k
  have order (i j : Num V) : (letI := numOrder H; i < j) ↔ i < j :=
    (num_lt names i j).symm.trans (by rw [M.less])
  have e := leastStop H (x := body M x id) (y := body M y id)
    (oldStop M names x id) (oldStop M names y id) k
  have le (i j : Num V) : (letI := numOrder H; i ≤ j) ↔ i ≤ j := by
    have l : (letI := numOrder H; i ≤ j ↔ ¬j < i) := (@not_lt _ (numOrder H) j i).symm
    exact l.trans ((not_congr (order _ _)).trans not_lt)
  simp only [le,order] at e
  exact e

theorem zeroAdd (i : N) : add R R.zero i = i := by
  refine induction_num R ((add_fn R (R.M.K R.zero) R.M.idFn).eq R.M.idFn)
    ((PA.numbers R.toRaw).add_zero R.zero) ?_ i
  intro k e
  exact ((PA.numbers R.toRaw).add_step _ k).trans (congrArg R.S e)

def height (r x : N) := code R x R.zero (len R x) (R.S r)

theorem column (r x i : N) : rawCol R (height R r x) i = get R x i := by
  simp only [height,code,rawCol,R.left_pair,R.right_pair,zeroAdd]

theorem height_window {r x : N} {p : N → N → Prop} (inner : Inner R r x)
    (bounds : ∀ i, i < len R x → ∀ j, j < len R (get R x i) →
      ValidSlot R m p (add R (R.S r) i) (get R (get R x i) j)) :
    Window R (height R r x) := by
  have len' : width R (height R r x) = len R x := by simp only [height,code,width,R.left_pair,R.right_pair]
  have eq : owner R (height R r x) = R.S r := by simp only [height,code,owner,R.right_pair]
  have low i (l : i < len R x) := (next R).mpr (inner i l).2
  constructor
  · rw [len',head,column,eq]
    intro l
    have b := (bounds _ l _ (inner _ l).1).2.1
    rw [add,PA.Arithmetic.add_zero] at b
    exact le_antisymm b (low _ l)
  intro i l
  rw [len'] at l
  rw [head,column,eq]
  exact ⟨(inner _ l).1,low _ l⟩

/-- Every complete height in every visited column of an internal physical
word supplies its own interval, without external structural recursion. -/
theorem heights {x : N} (t : Physical R m x) :
    ∃ p : N → N → Prop, Geo.Bin R.M p ∧ p R.zero x ∧ ∀ b y, p b y → y ≤ x ∧
      ∀ i, i < len R y → ∀ j, j < len R (get R y i) →
        let r := add R b i
        let u := R.right (get R (get R y i) j)
        p (R.S r) u ∧ Window R (height R r u) := by
  obtain ⟨_,p,bp,here,law⟩ := t
  refine ⟨p,bp,here,fun b y py => ⟨(law _ _ py).2.1,?_⟩⟩
  intro i hi j hj
  obtain ⟨_,_,inner,_,_,sub⟩ := ((law _ _ py).2.2.2 i hi j hj).1
  exact ⟨sub,height_window R (m := m) (p := p) inner fun _ l _ k =>
    ((law _ _ sub).2.2.2 _ l _ k).1⟩

theorem of_earlier {x y u r : N} (core : Core R D u) (lx : x ≤ u) (ly : y ≤ u)
    (l : Earlier R x y) : DiffBy (R5WInternal.First R (EntryLT R D))
      (body R (height R r x) id) (body R (height R r y) id) := by
  have e := ((core x lx).2 y ly).mp ((meaning R D core lx ly).mpr l)
  have w (t) : width R (height R r t) = len R t := by simp only [width,height,code,R.left_pair,R.right_pair]
  simp only [DiffBy,body,w,column,id_eq]; exact e
end
end R5WBodies.Array

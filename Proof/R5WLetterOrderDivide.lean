import R5WLetterOrderRow
/-! 内部扫描对任意深度的附高分块。数码检查的输入只有母址、附高位、列路径、起点和换名表。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5WLetterOrder.Divide
open R5WCode R5WInternal R5WPool R5WRebase R5WLetterRows OneY.PairPTO.ACA
open R5WHistory (Parent Extra parent_pr)
open R5WBranches (word base col head)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f g a b c : Raw.Func} {x y i j : N}

abbrev src (x : N) := parent R (R.left x)
abbrev slot (x : N) := R.right (R.left (R.left x))
abbrev size (x : N) := count R (R.left x)
abbrev off (x : N) := start R (R.left x)
abbrev cols (x : N) := content R (R.left x)
abbrev root (x j : N) := pack R (address R (R.left x) j) (phys R (src R x)) (R.right x)
abbrev numAt (x i : N) := pos R (R.left x) i
abbrev addressAt (x i : N) := root R x (numAt R x i)
abbrev palette (x B : N) := R.pair (R.right x) (R.pair B (phys R (src R x)))
def shade (x B : N) := R.right (get R (norm R (R.pair (palette R x B) (R5WFreeze.row R (src R x)))) (slot R x))
def LT (_R : RawModel W) (D : Decoder m) (x y : N) := W (indexOf D.compare.program) x y

def Begin (x : N) := off R x ≤ len R (cols R x) ∧
  (∀ k < off R x, get R (cols R x) k = dbl R (phys R (src R x))) ∧
  (off R x < len R (cols R x) → Parent R (get R (cols R x) (off R x)) R.zero (phys R (src R x))) ∧
  ∀ k < len R (cols R x), loc R (address R (R.left x) k) = site R (cols R x) (R.S (phys R (src R x))) k

def Valid (m : Nat) (u x : N) := Realized R m u (src R x) ∧ slot R x < len R (R5WFreeze.row R (src R x))

def Cell (x i k : N) := R5WLetterRows.scan.sees R (R.left x) k ∧ R5WLetterRows.scan.count R (R.left x) k = i

def Less (x y B i : N) := ∃ k < width R (R.left x), Cell R x i k ∧
  ∃ l < width R (R.left y), Cell R y i l ∧ priced R D (root R x k) (root R y l) B

theorem less_iff (B : N) (hi : i < size R x) (hj : i < size R y) :
    Less R D x y B i ↔ priced R D (addressAt R x i) (addressAt R y i) B := by
  obtain ⟨a,b,c⟩ := R5WLetterRows.scan.pos_spec R width hi
  obtain ⟨d,e,f⟩ := R5WLetterRows.scan.pos_spec R width hj
  refine ⟨?_,fun w => ⟨_,a,⟨b,c⟩,_,d,⟨e,f⟩,w⟩⟩
  rintro ⟨k,_,⟨p,q⟩,l,_,⟨r,s⟩,w⟩
  rw [addressAt,addressAt,numAt,numAt,pos,pos,R5WLetterRows.scan.unique R b p (c.trans q.symm),
    R5WLetterRows.scan.unique R e r (f.trans s.symm)]
  exact w

def Split (x y B : N) := Begin R x → Begin R y → off R x = off R y →
  Cap R (src R x) (R.right x) B → Cap R (src R y) (R.right y) B →
  LT R D (shade R x B) (shade R y B) →
  ∃ i < size R y, (∀ j < i, j < size R x ∧ ¬Less R D x y B j ∧ ¬Less R D y x B j) ∧
    (i < size R x → Less R D x y B i)

def Check (u : N) := ∀ B < R.S u, ∀ x < R.S u, Valid R m u x →
  ∀ y < R.S u, Valid R m u y → Prints R (R.right x) B (phys R (src R x)) (R5WKeys.expr R (cols R x))
    (R5WKeys.expr R (shade R x B)) ∧ Split R D x y B

theorem root_pr (u : Raw.PR a) (k : Raw.PR b) : Raw.PR (fun A z => root A (a A z) (b A z)) := by
  have w := (address_pr.comp (u.left.pair k)).pair ((phys_pr u.left.left.left).pair u.right)
  convert w using 1
  funext M _ _ Y B z;simp only [root,pack,src,parent,B.left_pair,B.right_pair]

theorem cell_pr (u : Raw.PR a) (v : Raw.PR b) (k : Raw.PR c) :
    Raw.PRPred (fun A z => Cell A (a A z) (b A z) (c A z)) :=
  (R5WLetterRows.scan.test.pre (u.left.pair k)).and ((R5WLetterRows.scan.count_pr.comp (u.left.pair k)).eq v)

theorem size_pr (u : Raw.PR a) : Raw.PR (fun A z => size A (a A z)) :=
  R5WLetterRows.scan.count_pr.comp (u.left.pair (width_pr.comp u.left))

theorem less_pr (u : Raw.PR a) (v : Raw.PR b) (w : Raw.PR c) (i : Raw.PR f) :
    Raw.PRPred (fun A z => Less A D (a A z) (b A z) (c A z) (f A z)) := by
  have p := Raw.PR.id.left
  have q := Raw.PR.id.right
  have x := root_pr (u.comp p.left) p.right
  have y := root_pr (v.comp p.left) q
  have d := mixed_pr D (loc_pr.comp x.left) x.right.right (loc_pr.comp y.left) y.right.right (w.comp p.left).succ
  have s := ((cell_pr (v.comp p.left) (i.comp p.left) q).and d).exBound (width_pr.comp (v.comp p).left)
  refine (((cell_pr (u.comp p) (i.comp p) q).and s).exBound (width_pr.comp u.left)).of_iff ?_
  intro M _ _ Y A z
  simp only [Less,priced,atSite,place,tab,A.left_pair,A.right_pair]

theorem begin_pr (u : Raw.PR a) : Raw.PRPred (fun A z => Begin A (a A z)) := by
  have p := Raw.PR.id.left
  have k := Raw.PR.id.right
  have r := phys_pr u.left.left.left
  have w := content_pr.comp u.left
  have d := u.left.right.right
  have e := (r.comp p).succ.pair Raw.PR.zero
  have pre := ((get_pr (w.comp p) k).eq (((Raw.PR.zero.pair e).succ.pair e).succ)).allBound d
  have h := (d.lt (len_pr w)).imp (parent_pr (get_pr w d) Raw.PR.zero r)
  have z := loc_pr.comp (address_pr.comp ((u.comp p).left.pair k))
  have locs := (z.eq (site_pr (w.comp p) (r.comp p).succ k)).allBound (len_pr w)
  refine (((len_pr w).lt d).neg.and (pre.and (h.and locs))).of_iff ?_
  intro M _ _ Y A x
  simp only [Begin,dbl,off,start,src,parent,A.left_pair,A.right_pair,not_lt]

theorem shade_pr (u : Raw.PR a) (v : Raw.PR b) : Raw.PR (fun A z => shade A (a A z) (b A z)) := by
  have l := loc_pr.comp u.left.left.left
  have d := u.right.pair (v.pair (phys_pr u.left.left.left))
  exact (get_pr ((show Raw.PR norm from compute_pr _ _).comp (d.pair (get_pr l.left.left l.right))) u.left.left.right).right

theorem split_pr (u : Raw.PR a) (v : Raw.PR b) (w : Raw.PR c) :
    Raw.PRPred (fun A z => Split A D (a A z) (b A z) (c A z)) := by
  have p := Raw.PR.id.left
  have q := Raw.PR.id.right
  have x := u.comp p.left
  have y := v.comp p.left
  have t := w.comp p.left
  have a := ((q.lt (size_pr x)).and ((less_pr D x y t q).neg.and (less_pr D y x t q).neg)).allBound q
  have b := (q.lt (size_pr (u.comp p))).imp (less_pr D (u.comp p) (v.comp p) (w.comp p) q)
  have c := (a.and b).exBound (size_pr v)
  have d := call_pr _ D.compare.bounded (shade_pr u w) (shade_pr v w)
  have h := (R5WRebase.cap_pr u.left.left.left u.right w).imp ((R5WRebase.cap_pr v.left.left.left v.right w).imp (d.imp c))
  refine ((begin_pr u).imp ((begin_pr v).imp ((u.left.right.right.eq v.left.right.right).imp h))).of_iff ?_
  intro M _ _ Y A z
  simp only [Split,off,start,src,parent,LT,A.left_pair,A.right_pair]

theorem valid_pr (m : Nat) (u : Raw.PR a) (v : Raw.PR b) :
    Raw.PRPred (fun A z => Valid A m (a A z) (b A z)) := by
  have l := loc_pr.comp v.left.left.left
  exact (real_pr m u v.left.left.left).and (v.left.left.right.lt (len_pr (get_pr l.left.left l.right)))

theorem check_pr : Raw.PRPred (fun A z => Check A D z) := by
  have p := Raw.PR.id.left
  have q := Raw.PR.id.right
  have x := p.right
  have b := p.left.right
  have e : Raw.PR R5WKeys.expr := compute_pr _ _
  have t := prints_pr x.right b (phys_pr x.left.left.left) (e.comp (content_pr.comp x.left)) (e.comp (shade_pr x b))
  have z := ((valid_pr m p.left.left q).imp (t.and (split_pr D x q b))).allBound p.left.succ
  refine (((valid_pr m p.left q).imp z).allBound p.succ |>.allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ Y A u
  simp only [Check,src,parent,A.left_pair,A.right_pair]
end
end R5WLetterOrder.Divide

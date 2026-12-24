import R5WLetterRowsPath
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5WLetterRows
open OneY.PairPTO.ACA Second Function
open R5WInternal R5WBlocks R5WHistory R5WPool R5WBranches R5WFreeze
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {z i v d j : N}

def input (z i v d : N) := R.pair (R.pair z i) (R.pair v d)
def parent (q : N) := R.left (R.left q)
def content (q : N) := height R (parent R q) (R.right (R.left q))
def start (q : N) := R.right (R.right q)
def address (q j : N) := inside R (R.left (parent R q)) (R.S (depth R (parent R q)))
    (R.left (R.right q)) j

theorem content_pr : Raw.PR (fun A q => content A q) := by
  have a := loc_pr.comp Raw.PR.id.left.left
  exact (get_pr (get_pr a.left.left a.right) Raw.PR.id.left.right).right

theorem address_pr : Raw.PR (fun A q => address A (A.left q) (A.right q)) := by
  have z := Raw.PR.id.left.left.left
  exact z.left.pair (z.left.pair ((depth_pr.comp z).succ.pair
    (Raw.PR.id.left.right.left.pair Raw.PR.id.right)))

def scan : Scan where
  hit A q := ¬ A.right q < start A (A.left q) ∧
    Parent A (get A (content A (A.left q)) (A.right q)) A.zero (phys A (parent A (A.left q)))
  test := by
    have q := Raw.PR.id.left
    have j := Raw.PR.id.right
    exact (j.lt q.right.right).neg.and (parent_pr (get_pr (content_pr.comp q) j) Raw.PR.zero
      (phys_pr.comp q.left.left))

def width : Raw.Func := fun A q => len A (content A q)
theorem width_pr : Raw.PR width := len_pr content_pr

def count (q : N) := scan.size R width q
def pos (q j : N) := scan.pos R width q j
def child (q j : N) := address R q (pos R q j)

def Root (z i d j : N) := d ≤ j ∧ j < len R (height R z i) ∧
  Parent R (get R (height R z i) j) R.zero (phys R z)

theorem root_iff : Root R z i d j ↔ j < width R (input R z i v d) ∧ scan.sees R (input R z i v d) j := by
  simp only [Root,width,scan,Scan.sees,input,start,content,parent,R.left_pair,R.right_pair,not_lt]
  exact and_left_comm

theorem atRoot (h : j < count R (input R z i v d)) :
    Root R z i d (pos R (input R z i v d) j) :=
  (root_iff R (v := v)).mpr (let t := scan.pos_spec R width h; ⟨t.1,t.2.1⟩)

theorem allRoots (v : N) (h : Root R z i d j) :
    ∃ k < count R (input R z i v d), pos R (input R z i v d) k = j := by
  obtain ⟨a,b⟩ := (root_iff R (v := v)).mp h
  exact ⟨_,scan.strict R b a,scan.invert R width a b⟩

theorem strict {q k : N} (hj : j < k) (hk : k < count R q) : pos R q j < pos R q k := by
  have a := (scan.pos_spec R width (x := q) (hj.trans hk)).2.2
  have b := (scan.pos_spec R width (x := q) hk).2.2
  exact lt_of_not_ge fun h => hj.not_ge (b.symm.le.trans ((scan.mono R q h).trans a.le))

theorem address_eq (z i v d j : N) : address R (input R z i v d) j =
    inside R (R.left z) (R.S (depth R z)) v j := by
  simp only [address,input,parent,R.left_pair,R.right_pair]

theorem Frame.loc (f : Frame R z i v) (sz : len R (R.left z) ≤ R.left z) (d j : N) :
    R5WPool.loc R (address R (input R z i v d) j) = site R (height R z i) (R.S (phys R z)) j := by
  rw [address_eq,inside,loc_inner R sz,f.2.2.2.2.1,R.left_pair,f.2.2.2.2.2]

theorem Frame.closed (f : Frame R z i v) (d : N) (h : Closed R (height R z i) j) :
    Occurs R (address R (input R z i v d) j) := by
  simp only [address_eq,inside,Occurs,Interior,R.left_pair,R.right_pair]
  exact .inr ⟨trivial,(lt_next R).mpr (zero_le R _),f.1,by rw [f.2.2.2.2.1,R.right_pair],f.2.1,
    by rw [f.2.2.2.2.1,R.left_pair];exact h⟩

end
end R5WLetterRows

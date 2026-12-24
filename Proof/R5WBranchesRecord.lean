import R5WBranchesAudit
import R5WPoolKeys
import R5WHistoryOld

/-! Active addresses retain the canonical trace of the mother. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5WBranches
open R5WCode R5WInternal R5WBlocks R5WHistory R5WPool OneY.PairPTO.ACA Classical
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} {D : Decoder m} {x z y b i j : N}

def replace (z j : N) :=
  let x := R.left z
  let t := R.right z
  let w := R.right t
  if t < len R x then R.pair x j else
    R.pair x (R.pair x (R.pair (R.left w) (R.pair (R.left (R.right w)) j)))

theorem replace_pr : Raw.PR (fun A z => replace A (A.left z) (A.right z)) := by
  have x := Raw.PR.id.left.left
  have t := Raw.PR.id.left.right
  have j := Raw.PR.id.right
  convert choose_pr (t.lt (len_pr x)) (x.pair j)
    (x.pair (x.pair (t.right.left.pair (t.right.right.left.pair j)))) using 1
  funext M _ _ Y B z
  unfold replace
  dsimp only
  split <;> simp_all

abbrev word (z : N) := layer R (loc R z)
abbrev base (z : N) := bottom R (loc R z)
abbrev col (z : N) := R.right (loc R z)

def Direct (z j : N) := col R z < j ∧ j < len R (word R z) ∧
  Parent R (get R (word R z) j) R.zero (add R (base R z) (col R z))

def scan : Scan where
  hit A z := Direct A (A.left z) (A.right z)
  test := by
    have a := loc_pr.comp Raw.PR.id.left
    have j := Raw.PR.id.right
    exact (a.right.lt j).and ((j.lt (len_pr a.left.left)).and
      (parent_pr (get_pr a.left.left j) Raw.PR.zero (add_pr a.left.right a.right)))

def width : Raw.Func := fun A z => len A (word A z)

theorem width_pr : Raw.PR width := len_pr loc_pr.left.left

def count (z : N) := scan.size R width z
abbrev pos (z j : N) := scan.pos R width z j

theorem direct (l : j < count R z) : Direct R z (pos R z j) := by
  have h := (scan.pos_spec R width (x := z) l).2.1
  change Direct R (R.left (R.pair z (pos R z j))) (R.right (R.pair z (pos R z j))) at h
  rwa [R.left_pair,R.right_pair] at h

structure Root (x z : N) : Prop where
  origin : R.left z = x
  bound : word R z ≤ x
  low : base R z ≤ x
  listed : Seen R x (base R z) (word R z)
  closed : Closed R (word R z) (col R z)
  self : replace R z (col R z) = z
  move : ∀ j, j < len R (word R z) →
    R.left (replace R z j) = x ∧ loc R (replace R z j) = site R (word R z) (base R z) j ∧
    (Closed R (word R z) j → Occurs R (replace R z j)) ∧
    ∀ k, replace R (replace R z j) k = replace R z k

theorem root (phys : Physical R m x) (a : Inspect R x) (e : R.left z = x) (o : Occurs R z) :
    Root R x z := by
  obtain ⟨t,rfl⟩ : ∃ t, z = R.pair x t := ⟨_,by rw [← e,R.pair_unpair]⟩
  simp only [Occurs,R.left_pair,R.right_pair] at o
  rcases o with c|⟨v,h⟩
  · constructor <;> simp only [word,base,col,layer,bottom,loc_top R c.1,R.left_pair,R.right_pair,
      site,le_refl,replace,if_pos c.1]
    · exact zero_le R _
    · exact top R a
    · exact c
    intro j l
    simp only [loc_top R l,Occurs,R.left_pair,R.right_pair,if_pos l]
    exact ⟨trivial,rfl,Or.inl,fun _ => trivial⟩
  have eq : t = R.pair x (R.pair (R.left (R.right t))
      (R.pair (R.left (R.right (R.right t))) (R.right (R.right (R.right t))))) := by
    rw [R.pair_unpair,R.pair_unpair,← v,R.pair_unpair]
  generalize R.left (R.right t) = n at eq
  generalize R.left (R.right (R.right t)) = u at eq
  generalize R.right (R.right (R.right t)) = i at eq
  subst t
  simp only [Interior,R.left_pair,R.right_pair] at h
  have le := (phys.1 x le_rfl).1
  have notTop (k) : ¬R.pair x (R.pair n (R.pair u k)) < len R x := by
    have p := R.left_le x (R.pair n (R.pair u k))
    rw [R.less] at p
    exact (le.trans (not_lt.mp p)).not_gt
  have b := level_bound R phys h.2.1
  constructor <;> simp only [word,base,col,layer,bottom,loc_inner R le,R.left_pair,R.right_pair,
    site,replace,if_neg (notTop _)]
  · exact b.2
  · exact b.1
  · exact walk_layer R a h.2.1
  · exact h.2.2.2.2
  intro j _
  simp only [Occurs,Interior,R.left_pair,R.right_pair]
  exact ⟨trivial,trivial,fun c => .inr ⟨trivial,h.1,h.2.1,h.2.2.1,h.2.2.2.1,c⟩,fun _ => trivial⟩

theorem price (r : Root R x z) (h : Check R D x) (d : Direct R z j) (c : Closed R (word R z) j) :
    Occurs R (replace R z j) ∧ CleanLT R D (loc R (replace R z j)) (loc R z) ∧
      charge R (loc R (replace R z j)) < charge R (loc R z) := by
  obtain ⟨_,u,v,_⟩ := r.move j d.2.1
  have eq : loc R z = site R (word R z) (base R z) (col R z) := by
    unfold site word base col layer bottom; rw [R.pair_unpair,R.pair_unpair]
  refine ⟨v c,?_,?_⟩ <;> rw [u] <;> conv_rhs => rw [eq]
  · exact h _ r.bound _ r.low r.listed _ r.closed.1 r.closed j d.2.1 c d.1 (.inl d.2.2)
  exact charge_strict R _ d.1 d.2.1
end
end R5WBranches

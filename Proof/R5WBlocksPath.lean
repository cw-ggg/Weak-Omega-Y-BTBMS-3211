import R5WBlocksRows

/-! Paths through attached heights. A trace stores the word, physical
column and entry index at each descent. The last word is supplied separately. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WBlocks
open R5WInternal R5WCode OneY.PairPTO.ACA Geo Second Classical
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {f g t : Raw.Func}

def Closed (x i : N) := i < len R x ∧ let c := get R x i
  len R c = R.zero ∨ len R c = R.one ∧ len R (R.right (get R c R.zero)) = R.zero

theorem closed_pr (a : Raw.PR f) (b : Raw.PR g) :
    Raw.PRPred (fun A z => Closed A (f A z) (g A z)) := by
  have c := get_pr a b
  exact (b.lt (len_pr a)).and (((len_pr c).eq Raw.PR.zero).or
    (((len_pr c).eq Raw.PR.zero.succ).and ((len_pr (get_pr c Raw.PR.zero).right).eq Raw.PR.zero)))

def node (u i : N) := R.lookup (R.pair u i)

def Link (p q : N) := let x := R.left p
  let i := R.left (R.right p)
  let j := R.right (R.right p)
  i < len R x ∧ j < len R (get R x i) ∧ R.left q = R.right (get R (get R x i) j)

theorem link_pr (a : Raw.PR f) (b : Raw.PR g) :
    Raw.PRPred (fun A z => Link A (f A z) (g A z)) := by
  have c := get_pr a.left a.right.left
  exact (a.right.left.lt (len_pr a.left)).and ((a.right.right.lt (len_pr c)).and
    (b.left.eq (get_pr c a.right.right).right))

def Walk (x u n : N) := R.left (node R u R.zero) = x ∧
  ∀ k < n, Link R (node R u k) (node R u (R.S k))

theorem walk_pr (x : Raw.PR f) (u : Raw.PR g) (n : Raw.PR t) :
    Raw.PRPred (fun A z => Walk A (f A z) (g A z) (t A z)) := by
  have a := u.comp Raw.PR.id.left
  have i := Raw.PR.id.right
  have p := link_pr (a.pair i).lookup (a.pair i.succ).lookup
  refine ((((u.pair Raw.PR.zero).lookup.left.eq x).and (p.allBound n))).of_iff ?_
  intro M _ _ Y B z
  simp only [Walk,node,B.left_pair,B.right_pair]

def Minimal (u n : N) := ∀ v < u, ¬∀ k < R.S n, node R v k = node R u k

theorem minimal_pr (u : Raw.PR f) (n : Raw.PR g) :
    Raw.PRPred (fun A z => Minimal A (f A z) (g A z)) := by
  have i := Raw.PR.id.right
  have p := (Raw.PR.id.left.right.pair i).lookup.eq
    (((u.comp Raw.PR.id.left.left).pair i).lookup)
  refine (((p.allBound (n.comp Raw.PR.id.left).succ).neg).allBound u).of_iff ?_
  intro M _ _ Y B z
  simp only [Minimal,node,B.left_pair,B.right_pair]

/-- The left half of a record is always the original word. Top addresses
are physical positions. Interior addresses start with an additional pair. -/
def Interior (x w : N) := let n := R.left w
  let u := R.left (R.right w)
  let j := R.right (R.right w)
  R.zero < n ∧ Walk R x u n ∧ R.right (node R u n) = R.zero ∧ Minimal R u n ∧
    Closed R (R.left (node R u n)) j

def Occurs (z : N) := Closed R (R.left z) (R.right z) ∨
  R.left (R.right z) = R.left z ∧ Interior R (R.left z) (R.right (R.right z))

theorem occurs_pr : Raw.PRPred (fun A z => Occurs A z) := by
  have x := Raw.PR.id.left
  have i := Raw.PR.id.right
  have n := i.right.left
  have u := i.right.right.left
  have j := i.right.right.right
  have endpt := (u.pair n).lookup
  exact (closed_pr x i).or ((i.left.eq x).and ((Raw.PR.zero.lt n).and
    ((walk_pr x u n).and ((endpt.right.eq Raw.PR.zero).and
      ((minimal_pr u n).and (closed_pr endpt.left j))))))

theorem canonical (u n : N) : ∃ v, Minimal R v n ∧ ∀ k ≤ n, node R v k = node R u k := by
  let P := fun v => ∀ k < R.S n, node R v k = node R u k
  have a : Ad R.M P := by
    unfold P node
    simp only [R.get]
    exact R.M.all (p := fun v k => k < R.S n → R.M.atIndex v k = R.M.atIndex u k)
      (fun hv hk => (hk.lt (R.M.K _)).imp ((hv.idx hk).eq ((R.M.K _).idx hk)))
  obtain ⟨v,e,h⟩ := R.M.least a ⟨u,fun _ _ => rfl⟩
  exact ⟨v,fun w l f => l.not_ge (h w fun i q => (f i q).trans (e i q)),
    fun i q => e i ((lt_next R).mpr q)⟩

theorem interior_of_walk {x u n j : N} (p : R.zero < n) (w : Walk R x u n)
    (c : Closed R (R.left (node R u n)) j) : ∃ v, Interior R x (R.pair n (R.pair v j)) ∧
      (∀ k < n, node R v k = node R u k) ∧ R.left (node R v n) = R.left (node R u n) := by
  obtain ⟨s,b,d⟩ := R.append u n (R.pair (R.left (node R u n)) R.zero)
  obtain ⟨v,m,e⟩ := canonical R s n
  have agree (k) (l : k < n) : node R v k = node R u k :=
    (e k l.le).trans (d k (by rw [R.less]; exact l))
  have last : node R v n = R.pair (R.left (node R u n)) R.zero := (e n le_rfl).trans b
  have endpt : R.left (node R v n) = R.left (node R u n) := by rw [last,R.left_pair]
  refine ⟨v,?_,agree,endpt⟩
  simp only [Interior,R.left_pair,R.right_pair]
  refine ⟨p,⟨by rw [agree _ p]; exact w.1,?_⟩,by rw [last,R.right_pair],m,by rw [endpt]; exact c⟩
  intro i h
  rw [agree i h]
  rcases ((next R).mpr h).eq_or_lt with q|q
  · have l := w.2 i h
    simp only [Link,q,endpt] at l ⊢
    exact l
  rw [agree _ q]
  exact w.2 i h

theorem extend {x u n i j : N} (w : Walk R x u n)
    (a : i < len R (R.left (node R u n))) (b : j < len R (get R (R.left (node R u n)) i)) :
    ∃ v, Walk R x v (R.S n) ∧ (∀ k < n, node R v k = node R u k) ∧
      node R v n = R.pair (R.left (node R u n)) (R.pair i j) ∧
      R.left (node R v (R.S n)) = R.right (get R (get R (R.left (node R u n)) i) j) := by
  let t := R.right (get R (get R (R.left (node R u n)) i) j)
  obtain ⟨s,e,f⟩ := R.append u n (R.pair (R.left (node R u n)) (R.pair i j))
  obtain ⟨v,g,h⟩ := R.append s (R.S n) (R.pair t R.zero)
  have old (k) (l : k ≤ n) : node R v k = node R s k :=
    h k (by rw [R.less]; exact (lt_next R).mpr l)
  have agree (k) (l : k < n) : node R v k = node R u k :=
    (old k l.le).trans (f k (by rw [R.less]; exact l))
  have mid := (old n le_rfl).trans e
  have word (k) (l : k ≤ n) : R.left (node R v k) = R.left (node R u k) := by
    rcases l.eq_or_lt with rfl|lt
    · rw [mid,R.left_pair]
    rw [agree k lt]
  have last : R.left (node R v (R.S n)) = t := by rw [node,g,R.left_pair]
  refine ⟨v,⟨(word _ (zero_le R n)).trans w.1,?_⟩,agree,mid,last⟩
  intro k l
  rcases ((lt_next R).mp l).eq_or_lt with rfl|lt
  · simp only [Link,mid,last,R.left_pair,R.right_pair]; exact ⟨a,b,rfl⟩
  simp only [Link,agree k lt,word _ ((next R).mpr lt)]
  exact w.2 k lt

theorem walk_physical {m : Nat} {x u n : N} (p : Physical R m x) (w : Walk R x u n) :
    ∀ k ≤ n, R.left (node R u k) ≤ x := by
  obtain ⟨_,q,bin,init,law⟩ := p
  let word := fun k => R.left (node R u k)
  have fn : Fn R.M word := by
    unfold word node
    simp only [R.get,R.fl]
    exact (show Fn R.M R.M.left from R.M.left_fn).comp ((R.M.K _).idx R.M.idFn)
  have seen : Ad R.M (fun k => ∃ b, q b (word k)) :=
    R.M.ex (p := fun k b => q b (word k)) (fun hk hb => bin hb (fn.comp hk))
  have path : ∀ k, k ≤ n → ∃ b, q b (word k) := by
    apply induction_num R ((R.M.idFn.le (R.M.K n)).imp seen)
    · intro _; exact ⟨_,by unfold word; rw [w.1]; exact init⟩
    intro i ih l
    have lt := (next R).mp l
    obtain ⟨b,h⟩ := ih lt.le
    obtain ⟨a,d,e⟩ := w.2 i lt
    have t := (law b _ h).2.2.2 _ a _ d
    unfold word
    rw [e]
    exact ⟨_,t.1.2.2.2.2.2⟩
  intro k l
  obtain ⟨b,h⟩ := path k l
  exact (law b _ h).2.1
end
end R5WBlocks

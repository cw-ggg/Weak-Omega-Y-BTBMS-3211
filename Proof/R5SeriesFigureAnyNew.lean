import R5SeriesFigureAnyOld

/-! 每个末列第二父号为正的公开母项都给出一族旧程序拒绝的双裸头点。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Series.Figure.All
open R5PointAnchor (code bare)
open Nest.Floor (many single Full)
open Grid (dbl)
open R5Translator (EqualRank stems doubles)
variable {K k j i n m r : ℕ} {p q : Data}

theorem many_last (a : Good K p) (e : width p = j+1) (n : ℕ) :
    width (many p (n+1)) = j+1+n+1 ∧
    (cols (many p (n+1)))[j+n]? = (cols p)[j]? ∧
    (cols (many p (n+1)))[j+n+1]? = (cols p)[j]? := by
  obtain ⟨y,x,rfl,v⟩ := a
  have h := v.wide
  change (code x).columns.length = j+1 at e
  obtain ⟨r,m,_,_,_,f⟩ := v.atCol (j:=j) (by omega) (by omega)
  rw [width,Nest.Floor.many_cols e f,List.length_append,List.length_replicate,e]
  change _ ∧ _ = (code x).columns[j]? ∧ _ = (code x).columns[j]?
  rw [f]
  refine ⟨by omega,?_,?_⟩
  · cases n with
    | zero => rw [List.getElem?_append_left (by omega)];exact f
    | succ n => rw [List.getElem?_append_right (by omega),List.getElem?_replicate,if_pos (by omega)]
  rw [List.getElem?_append_right (by omega),List.getElem?_replicate,if_pos (by omega)]

theorem old_last (h : Old p) (l : 3 ≤ i) (w : width p = i+1) :
    first p.2 i = i-1 ∨ (cols p)[i-1]? = (cols p)[i]? := by
  obtain ⟨K,q,n,a,rfl⟩ := h
  cases n with
  | zero =>
    rw [Nest.Floor.many_zero] at w ⊢
    exact .inl (left_dbl (a.adjacent l (by omega)))
  | succ n =>
    obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (show width q ≠ 0 by have := a.good.wide;omega)
    obtain ⟨u,d,f⟩ := many_last a.good e n
    right
    rw [show i-1 = j+n by omega,show i = j+n+1 by omega,d,f]

theorem different (t : Here K (i+1) i p) (h : 0 < first p.2 i) (l : first p.2 i < i-1)
    (a : (cols p)[i-1]? = (cols p)[i]?) : ¬ Old (change (i+1) i p) := by
  obtain ⟨g,e,u⟩ := t.next h
  have b := below e g.fields.2.2.2.2 t.fields.2.2.2.2 u
  intro y
  rcases old_last y t.pos g.len with r|v
  · omega
  have q := t.pos
  have o : i-1 < i := by omega
  have z : (cols (change (i+1) i p))[i-1]? = (cols p)[i-1]? := by
    rw [← List.getElem?_take_of_lt o,e,List.getElem?_take_of_lt o]
  have d := same e (v.symm.trans (z.trans a))
  rw [List.take_of_length_le g.len.le,List.take_of_length_le t.len.le] at d
  exact u.ne ((cols_inj d).trans (full p t.len.le).symm)

def sample (p : Data) (n : ℕ) := change (width p+n+1) (width p+n) (many p (n+1))

theorem extra (a : Reach K p) (w : width p = j+1) (l : 3 ≤ j) (h : 0 < top p j) (n : ℕ) :
    Good K (sample p n) ∧ width (sample p n) = j+1+n+1 ∧ ¬ Old (sample p n) := by
  have g := (Nest.Floor.repeats a (n+1)).2
  obtain ⟨m,u,f⟩ := many_last a.good w n
  let v := many p (n+1)
  have t : Here K (j+1+n+1) (j+1+n) v := ⟨g,m,by omega,Nat.lt_succ_self _⟩
  have b : (cols v)[j+1+n]? = (cols p)[j]? := by rw [show j+1+n = j+n+1 by omega,f]
  have z : first v.2 (j+1+n) = j-1 := left_dbl (b.trans (a.adjacent l (by omega)))
  have r : 0 < first v.2 (j+1+n) := by rw [z];omega
  have pos : top v (j+1+n) = top p j := top_dbl (b.trans (a.adjacent l (by omega)))
  have eq : sample p n = cut (next v 1) (j+1+n+1) := by
    rw [sample,w,change,lower,if_pos (pos.trans_gt h),(t.good.full t.len.le),Nat.add_sub_cancel_left]
  have e := (t.next r).1
  rw [sample,w]
  exact ⟨e.good,e.len,different t r (by change first v.2 (j+1+n) < j+1+n-1;rw [z];omega) (by rw [b,show j+1+n-1 = j+n by omega];exact u)⟩

theorem new_pairs (K j n : ℕ) :
    let q := sample (seed K (j+1)) n
    width q = 3+j+1+n+1 ∧ doubles.toOrdinary q.1 = some q.2 ∧ doubles.toWeak q.2 = some q.1 ∧
      EqualRank q.1 q.2 ∧ stems.toOrdinary q.1 = none ∧ stems.toWeak q.2 = none := by
  have h : 0 < top (seed K (j+1)) (3+j) := by rw [seed_pivot];omega
  obtain ⟨a,w,f⟩ := extra (.start (K:=K) (j+1)) (by rw [width_seed];omega : width (seed K (j+1))=3+j+1)
    (by omega) h n
  exact ⟨w,new_pair a f⟩

end R5Series.Figure.All

import R5ZPeriod
/-! §10.6 首败落点的原生整数升一。只保证所需的内部返回。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Failure
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
variable {A B C : Table} {h : Addr} {q j d k a r z L : ℕ}

/-- 峰的降一下取恰把旧表上最大的返回根作为新地址的起点。 -/
theorem root (o : B.Ordered) (p : B.Peak z h r) (t : Same A p.down (z+1))
    (u : OY.LastReturn A q z) : r = q := by
  have l := p.left
  have y := u.earlier
  rcases lt_trichotomy r q with l|e|v
  · have cross : ∀ {i : ℕ} {g : Addr}, r ≤ i → i < q → A g i q → A g i z :=
      fun _ x b => (u.eq x).mpr b
    let L := z-r
    have w : r+L = z := Nat.add_sub_of_le p.left.le
    generalize z = z' at w p t cross y
    subst z'
    exact (p.no_cross o t l y cross).elim
  · exact e
  apply (u.last v l _).elim
  exact fun ⦃_ _⦄ x => (t (Nat.lt_succ_self _)).trans ((p.returns x).symm.trans
    (t (Nat.lt_succ_of_lt l)).symm)

theorem First.free (w : First A q d j) (l : q ≤ a) (ak : a < k) (v : 0 < L)
    (e : k+L = q+d) (s : A.Slide A a L (k+1)) : False := by
  have x : First A q (k-q+L) j := (by omega : d = k-q+L) ▸ w
  exact x.no_split l (by omega) (by omega) v (by rw [Nat.add_sub_of_le (by omega : q ≤ k)];exact s)

/-- `C` 是按原文重作的有序预报。落点真增一若会破坏相应控制，
    旧文要么早已失败，要么在落点处尚与这个更短控制相等。 -/
theorem First.below (w : First A q d j) (p : B.Peak (k+L) h r)
    (t : Same A p.down (k+L+1)) (e : k+L = q+d)
    (l : q ≤ a) (ak : a < k) (v : 0 < L)
    (s : A.Slide C a L (k+1)) (u : Same C B (k+L)) (o : C.Ordered)
    (b : Short C (k+L) B (k+L) (k+L)) : False := by
  have g := p.no_between u o b
  have z := t.symm.match_col (Nat.lt_succ_self _) (k+L)
  have atA : Same C A (k+L) := (u.trans p.down_same.symm).trans (t.symm.restrict (by omega))
  have gt := g.trans z.dom
  by_cases eq : Agree (col C (k+L)) (col A (k+L)) (k+L)
  · exact w.free l ak v e (s.target (atA.column eq) (fun i y => by unfold push;split <;> omega))
  have time := w.time (a:=a) (L:=L) (k:=k) ⟨v,ak,C,s,atA,gt,eq⟩
  have x := w.over.start
  omega

def Local (B : Table) (q : ℕ) := ∀ ⦃a L k⦄, q ≤ a → ¬ B.Over a L k

theorem First.raised_local (w : First A q d j) (o : B.Ordered) (y : B.n = z+1)
    (p : B.Peak z h r) (t : Same A p.down (z+1)) (e : z = q+d) : Local B q := by
  intro a L k l u
  have x := u.bound_end
  have ab := (t.restrict (Nat.le_succ _)).trans p.down_same
  rcases lt_or_eq_of_le (by omega : k+L ≤ z) with lt|eq
  · have time := w.time (u.change (ab.restrict (by omega)))
    have g := w.over.start
    omega
  cases eq
  obtain ⟨C,m⟩ := move_last u.prior u.start
  obtain ⟨D,s,v,b⟩ := u.failed
  have aq := u.start
  have g := slide_same m.slide s aq.le ((m.pre.trans v.symm).restrict (by omega))
  have f := (g.match_col (Nat.lt_succ_self _) _).dom.trans_earlier b
  have pos := u.width
  exact w.below p t e l aq pos (m.slide.source (ab.restrict (by omega))) m.pre (m.ordered o o) f

/-- `s` 可以是尚未通过原生返回的任意有序数词。取得与其在 `z` 以前相同、
    只将该处的整数升一的 `t`，并证明它在从 `q` 起的全部内部返回上合格。 -/
theorem raise_word {s : Expr} (w : First (code s) q d j) :
    let z := q+d
    ∃ (t : Expr) (m : ℕ), s.val.take (z+1) = s.val.take z ++ [m+1] ∧
      t.val = s.val.take z ++ [m+2] ∧ Local (code t) q ∧
      ∃ (u : Addr) (p : (code t).Peak z u q), (code s).Same p.down (z+1) := by
  let z := q+d
  let front := OmegaY.Expansion.Dynamics.take s (z+1)
  have a := w.over.bound_end
  have v := w.over.width
  have l := w.over.start
  rw [code_n] at a
  have b : len front = z+1 := by
    change (s.val.take (z+1)).length = z+1
    rw [List.length_take,Nat.min_eq_left (by change z+1 ≤ len s;unfold z;omega)]
  obtain ⟨m,r,u⟩ := snoc_split b (by unfold z;omega)
  let old := OmegaY.Expansion.Dynamics.take front z
  let t := snoc old r (m+1)
  have f : len old = z := by
    change (front.val.take z).length = z
    rw [List.length_take,Nat.min_eq_left (by change z ≤ len front;omega)]
  have i : old.val = s.val.take z := by
    change (s.val.take (z+1)).take z = _
    rw [List.take_take,min_eq_left (by omega)]
  have low : s.val.take (z+1) = s.val.take z ++ [m+1] :=
    (congrArg Subtype.val u).trans (congrArg (· ++ [m+1]) i)
  have up : t.val = s.val.take z ++ [m+2] := congrArg (· ++ [m+2]) i
  have ss : Same (code s) (code (snoc old r m)) (z+1) := by
    change Same _ (code (snoc (OmegaY.Expansion.Dynamics.take front z) r m)) _
    rw [← u]; unfold front;rw [code_take];exact (take_same _ _).symm
  have mpeak : ∃ (h : Addr) (a : ℕ) (p : (code t).Peak z h a),
      p.down = code (snoc old r m) := by
    suffices ∀ i : ℕ, i = len old → ∃ (h : Addr) (a : ℕ) (p : (code t).Peak i h a),
      p.down = code (snoc old r m) from this z f.symm
    rintro _ rfl; exact snoc_down r m
  obtain ⟨h,a,p,k⟩ := mpeak
  rw [← k] at ss
  have eq := root (code_order t) p ss (w.last (code_order s))
  subst a
  have y : (code t).n = z+1 := by rw [code_n,snoc_len,f]
  exact ⟨t,m,low,up,w.raised_local (code_order _) y p ss rfl,h,p,ss⟩

end R5Z.Failure

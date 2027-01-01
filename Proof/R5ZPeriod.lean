import R5ZFailure
import R5ZOYReturn
/-! §10.4–10.6 在原生地址表上把最早失败归入一个周期。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Failure
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {q j d k a e L : ℕ}

theorem start (o : A.Ordered) (r : A.Return a (a+d)) : A.Slide A a d (a+1) := by
  have z : Anchor A A a d := ⟨.refl _ _,r,fun _ _ _ => ⟨rfl,.inr (.inl o)⟩⟩
  exact z.start

theorem First.last (w : First A q d j) (o : A.Ordered) : OY.LastReturn A q (q+d) := by
  have v := w.over.width
  refine ⟨by omega,fun ⦃_ _⦄ k => w.over.prior.late w.over.start le_rfl k,?_⟩
  intro a l t u
  have h : A.Return a (a+(q+d-a)) := by
    rw [Nat.add_sub_of_le t.le]
    exact u.symm
  have p := start o h
  have e : d = a-q+(q+d-a) := by omega
  have g : First A q (a-q+(q+d-a)) j := e ▸ w
  apply g.no_split (a:=a) l.le (by omega) (by omega) (by omega)
  rw [Nat.add_sub_of_le l.le]; exact p

theorem raised (g : Addr) (q d : ℕ) : g ≤ g.map (push q d) := by
  rw [← not_lt,Addr.lt_word,Addr.word_map]
  generalize g.word = l
  induction l with
  | nil => exact lt_irrefl _
  | cons a l ih =>
    rw [List.map_cons,List.cons_lt_cons_iff]
    rintro (y|⟨_,y⟩)
    · rcases Prod.Lex.lt_iff.mp y with z|⟨_,z⟩
      · change push q d (OrderDual.ofDual (ofLex a).1) < OrderDual.ofDual (ofLex a).1 at z
        unfold push at z;split at z <;> omega
      exact lt_irrefl _ z
    exact ih y

/-- 若相等预报已过一个周期，在下一落点有同一截面。 -/
theorem periodic (s : A.Slide A q d (q+d+1)) (o : A.Ordered)
    (r : OY.LastReturn A q (q+d)) : A.Return (q+d) (q+d+d) := by
  intro g i t
  rcases lt_or_ge i q with v|v
  · exact (s.late (Nat.lt_succ_self _) (Nat.le_add_right q d) v).symm
  refine ⟨fun m => ?_,s.across v t (Nat.le_add_right q d) (Nat.le_refl _)⟩
  have dest : Loc A (push q d q) g := by rw [push_at];exact Table.dest m
  obtain ⟨h,c,b⟩ := s.round (by omega : q < q+d+1) dest
  have hq := r.bound o c v m ((b.iff_le s.strict (Table.valid m)).mp (raised _ q d))
  have z := s.carry (Nat.lt_succ_self _) hq
  rw [push_at,push_right (Nat.le_add_right q d)] at z
  exact Table.Foot.depart (.inr m) z b.cap

theorem crossed (s : A.Slide A q d j) (b : A.Slide B q d (j+1))
    (t : q+d < j) (u : A.Slide B (q+d) d (q+d+1)) (dpos : 0 < d) :
    A.Slide B (q+d) d (j+1) := by
  have follow : ∀ k, q+d ≤ k → k ≤ j → A.Slide B (q+d) d (k+1) := by
    intro k l
    induction k,l using Nat.le_induction with
    | base => exact fun _ => u
    | succ k l ih =>
      intro kj
      let i := k+1-d
      have iq : q < i := by unfold i;omega
      have e : i+d = k+1 := by unfold i;omega
      have p := s.restrict (by omega : i+1 ≤ j)
      have h : Span A B (push (q+d) d ∘ push q d) (i+1) := by
        rw [shift_pair (Nat.le_add_right _ _) le_rfl,← shift_pair (a:=q) le_rfl (Nat.le_add_right _ _)]
        exact p.join b (fun x z => ((pushMono _ _) z).trans_le
          (by rw [push_right (by omega : q ≤ i+1)];omega))
      have f : push q d i = k+1 := (push_right iq.le).trans e
      have g := p.cancel_point h (by rw [f];exact ih (by omega)) (Single.push iq d)
        (by rw [f];exact Single.push (Nat.lt_succ_of_le l) d)
      rw [f] at g
      exact g
  exact follow j t.le le_rfl

theorem First.within (w : First A q d j) (o : A.Ordered) : q+d < j+d ∧ j+d ≤ q+d+d := by
  have t := w.over.start
  refine ⟨by omega,?_⟩
  by_contra! f
  have r := periodic (w.over.prior.restrict (by omega : q+d+1 ≤ j)) o (w.last o)
  obtain ⟨B,s,e,b⟩ := w.over.failed
  have g : A.Slide B (q+d) d (q+d+1) :=
    (start o r).target e.symm (fun i v => by unfold push;split <;> omega)
  have m : A.Over (q+d) d j := ⟨w.over.width,by omega,B,
    crossed w.over.prior s (by omega) g w.over.width,e,b⟩
  have z := w.late m
  have dpos := w.over.width
  omega

end R5Z.Failure

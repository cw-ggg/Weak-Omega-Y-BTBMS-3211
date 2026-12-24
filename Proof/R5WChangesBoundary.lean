import R5WChangesAudit
import R5WChangesCount

/-! Read the reply from the complete retained suffix when its cursor
matches a physical row. Equality of single exit numbers is not an input. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WChanges
open R5WInternal R5WHistory R5WCode OneY.PairPTO.ACA Encodable Denumerable
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {n : Nat} {f g h r : Raw.Func}

def Tail (s t k i : N) := Counted R s t k i ∧
  Answer R (get R s i) (count R s t k i) (reply R (query R s t k) i)

def Boundary (x : N) := ∀ v < len R (index R x),
  let s := R.right (get R (index R x) v)
  ∀ t < len R s, ∀ k < len R (get R s t), ∀ i < t, Tail R s t k i

theorem tail_pr (s : Raw.PR f) (t : Raw.PR g) (k : Raw.PR h) (i : Raw.PR r) :
    Raw.PRPred (fun A z => Tail A (f A z) (g A z) (h A z) (r A z)) :=
  (counted_pr s t k i).and (answer_pr (get_pr s i) (count_pr s t k i)
    (respond_pr.comp ((query_pr s t k).pair i)))

theorem boundary_pr : Raw.PRPred (fun A z => Boundary A z) := by
  have u := Raw.PR.id.left
  have z := Raw.PR.id.right
  have s := (get_pr (index_pr.comp u) z).right
  have c := get_pr (s.comp u) z
  have q := tail_pr (s.comp u.left.left) u.left.right u.right z
  refine ((((q.allBound u.right).allBound (len_pr c)).allBound (len_pr s)).allBound
    (len_pr index_pr)).of_iff ?_
  intro M _ _ Y B x
  simp only [Boundary,B.left_pair,B.right_pair]

theorem tail_std (s t k i : Nat) : Tail StdM s t k i := by
  refine ⟨counted_std s t k i,?_⟩
  have eq := (counted_std s t k i).2
  generalize count StdM s t k i = j at eq ⊢
  let a : Args := ((s,t),get StdM s t,k+1)
  change kept StdM (StdM.pair (encode a) i) = _ at eq
  rw [kept,suffix,compute_std,compute_std,show StdM.pair = Nat.pair from rfl,Nat.unpair_pair,
    Nat.unpair_pair,ofNat_encode,encode_injective.eq_iff] at eq
  have e := congrArg TBMS.Native.Column.entries eq
  simp only [remain,R4Lower.entries] at e
  change Answer StdM (get StdM s i) j (reply StdM (encode a) i)
  rw [reply_eq,scan,e]
  have v := answer_std (ofNat TBMS.Native.Column (get StdM s i)) j
  rwa [encode_ofNat] at v

def edge (n : Nat) : Extra n where
  check A x := Boundary A x
  pr := boundary_pr
  std _ _ _ _ _ _ _ _ _ _ := tail_std _ _ _ _

theorem Boundary.read {x b s t k i : N} (check : Boundary R x) (h : Listed R x b s)
    (lt : t < len R s) (p : k < len R (get R s t)) (l : i < t) : Tail R s t k i := by
  obtain ⟨u,r,a⟩ := h
  have c := check u r
  simp only [a,R.right_pair] at c
  exact c t lt k p i l
end
end R5WChanges

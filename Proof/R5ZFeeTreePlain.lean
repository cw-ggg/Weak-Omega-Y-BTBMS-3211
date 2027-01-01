import R5ZFeeTreeBare
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q f m i j u v k : ℕ} {h g H : Addr} {σ : Atlas}
variable {x y d n : ℕ}
open OY.Projection

structure Plain (A : Table) : Prop where
  low : ∀ ⦃g x i⦄, A g x i → g.deg = 0
  one : ∀ ⦃i⦄, 2 < i → i < A.n → A publicRow 2 i ∧ ∃ m, ∀ ⦃g x⦄, Pays (col A i) g x → x = m

variable {α : Type} [LinearOrder α] [OrderBot α]

theorem Plain.noMain (h : Plain A) (x : ℕ) (g : Addr) : main A x g = none := by
  cases e : main A x g with
  | none => rfl
  | some k =>
    obtain ⟨v,u,_⟩ := (main_some.mp e).1
    exact (u.ne' (h.low v.1)).elim

theorem Plain.noOwner (h : Plain A) (x : ℕ) : principal A x = none := by
  cases e : principal A x with
  | none => rfl
  | some k =>
    obtain ⟨m,g⟩ := k
    have p := principal_iff.mp e
    exact (p.positive.ne' (h.low p.last.paid.1)).elim

theorem Plain.shown (h : Plain A) (i q : ℕ) (plus : ℕ → Prop) (stop : ℕ → ℕ) : ¬ Skipped A q plus stop i := by
  have y ⦃x m g⦄ (p : Owner A x m g) : False := by
    obtain ⟨_,_,u,_⟩ := p
    rw [h.noMain] at u;contradiction
  rintro ⟨j,_,_,_,v⟩
  rcases v with ⟨_,_,_,_,_,w⟩|⟨_,_,_,_,_,_,w⟩ <;> exact y w

theorem Plain.post (h : Plain A) (M : Sheet α) {a : Row} (k : a ∈ FeeStar.rows A i) :
    posted M A i a = [pureFee 0] := by
  have e := h.low (mem_rows.mp k).1
  simp only [posted,e,if_true,Sheet.settleLow,Sheet.nominal,Sheet.old,Sheet.issue,h.noMain]
  split_ifs <;> cases cover A a.1.q i <;> simp

theorem Plain.fees (h : Plain A) (M : Sheet α) (same : ∀ ⦃g x⦄, Pays (col A i) g x → x = m)
    (L : List Row) (k : L ⊆ FeeStar.rows A i) :
    account (posted M A i) mark L = List.replicate L.length (mark m (pureFee 0)) := by
  unfold account
  have y : L.flatMap (fun a => (posted M A i a).map (mark a.2)) = List.replicate L.length (mark m (pureFee 0)) := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      have v := k List.mem_cons_self
      rw [List.flatMap_cons,h.post M v,same (mem_rows.mp v),ih (fun _ w => k (List.mem_cons_of_mem _ w)),
        List.length_cons,List.replicate_succ];rfl
  rw [y,reduce_fixed]
  simp [OY.Desc,List.pairwise_replicate]

theorem Plain.bare (h : Plain A) (s : Anchors A) (o : A.Ordered) : Bare A := by
  intro i z b
  obtain ⟨u,m,k⟩ := h.one z b
  obtain ⟨_,_,p,_⟩ := lastPaid u
  obtain ⟨r,j,e⟩ := s.two o u
  have g : Pays (col A i) ground r := mem_rows.mp (by rw [e];exact List.mem_cons_self)
  have y : Pays (col A i) secondRow j := mem_rows.mp (by rw [e];exact List.mem_cons_of_mem _ List.mem_cons_self)
  obtain rfl := k g
  obtain rfl := k y
  have d : OY.Direct A j i := by
    refine ⟨⟨_,g.1⟩,?_⟩
    intro x t
    obtain ⟨l,w⟩ := pays_at t.choose_spec
    exact (w.2 t.choose_spec).trans_eq (k w)
  let L := (FeeStar.rows A i).filter (overRow secondRow)
  have v : secondRow < _ := public_lt.trans_le (p.high u)
  have a : 0 < L.length := List.length_pos_of_mem (show (_,_) ∈ L from
    List.mem_filter.mpr ⟨mem_rows.mpr p.paid,decide_eq_true v⟩)
  have r : j ∈ pathOf A i := by rw [(s.chain o u y).2];simp
  have sub : L ⊆ FeeStar.rows A i := fun _ t => (List.mem_filter.mp t).1
  have eq : L.map Prod.snd = List.replicate L.length j := by
    apply List.ext_getElem (by simp)
    intro x t _
    rw [List.getElem_map,List.getElem_replicate]
    exact k (mem_rows.mp (sub (List.getElem_mem _)))
  refine ⟨u,j,L.length-1,d,y.1,?_,?_⟩
  · rw [←rows_parents,e,List.map_cons,List.map_cons,eq,show L.length-1+3=L.length+2 by omega,
      List.replicate_succ,List.replicate_succ (n:=L.length)]
  rw [rankedFees,published,h.noOwner]
  dsimp only
  rw [more_paid _ p v,h.fees _ k L sub,ending,if_pos (h.low p.paid.1),credit_nil,rendered,List.map_replicate,
    Nat.sub_add_cancel a]
  have e0 := name_index r
  rw [←e0];rfl

def exposed (A : Table) (i : ℕ) := headAt A i ::
  (publicSites (Forest.fees original A) A i (priceStop A)).map (headAt A)

theorem Plain.exposed_eq (h : Plain A) (o : A.Ordered) (z : 2 < i) (b : i < A.n) :
    exposed A i = tape A (headAt A) i := by
  have r := block o b
  have l := r.nonempty
  have k : publicSites (Forest.fees original A) A i (priceStop A) = List.range' (i+1) (endpoint A i-(i+1)) := by
    apply List.Pairwise.eq_of_mem_iff ((List.pairwise_lt_range.filter _).filter _)
      (List.pairwise_lt_range' 1)
    intro j
    change j ∈ publicSites (Forest.fees original A) A i (priceStop A) ↔ _
    rw [publicSites,List.mem_filter,mem_sites,List.mem_range'_1,decide_eq_true_eq]
    have y := r.bound
    constructor
    · rintro ⟨⟨_,v⟩,_⟩;have := (r.span _).mp v;omega
    intro t
    exact ⟨⟨by omega,(r.span _).mpr (by omega)⟩,(h.one (by omega) (by omega)).1,h.shown j i _ _⟩
  rw [exposed,k,tape,show endpoint A i-i=endpoint A i-(i+1)+1 by omega,List.range'_succ,List.map_cons]

def Displayed (A : Table) := ∀ ⦃x y m⦄, 2 ≤ m → OY.Direct A m x → OY.Direct A m y →
  endpoint A x = y → exposed A y ≤ exposed A x

theorem plain_order (s : Anchors A) (o : A.Ordered) (h : Plain A) (a : Displayed A) : TreeOrder A := by
  apply bare_order s o (h.bare s o)
  intro x y m l p q e
  have t := a l p q e
  rw [h.exposed_eq o (l.trans_lt p.1.left) (Table.bound p.1.choose_spec),
      h.exposed_eq o (l.trans_lt q.1.left) (Table.bound q.1.choose_spec)] at t
  exact t
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree

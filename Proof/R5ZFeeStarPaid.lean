import R5ZFeeStarProject
/-! 将真实逐行 `Receipts.paid` 在最后一笔正次以前拆开。
    末高的转交可更换实父，故保留整串作为后缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY OY.Projection OY.Physical Fee OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
open Classical
variable {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
  {A B : Table} {q d x i m : ℕ} {h H : Addr} {a b : Row} {X : List ℕ}
  {ok : Addr → Prop} {f : α → β}

def posted (M : Sheet α) (A : Table) (x : ℕ) : Ledger α := fun a =>
  if LastPaid A x a.2 a.1 then
    if a.1.deg = 0 then [M.settleLow A x a.1] else []
  else [M.nominal A x a.2 a.1]

def ending (R : Receipts α) (x m : ℕ) (H : Addr) :=
  if H.deg = 0 then [] else R.owed x m H

theorem row_head (p : Head (col A x) ok x i h) {L : List Row}
    (o : (a::L).Pairwise Asc) (k : ∀ u : Row, u ∈ a::L ↔ ok u.1 ∧ Pays (col A x) u.1 u.2) :
    a = (h,i) ∧ ∀ u : Row, u ∈ L ↔ (ok u.1 ∧ h < u.1) ∧ Pays (col A x) u.1 u.2 := by
  obtain ⟨v,_⟩ := p.first (A.fits x) le_rfl
  have y := (k a).mp List.mem_cons_self
  have r : (h,i) ∈ a::L := (k _).mpr ⟨p.allow,v⟩
  have z := (List.pairwise_cons.mp o).1
  have eq := (List.mem_cons.mp r).resolve_right fun e =>
    (z _ e).not_ge ((p.first (A.fits x) le_rfl).2 y.1 y.2)
  subst a
  refine ⟨rfl,fun u => ?_⟩
  constructor
  · intro e
    have t := (k u).mp (List.mem_cons_of_mem _ e)
    exact ⟨⟨t.1,z _ e⟩,t.2⟩
  rintro ⟨⟨g,t⟩,e⟩
  exact (List.mem_cons.mp ((k _).mpr ⟨g,e⟩)).resolve_left (fun a => t.ne (congrArg Prod.fst a).symm)

theorem pay_split (R : Receipts α) (p : LastPaid A x m H) (t : Trace (col A x) x ok X)
    (w : ok H) (L : List Row) (s : L.map Prod.snd = X) (o : L.Pairwise Asc)
    (k : ∀ u : Row, u ∈ L ↔ ok u.1 ∧ Pays (col A x) u.1 u.2) :
    R.paid A x ok X = credit (account (posted R.toSheet A x) mark L) (ending R x m H) := by
  induction t generalizing L with
  | nil e => exact (e (Table.lt p.paid.1) w p.paid.1).elim
  | @cons ok i h X a _ ih =>
    cases L with
    | nil => contradiction
    | cons b L =>
      obtain ⟨rfl,y⟩ := row_head a o k
      have r := head_pick (A.fits x) a
      have u := (List.cons.inj s).2
      rcases (p.high a.bit).eq_or_lt with e|e
      · subst h
        have eq := le_antisymm (p.paid.2 a.bit) (a.last (Table.lt p.paid.1) w p.paid.1)
        subst i
        have z : L = [] := List.eq_nil_iff_forall_not_mem.mpr (fun b e =>
          ((y b).mp e).1.2.not_ge (p.high ((y b).mp e).2.1))
        subst L
        simp only [List.map_nil] at u
        subst X
        rw [Receipts.paid_last _ r]
        by_cases t : H.deg = 0 <;>
          simp [account,posted,p,t,ending,Receipts.final,reduce]
      have ne : X ≠ [] := by
        rw [← u,ne_eq,List.map_eq_nil_iff]
        exact List.ne_nil_of_mem ((y (H,m)).mpr ⟨⟨w,e⟩,p.paid⟩)
      have n : ¬ LastPaid A x i h := fun v => e.not_ge (v.high p.paid.1)
      rw [Receipts.paid_step _ r ne,ih ⟨w,e⟩ L u (List.pairwise_cons.mp o).2 y]
      simp only [account,List.flatMap_cons,posted,n,if_false,List.map_cons,List.map_nil,
        List.singleton_append,reduce,credit_assoc (show OY.Desc [mark i (R.nominal A x i h)] by simp [OY.Desc])]

theorem paid_eq (R : Receipts α) (p : LastPaid A x m H) :
    R.paid A x (fun _ => True) (parents A x) =
      credit (column A x (posted R.toSheet A x)) (ending R x m H) := by
  rw [column,native]
  exact pay_split R p (parents_spec A x) trivial _ (rows_parents A x) (rows_asc A x)
    (fun _ => mem_rows.trans (and_iff_right trivial).symm)

theorem peak_iff (c : CopyAt A B q d x) :
    LastPaid B (x+d) (push q d m) (H.map (push q d)) ↔ LastPaid A x m H := by
  have up := shiftMono q d
  constructor
  · intro p
    refine ⟨(c.pay _ _).mp p.paid,?_⟩
    intro i g z
    obtain ⟨j,_,k,t⟩ := last_on (P:=col A x g) ⟨_,Table.lt z,z⟩
    exact up.le_iff_le.mp (p.high ((c.pay g j).mpr ⟨k,fun ⦃_⦄ y => t _ (Table.lt y) y⟩).1)
  intro p
  refine ⟨(c.pay _ _).mpr p.paid,?_⟩
  intro i g z
  obtain ⟨j,_,k,t⟩ := last_on (P:=col B (x+d) g) ⟨_,Table.lt z,z⟩
  obtain ⟨_,_,y,_,_,r⟩ := (c.extra g j).mp ⟨k,fun ⦃_⦄ y => t _ (Table.lt y) y⟩
  exact r.cap.trans (up.monotone (p.high y.1))

end R5Z.Failure.FeeStar

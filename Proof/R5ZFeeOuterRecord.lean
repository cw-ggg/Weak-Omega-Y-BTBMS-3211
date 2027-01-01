import R5ZFailureNative
import Mathlib.Data.Finset.Sort
/-! §11.3. 一列的严格记录按实父从晚到早排列，第一处不同给出原生反列序。 -/
set_option autoImplicit false
namespace R5Z.Outer
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
open OY
variable {A B : Table} {x p d n : ℕ}

abbrev Item := Lex (ℕ × Addr)

def entry (i : ℕ) (h : Addr) : Item := toLex (i,h)

theorem finite_records (A : Table) (x : ℕ) :
    {a : Item | RecAt (col A x) (ofLex a).2 (ofLex a).1}.Finite := by
  apply (((Set.finite_Iio x).prod (A.finite x)).image toLex).subset
  intro a r
  exact ⟨ofLex a,⟨Table.lt r.bit,_,r.bit⟩,rfl⟩

noncomputable def records (A : Table) (x : ℕ) : List Item :=
  (finite_records A x).toFinset.sort (· ≥ ·)

theorem has (a : Item) : a ∈ records A x ↔ RecAt (col A x) (ofLex a).2 (ofLex a).1 := by
  rw [records,Finset.mem_sort,Set.Finite.mem_toFinset];rfl

theorem sorted (A : Table) (x : ℕ) : (records A x).Pairwise (· > ·) :=
  (Finset.sortedGT_sort _).pairwise

theorem sorted_lt {α : Type} [LinearOrder α] {u v : List α} {a : α}
    (l : u.Pairwise (· > ·)) (r : v.Pairwise (· > ·)) (b : a ∉ u) (c : a ∈ v)
    (m : ∀ z ∈ u, a < z → z ∈ v) : u < v := by
  induction u generalizing v with
  | nil => cases v with
    | nil => contradiction
    | cons => exact List.nil_lt_cons _ _
  | cons i u ih =>
    obtain ⟨j,v,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem c)
    obtain ⟨e,l⟩ := List.pairwise_cons.mp l
    obtain ⟨f,rt⟩ := List.pairwise_cons.mp r
    have aj : a ≤ j := (List.mem_cons.mp c).elim le_of_eq (fun t => (f a t).le)
    rw [List.cons_lt_cons_iff]
    rcases lt_trichotomy i j with h|rfl|h
    · exact .inl h
    · have ne : a ≠ i := fun h => b (List.mem_cons.mpr (.inl h))
      exact .inr ⟨rfl,ih l rt (fun y => b (.tail _ y)) ((List.mem_cons.mp c).resolve_left ne)
        (fun z t k => (List.mem_cons.mp (m z (.tail _ t) k)).resolve_left (e z t).ne)⟩
    exact ((List.mem_cons.mp (m i (.head _) (aj.trans_lt h))).elim h.ne' (fun t => h.not_gt (f i t))).elim

theorem record_lt (s : A.Same B x) (e : Earlier (col A x) (col B x) x) :
    records A x < records B x := by
  obtain ⟨i,h,l,b,a,w⟩ := e.witness
  obtain ⟨g,t,m⟩ := max_on (s:={z | B z i x})
    ((B.finite x).subset fun _ y => ⟨_,y⟩) ⟨h,b⟩
  have hg : h ≤ g := m _ b
  have rr : RecAt (col B x) g i := by
    refine ⟨t,fun ⦃z⦄ y => m z y,?_⟩
    intro j z k y
    have u := Table.lt y
    by_contra! q
    have d := hg.trans q
    exact a ((Table.branch ((w j k u z).mpr y) k d).mpr
      ((s u).mpr ((Table.branch y k d).mp b)))
  have lo : Loc A i h := by
    have f := Table.loc b
    exact ⟨f.valid, f.atCol.imp (fun y => (s l).mpr y) (by
      rintro ⟨P,d,hp,r⟩; exact ⟨P,d,hp,r.imp id (fun y => (s l).mpr y)⟩)⟩
  have low : ∀ z, A z i x → z < h := fun z y => lt_of_not_ge fun k => a (Table.lower y lo k)
  apply sorted_lt (a:=entry i g) (sorted _ _) (sorted _ _)
  · exact fun y => (low _ ((has _).mp y).bit).not_ge hg
  · exact (has _).mpr rr
  intro z y k
  have r := (has _).mp y
  rcases Prod.Lex.lt_iff.mp k with u|⟨u,v⟩
  · have f := w _ u (Table.lt r.bit)
    exact (has _).mpr ⟨(f _).mp r.bit,fun ⦃_⦄ y => r.top ((f _).mpr y),
      fun ⦃_ _⦄ q t => r.later q ((w _ (u.trans q) (Table.lt t) _).mpr t)⟩
  · change i = (ofLex z).1 at u
    exact (low _ (u.symm ▸ r.bit : A (ofLex z).2 i x)).not_ge (hg.trans v.le) |>.elim

theorem record_eq (s : Agree (col A x) (col B x) x) : records A x = records B x := by
  have e : col A x = col B x := by
    apply column_eq
    intro h i
    exact ⟨fun t => (s (Table.lt t)).mp t,fun t => (s (Table.lt t)).mpr t⟩
  exact (sorted _ _).eq_of_mem_iff (sorted _ _) (by intro a;rw [has,has,e])
def moved (p d : ℕ) (a : Item) : Item :=
  entry (push p d (ofLex a).1) ((ofLex a).2.map (push p d))

theorem moved_strict (p d : ℕ) : StrictMono (moved p d) := by
  intro a b t
  apply Prod.Lex.lt_iff.mpr
  rcases Prod.Lex.lt_iff.mp t with y|⟨y,h⟩
  · exact .inl (pushMono p d y)
  · exact .inr ⟨congrArg (push p d) y,Addr.strict (pushMono p d) h⟩

theorem record_slide (s : A.Slide B p d n) (l : p < x) (t : x < n) :
    records B (x+d) = (records A x).map (moved p d) := by
  apply (sorted _ _).eq_of_mem_iff
  · rw [List.pairwise_map]
    exact (sorted _ _).imp fun w => moved_strict p d w
  intro a
  rw [has,← push_right l.le,slide_records s t l,List.mem_map]
  constructor
  · rintro ⟨i,h,r,e,g⟩
    exact ⟨entry i h,(has _).mpr r,congrArg toLex (Prod.ext e.symm g.symm)⟩
  · rintro ⟨b,u,rfl⟩
    exact ⟨_,_,(has _).mp u,rfl,rfl⟩

end R5Z.Outer

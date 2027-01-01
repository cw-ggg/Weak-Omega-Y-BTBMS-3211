import R5ZSiteSweepEdge

/-! 实头段的内部序号，区别于整个原生 ε 端点的秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZSiteSweep
open R5Z.Cantor R5Z.Cantor.Queries
open Ordinal hiding zero
open scoped Ordinal
variable {α : Type} [LinearOrder α] {N : Names α} {H S : α → Prop}
  {A : LiftRun α} {d e m : α} {w u : List α}

noncomputable def power (A : LiftRun α) (N : Names α) (d : α) : Ordinal.{0} :=
  match A.site.tree d with
  | .node _ (.tail x) _ => N.score x
  | _ => 0

noncomputable def total (A : LiftRun α) (N : Names α) (w : List α) : Ordinal.{0} :=
  (w.map fun d => ω ^ power A N d).sum

noncomputable def index (A : LiftRun α) (N : Names α) (d : α) : Ordinal.{0} :=
  total A N (((A.raise d).map Prod.snd).getD [])

namespace Line
variable (a : Line A N H S m)

omit [LinearOrder α] in
theorem exp_eq {x : N.point} (v : At A N S m d x) : power A N d = N.rank x := by
  rw [power,v.2];exact N.read _

include a

theorem lt (v : Low A N S m d) (t : Low A N S m e) : d < e ↔ power A N d < power A N e := by
  obtain ⟨_,i,_⟩ := v;obtain ⟨_,j,_⟩ := t
  rw [exp_eq i,exp_eq j,a.order i j]

theorem all_powers {o : Ordinal.{0}} (k : o < Small.score 0) :
    ∃ d, Low A N S m d ∧ power A N d = o := by
  have f : Fixed N (A.site.c.tag 0) := by rw [Fixed,a.src.ready.tag];exact Small.epsilon 0
  obtain ⟨x,p,_⟩ := N.fixed f
  have l : N.rank x = Small.score 0 := by rw [←N.read,p,a.src.ready.tag]
  obtain ⟨y,t⟩ := N.initial x o (k.le.trans l.ge)
  obtain ⟨d,i⟩ := a.make y
  exact ⟨_,⟨_,i,t.trans_lt k⟩,(exp_eq i).trans t⟩

omit a [LinearOrder α] in
theorem upper {o : Ordinal.{0}} (h : ∀ d ∈ w, power A N d < o) : total A N w < ω ^ o := by
  induction w with
  | nil => exact opow_pos _ omega0_pos
  | cons d w ih =>
    exact isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr (h d (.head _)))
      (ih fun _ j => h _ (.tail _ j))

theorem inc (v : OrderedWord (Low A N S m) w) (t : OrderedWord (Low A N S m) u)
    (l : w < u) : total A N w < total A N u := by
  change List.Lex (· < ·) w u at l
  induction l with
  | nil => exact (opow_pos _ omega0_pos).trans_le le_self_add
  | @rel d w e u h =>
    apply lt_of_lt_of_le _ (show ω ^ power A N e ≤ total A N (e::u) from le_self_add)
    apply upper
    intro x i
    apply (a.lt (v.1 _ i) (t.1 _ (.head _))).mp
    rcases List.mem_cons.mp i with rfl|j
    · exact h
    exact ((List.pairwise_cons.mp v.2).1 _ j).trans_lt h
  | cons _ ih =>
    simp only [total,List.map_cons,List.sum_cons]
    exact add_lt_add_right (ih ⟨fun _ m => v.1 _ (.tail _ m),(List.pairwise_cons.mp v.2).2⟩
      ⟨fun _ m => t.1 _ (.tail _ m),(List.pairwise_cons.mp t.2).2⟩) _

theorem represent {t : Form Weak.Word} (v : Normal Y.score t) (l : val Y.score t < Small.score 0) :
    ∃ w, OrderedWord (Low A N S m) w ∧ total A N w = val Y.score t ∧
      ∀ d ∈ w, ∃ p ∈ parts t, power A N d = val Y.score p := by
  induction v with
  | empty => exact ⟨[],⟨by simp,.nil⟩,rfl,by simp⟩
  | leaf g => exact (l.not_ge (OneY.PairPTO.epsilonAbove_le (R5ZFan.fixed_gt g) g)).elim
  | @add e t h k b j _ ih =>
    have z := (Normal.add h k b j).smaller
    obtain ⟨d,p,q⟩ := a.all_powers (z.1.trans l)
    obtain ⟨w,i,o,r⟩ := ih (z.2.trans l)
    refine ⟨d::w,⟨List.forall_mem_cons.mpr ⟨p,i.1⟩,List.pairwise_cons.mpr ⟨?_,i.2⟩⟩,?_,?_⟩
    · intro x m
      obtain ⟨u,g,y⟩ := r x m
      exact le_of_not_gt (fun l => (b _ g).not_gt (q ▸ y ▸ (a.lt p (i.1 x m)).mp l))
    · change ω ^ power A N d + total A N w = _;rw [q,o];rfl
    intro x m
    rcases List.mem_cons.mp m with rfl|g
    · exact ⟨e,.head _,q⟩
    obtain ⟨u,j,y⟩ := r _ g
    exact ⟨u,.tail _ j,y⟩

variable (b : Image A H S)
include b

omit a b in
theorem bound (v : Sweep A H (Low A N S m) d) : index A N d < Small.score 0 := by
  obtain ⟨_,w,k,i⟩ := v
  rw [index,k,Option.map_some,Option.getD_some]
  refine (upper ?_).trans_eq (Small.epsilon 0)
  intro x l;obtain ⟨_,u,h⟩ := i.1 x l;exact (exp_eq u).trans_lt h

theorem strict (v : Sweep A H (Low A N S m) d) (t : Sweep A H (Low A N S m) e)
    (l : d < e) : index A N d < index A N e := by
  obtain ⟨u,w,k,i⟩ := v;obtain ⟨j,z,p,q⟩ := t
  rw [index,index,k,p];exact a.inc i q ((b.compare _ _ u j _ _ _ k p).mp l)

theorem onto {o : Ordinal.{0}} (k : o < Small.score 0) :
    ∃ d, Sweep A H (Low A N S m) d ∧ index A N d = o := by
  obtain ⟨x,_,l⟩ := Small.nativeY 0
  obtain ⟨y,r⟩ := Y.initial x o (k.le.trans l.ge)
  obtain ⟨h,t⟩ := Codec.words_ok.read y
  obtain ⟨w,i,j,_⟩ := a.represent h ((t.trans r).trans_lt k)
  obtain ⟨d,v,e⟩ := b.make a.free i
  exact ⟨d,v,by rw [index,e];exact j.trans (t.trans r)⟩

noncomputable def iso : {d // Sweep A H (Low A N S m) d} ≃o Set.Iio (Small.score 0) :=
  let f : {d // Sweep A H (Low A N S m) d} → Set.Iio (Small.score 0) :=
    fun d => ⟨index A N d.val,bound d.property⟩
  let l : StrictMono f := fun x y i => a.strict b x.property y.property i
  OrderIso.ofRelIsoLT (RelIso.mk (Equiv.ofBijective f ⟨l.injective,by
    intro x;obtain ⟨d,v,e⟩ := a.onto b x.property;exact ⟨⟨d,v⟩,Subtype.ext e⟩⟩) l.lt_iff_lt)
end Line
end R5ZSiteSweep

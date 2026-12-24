import R5WSeedBlocks
import R5WChooseTrace

/-! Old support for all closed addresses, using a single enumeration
per original word. The list need not be sorted or deduplicated. -/
set_option autoImplicit false
namespace R5WSeed
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
open BoundedDef HeadClock R4Forest R5WDescent R5WCode R5WRead
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U L J : Type} {V : ℕ → U → U → Prop} {H : HeadData V} [LinearOrder L]
  {C : Table (Old V) Unit L J} {d : Num V → Num V}

/-- Enumerate all closed records in one word, including the interior ones.
Only the range of the enumeration is used. -/
structure Addresses (H : HeadData V) (d : Num V → Num V) (member : Old V → Prop) where
  rows : Num V → Old V
  graph : Old V → Old V → Prop
  form : Rule V graph
  read : ∀ i y, graph (OldInduction.old H (d i)) y ↔ rows i = y
  cover : ∀ x, member x ↔ ∃ i j, At H (rows i) j x

variable {member : Old V → Prop}

theorem Addresses.range (w : Addresses H d member)
    (ad : Admissible H (OldInduction.old H ∘ d)) :
    ∃ b : Old V, ∀ x, Mem (part V) x b ↔ member x := by
  obtain ⟨g,r⟩ := w.form.map (r := w.rows) ad w.read
  obtain ⟨s,l⟩ := Image.double H.model g g
  obtain ⟨b,v⟩ := values H s
  obtain ⟨c,u⟩ := values H b
  have bound (i j x) (a : At H (w.rows i) j x) : Mem (part V) x c :=
    u _ _ _ (v _ _ _ ((l g).mpr (.inl rfl)) ((r.2 i _).mpr rfl)) a
  let q := bounded 8 6 (.ex 9 (.and (Graph.entry 7 8 9) (bounded 10 6 (Graph.entry 9 10 0))))
  have m : Matrix false q := .bd _ _ (by decide) (.exists' _ rfl
    (.both (Pure.entry_matrix _ _ _) (.bd _ _ (by decide) (Pure.entry_matrix _ _ _))))
  have fr : ¬q.free false 2 := by
    have h1 := Pure.entry_slots 7 8 9 2
    have h2 := Pure.entry_slots 9 10 0 2
    simp only [q,bounded,bel,free]
    grind
  let σ := update (update (fun _ => c) 6 (NatPlus.wObj H)) 7 g
  obtain ⟨a,t⟩ := H.model.separate q m fr σ (fun _ _ => False)
  refine ⟨a,fun x => ?_⟩
  rw [t,w.cover]
  simp (disch := decide) only [q,σ,bounded,bel,Real,Graph.entry_real,update_of_ne,update_self]
  constructor
  · rintro ⟨_,i,mi,y,e,j,mj,f⟩
    obtain ⟨k,rfl⟩ := NatPlus.numbers H _ mi
    obtain ⟨n,rfl⟩ := NatPlus.numbers H _ mj
    obtain rfl := (r.2 k _).mp e
    exact ⟨k,n,f⟩
  rintro ⟨i,j,e⟩
  exact ⟨bound _ _ _ e,_,NatPlus.mem H i,_,(r.2 i _).mpr rfl,_,NatPlus.mem H j,e⟩

/-- The actual square, with no extraneous edges. -/
theorem restrict_graph (H : HeadData V) (b r : Old V) : ∃ g : Old V, ∀ x y,
    Graph.Entry (part V) g x y ↔ Mem (part V) x b ∧ Mem (part V) y b ∧
      Graph.Entry (part V) r x y := by
  obtain ⟨s,p⟩ := TestGraphs.product H.model b b
  obtain ⟨g,t⟩ := H.model.separate (bel 0 5) (.mem _ _) (by simp [bel,free])
    (update (fun _ => s) 5 r) (fun _ _ => False)
  simp (disch := decide) only [Real,bel,update_self,update_of_ne] at t
  refine ⟨g,fun x y => ?_⟩
  constructor
  · rintro ⟨z,m,q⟩
    obtain ⟨e,f⟩ := (t z).mp m
    obtain ⟨_,i,_,j,k⟩ := (p z).mp e
    obtain ⟨rfl,rfl⟩ := k.injective q
    exact ⟨i,j,z,f,q⟩
  rintro ⟨i,j,z,e,q⟩
  exact ⟨z,(t z).mpr ⟨(p z).mpr ⟨_,i,_,j,q⟩,e⟩,q⟩

/-- Exact old support for membership and the restricted edge. -/
structure ClosedGraph (V : ℕ → U → U → Prop) (C : Table (Old V) Unit L J) where
  domain : Old V
  relation : Old V
  inside : ∀ x, Mem (part V) x domain ↔ C.member x
  edge : ∀ x y, Graph.Entry (part V) relation x y ↔ C.member x ∧ C.member y ∧ C.key y < C.key x

/-- Read a comparison formula only at actual closed records. -/
structure OnClosed (V : ℕ → U → U → Prop) (member : Old V → Prop)
    (P : Old V → Old V → Prop) where
  pred : Old V → Old V → Prop
  form : Rule V pred
  read : ∀ x y, member x → member y → (pred x y ↔ P x y)

variable {P : Old V → Old V → Prop}

theorem OnClosed.square (q : OnClosed V member P) (H : HeadData V)
    {b : Old V} (hit : ∀ x, Mem (part V) x b ↔ member x) :
    ∃ r : Old V, ∀ x y, Graph.Entry (part V) r x y ↔ member x ∧ member y ∧ P x y := by
  obtain ⟨f,t⟩ := q.form.square H b
  obtain ⟨r,e⟩ := restrict_graph H b f
  refine ⟨r,fun x y => ?_⟩
  rw [e,hit,hit]
  exact and_congr_right fun l => and_congr_right fun m =>
    (t _ _ ((hit _).mpr l) ((hit _).mpr m)).trans (q.read x y l m)

theorem Addresses.compile (w : Addresses H d C.member)
    (ad : Admissible H (OldInduction.old H ∘ d))
    (cmp : OnClosed V C.member (fun x y => C.key y < C.key x)) (p : Ranking H)
    (rank : OnClosed V C.member (fun x y => p.rank x ≤ p.rank y)) :
    Nonempty (ClosedGraph V C) ∧ ∃ r : Old V, ∀ x y, C.member x → C.member y →
      (Graph.Entry (part V) r x y ↔ p.rank x ≤ p.rank y) := by
  obtain ⟨s,hit⟩ := w.range ad
  obtain ⟨r,edge⟩ := cmp.square H hit
  obtain ⟨t,prio⟩ := rank.square H hit
  exact ⟨⟨⟨s,r,hit,edge⟩⟩,t,fun x y l m => (prio _ _).trans
    ((and_iff_right l).trans (and_iff_right m))⟩

#print axioms Addresses.compile
end R5WSeed

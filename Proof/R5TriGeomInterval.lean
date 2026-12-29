import R5TriGeomSeam

/-! The middle interval of a first block, without any enumeration of the full
column. Its leaves are indexed from zero within one old source cell. -/
namespace R5TriGeom
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
variable {X : Diagram} {k : Block} {a b c d x y : ℕ}

theorem first_cell (h : AtBlock k) (first : k.m=0) (e : Cell k.C a b x) : k.φ a=x := by
  have low : k.A≤a := by
    obtain ⟨i,l,rfl,_,_⟩ := e
    exact h.ctrl.mono (Nat.zero_le _) (Nat.lt_trans (Nat.lt_of_succ_lt l) h.ctrl.within)
  have hi : a<k.P := (e.lt h.ctrl).trans_le (e.le h.ctrl)
  have v : shiftPt k.X a=x := e.mate h.ctrl
  rw [Block.φ,h.siteMid low hi (List.mem_of_mem_take (e.left h.ctrl)),v,first]
  rfl

theorem middle_edge (h : AtBlock k) (first : k.m=0) (e : Cell k.C a b x)
    (e' : Cell k.C b c y) (g : Qedge k.X.dropLast x y) :
    width k b=0 ∧ Qedge (out k) (k.φ a) (k.φ b) := by
  rw [Exact.width_eq ((Exact.control h).cell e),first_cell h first e,first_cell h first e']
  exact ⟨by rw [(g.lift h.retained).inner];rfl, g.lift h.retained⟩

variable {α : Type*} {P : α → Prop} {A B idx : α → ℕ} {s t z : α}

/-- Data on a single old target interval, with the previous-leaf recursion
used by the ordered partition. No new-diagram fields occur here. -/
structure Pairs (X : Diagram) (P : α → Prop) (A B idx : α → ℕ) (s z : α) : Prop where
  zero : idx s=0
  last : P z
  edge : ∀ t, P t → Qedge X (A t) (B t)
  prev : ∀ t, P t → t=s ∨ ∃ u, P u ∧ idx t=idx u+1 ∧ Qedge X (B u) (A t)
  along : ∀ t, P t → Under X (B t) (B z)

namespace Pairs
variable (p : Pairs X P A B idx s z)
include p

theorem road {t : α} {Y : Diagram} (sub : X <+: Y) (q : P t) :
    ∃ l, Road Y (A s) l (B t) ∧ l.length=2*idx t := by
  rcases p.prev _ q with rfl|⟨u,e,succ,edge⟩
  · exact ⟨[],.last ((p.edge _ q).lift sub),by rw [p.zero];rfl⟩
  obtain ⟨l,chain,len⟩ := road sub e
  refine ⟨_,(chain.more (edge.lift sub)).more ((p.edge _ q).lift sub),?_⟩
  simp only [List.length_append,List.length_singleton,len,succ];omega
termination_by idx t
decreasing_by omega

theorem point {Y : Diagram} (sub : X <+: Y) (q : P t) :
    let arc := pathAt (A s) (inner Y (A s) (B z)) (B z)
    arc (2*idx t)=A t ∧ arc (2*idx t+1)=B t := by
  obtain ⟨l,u,len⟩ := p.road sub p.last
  obtain ⟨m,w,num⟩ := p.road sub q
  have g : Track Y (pathAt (A s) l (B z)) (l.length+1) :=
    ⟨fun _ lt => u.each (Nat.le_of_lt_succ lt)⟩
  have f : Track Y (pathAt (A s) m (B t)) (m.length+1) :=
    ⟨fun _ lt => w.each (Nat.le_of_lt_succ lt)⟩
  obtain ⟨i,j,eq⟩ := g.index (x:=B t) (by rw [pathEnd];exact (p.along _ q).extend sub)
    (by rw [pathZero];exact w.ends.1.le)
  have pos := (g.slice j).same_index f (by rw [pathZero,pathZero]) (eq.trans pathEnd.symm)
  rw [pos,num] at eq j
  have a := (g.edge (2*idx t) j).father
  rw [eq,((p.edge _ q).lift sub).father] at a
  dsimp only
  rw [inner,u.inside_eq le_rfl]
  exact ⟨a.symm,eq⟩

theorem retained {Y : Diagram} (sub : Y <+: X) (hi : B z≤Y.length) :
    Pairs Y P A B idx s z := by
  refine ⟨p.zero,p.last,fun t q => (p.edge _ q).initial sub ((p.along _ q).le.trans hi),?_,
    fun t q => (p.along t q).trim sub hi⟩
  intro t q
  rcases p.prev _ q with eq|⟨u,r,l,e⟩
  · exact .inl eq
  exact .inr ⟨u,r,l,e.initial sub ((p.edge _ q).lt.le.trans ((p.along _ q).le.trans hi))⟩

theorem segment (h : AtBlock k) (first : k.m=0) (sub : X <+: out k)
    (left : Cell k.C a b (A s)) (right : Cell k.C b c (B z)) :
    width k b=2*idx z ∧ ∀ t, P t →
      let arc := pathAt (k.φ a) (inner (out k) (k.φ a) (k.φ b)) (k.φ b)
      arc (2*idx t)=A t ∧ arc (2*idx t+1)=B t := by
  rw [Exact.width_eq ((Exact.control h).cell left),first_cell h first left,first_cell h first right]
  obtain ⟨l,u,len⟩ := p.road sub p.last
  exact ⟨by rw [inner,u.inside_eq le_rfl];exact len,fun _ q => p.point sub q⟩

end Pairs
end R5TriGeom

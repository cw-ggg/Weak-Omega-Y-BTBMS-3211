import R5ZRaiseHighYPacket
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZRaiseHighY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5ZRaisedY R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameYFull R5ZTreeY R5ZRaiseGridY R5ZRaisedInsideY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a l : ℕ} {f g : ℕ → ℕ}
variable {w z pre post tail : Word} {ds : Blocks} {book : Books}

/-- 所有真正用到的高名，含同一片内的深层头。 -/
def Below (b : Books) (w : Word) := ∀ f ∈ b.high, f < w

def Children (w : Word) := ∀ p ∈ packets (atHead true w), ∀ d ∈ p.1, d < w

theorem below_child (h : Internal z) (b : HeadShape w) (l : treeHead z < w) : z < w := by
  obtain ⟨a,d,v,e⟩ := R5ZTreeY.decompose h
  have k := head_lt (v:=[]) a.2 b (raw_ok d v).2.1 l
  rwa [List.append_nil,←e] at k

theorem bound_iff {bs : Blocks} (p : Candidate book bs w) : Below book w ↔ Children w := by
  constructor
  · intro k t m d j
    obtain ⟨g,a,_⟩ := p.packets_ok t m
    apply below_child (a _ j) p.shape
    exact k _ ((p.covers.high _).mpr (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem m,g.heads j⟩))
  intro k f m
  obtain ⟨t,x,y⟩ := List.mem_flatMap.mp ((p.covers.high _).mp m)
  obtain ⟨q,a,rfl⟩ := List.mem_map.mp x
  obtain ⟨g,v,s⟩ := p.packets_ok q a
  exact g.head_lt (g.ordered v s).1 (k q a) f y

theorem paid_data (o : Tables book) (p : Paid book (ds,z) w) (k : Below book tail) (h : HeadShape tail) :
    LettersOK ds ∧ Letter.Sorted ds ∧ ∀ d ∈ ds, d < tail := by
  obtain ⟨g,_,_,_,m,v,_⟩ := p
  obtain ⟨a,l⟩ := g.ordered_iff.mp ((o.order.ordered m).mpr v)
  exact ⟨a,l,fun _ d => below_child (a _ d) h (k _ (head_subset o m (g.heads d)))⟩
end R5ZRaiseHighY

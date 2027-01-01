import R5ZRaisedBTPrice
set_option maxHeartbeats 1800000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial (paintAll paint_high)
variable {R : Layer → Forest → Prop} {s t : Forward} {f : ℕ → ℕ} {n p : ℕ}
  {cs ds : List Column} {d y : Forest}

def Outer (cs : List Column) := ∀ c ∈ cs, c ≠ [] ∧ trigger true c ≠ some 1

theorem outer (h : RealHead d) : Outer d.cols.tail := by
  intro c m
  constructor
  · rintro rfl;have a := h.1.1.2 _ m;contradiction
  intro g;rcases trigger_iff.mp g with rfl|⟨_,rfl⟩
  · exact h.2.1 m
  exact h.2.2 m

theorem Align.outer (a : Align R s t f n cs ds) (w : Link s t f) (l : Live s 1)
    (z : f 1 = 0) (h : Outer cs) : ∀ c ∈ ds, c ≠ [] ∧ c ≠ lowRoot := by
  induction a with
  | nil => simp
  | @keep s t f n cs ds es _ k _ _ _ _ ih =>
    refine List.forall_mem_cons.mpr ⟨⟨?_,?_⟩,ih (w.push _) (l.append _) ?_ (fun _ m => h _ (.tail _ m))⟩
    · have ne := (h _ (.head _)).1;cases es <;> simp_all [src,dst]
    · intro e;rw [e] at k;contradiction
    rw [extend,if_pos l.lt,z]
  | @gap s t f n cs ds p c xs ys x g k _ _ _ _ _ ih =>
    have b : 1 < p := by
      have ne : p ≠ 1 := by rintro rfl;exact (h _ (.head _)).2 k
      exact lt_of_not_ge fun r => (w.lt _ _ g l (lt_of_le_of_ne r ne)).not_ge (by omega)
    have y := w.lt _ _ l g b
    have a : ∀ d ∈ paintAll t.length (f p) ([]::ys), d ≠ [] ∧ d ≠ lowRoot := by
      intro d m;obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
      have hi := paint_high (w.live g).lt j
      constructor
      · intro e;rw [e] at hi;contradiction
      intro e;rw [e] at hi;have : f p ≤ 0 := of_decide_eq_true hi;omega
    have u := ih (w.skip _ _) (l.append _) z (fun _ m => h _ (.tail _ (List.mem_append_right _ m)))
    intro d m
    rcases List.mem_cons.mp m with rfl|m
    · exact a _ (.head _)
    exact (List.mem_append.mp m).elim (fun j => a _ (.tail _ j)) (u _)

theorem strong (u : RealHead d) (q : y = fullHead (dropBase y)) (a : AtRoot R d y) :
    Strong y ∧ (y = rootBT ↔ d.cols.tail = []) := by
  have w := a.outer start_link ⟨0,rfl⟩ rfl (outer u)
  have f := a.same.empty
  conv_lhs => rw [q]
  refine ⟨⟨⟨by rw [R4Validity.columns];rfl,?_⟩,?_⟩,?_⟩
  · rw [R4Validity.columns,fullHead,Tree.cols,List.map_cons,List.tail_cons]
    intro h;obtain ⟨c,m,e⟩ := List.mem_map.mp h
    exact (w _ m).1 ((R4Validity.col_nil _).mp e)
  · intro m
    rcases List.mem_cons.mp m with k|m
    · contradiction
    exact (w _ m).2 rfl
  rw [← f];constructor
  · intro e;rw [e];rfl
  intro e;rw [q,fullHead,dropBase,Tree.cols,e];rfl

end R5ZRaisedBT

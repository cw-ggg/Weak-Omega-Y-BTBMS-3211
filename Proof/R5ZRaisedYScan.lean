import R5ZRaisedYZones
import R5ZFeeOuterHat
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZRaisedY
open R5Z R5ZZoneYRun
open R5Z.Letter (Word Blocks Pieces)
open R5Z.Outer.Y (State delta hidden advance owner_cons)
open R5Z.Letter.SupportY (owner)
variable {w pre u v t : Word} {ys ds : Blocks} {g : Zones} {m n x : ℕ} {c : State}

theorem high_clear (h : Legal true pre g) (f : Fits g ys) (nz : ∀ y ∈ ys, y ≠ [])
    (b : 5 ∉ pre) (a : Above 6 (render g)) : Above 6 (render (clear g ys)) := by
  induction h generalizing ys with
  | nil => exact a
  | @keep pre g x m _ _ _ ih =>
    rw [render_keep] at a
    rw [Above,List.forall_mem_cons] at a
    exact List.forall_mem_cons.mpr ⟨a.1,ih f nz (by simp [b,ne_of_lt ((by decide : 5 < 6).trans a.1)]) a.2⟩
  | @hole pre g m ds v p o _ _ ih =>
    cases ys with
    | nil => exact False.elim f
    | cons y ys =>
      rw [fits_cons] at f
      rw [render_hole,above_append] at a
      obtain ⟨_,⟨t,k⟩,q,_⟩ := p.data
      have l := a.1 _ (show leading m ds ∈ _ by rw [k];simp)
      have j : m ≠ 5 := by
        obtain ⟨_,u,r,z,_⟩ := List.find?_eq_some_iff_append.mp o
        rintro rfl;apply b;apply List.mem_reverse.mp;rw [z];simp
      change leading m ds ≤ m+2 at q
      have z : 6 ≤ m := by omega
      have r : Valid false m [] y := ⟨by simp [Pieces],fun _ => rfl,f.1,
        fun _ => mt (empty_iff f.1 m).mp (nz _ List.mem_cons_self)⟩
      exact above_append.mpr ⟨fun _ l => z.trans_lt (r.data.1 _ l),
        ih f.2.2 (fun _ l => nz _ (.tail _ l)) (by simp [b,no_five a.1]) a.2⟩

def Scan (c : State) (v : Word) := v.foldr (fun x next s =>
    delta s x ≠ 2 ∧ next (advance s x)) (fun _ => True) c

theorem scan_cons : Scan c (x :: t) ↔ delta c x ≠ 2 ∧ Scan (advance c x) t := Iff.rfl

theorem owner_eq (h : owner pre x = some m) : Outer.Y.owner x pre.reverse = m := by
  unfold owner at h
  generalize pre.reverse = r at h ⊢
  induction r with
  | nil => contradiction
  | cons a r ih =>
    rw [List.find?_cons] at h
    rw [owner_cons]
    by_cases b : a < x
    · simpa [b] using h
    exact (if_neg b).trans (ih (by simpa [b] using h))

theorem hidden_tail (a : Above m t) (l : 0 < m)
    (h : Scan ⟨(pre ++ t).reverse,m⟩ v) : Scan ⟨pre.reverse,m⟩ (t ++ v) := by
  induction t generalizing pre with
  | nil => simpa using h
  | cons x t ih =>
    have k : hidden ⟨pre.reverse,m⟩ x := ⟨l,a _ List.mem_cons_self⟩
    rw [List.cons_append,scan_cons]
    refine ⟨by simp [delta,k],?_⟩
    have e : advance ⟨pre.reverse,m⟩ x = ⟨(pre ++ [x]).reverse,m⟩ := by simp [advance,k]
    rw [e];exact ih (fun _ z => a _ (.tail _ z)) (by simpa using h)

theorem scanned (a : Legal true pre g) (b : Legal false pre g)
    (hi : Above 6 (render g)) (h : ∀ i ∈ (render g).head?, ¬ hidden ⟨pre.reverse,n⟩ i) : Scan ⟨pre.reverse,n⟩ (render g) := by
  induction a generalizing n with
  | nil => trivial
  | @keep pre g x m o l _ ih =>
    cases b with
    | keep _ _ r =>
      have e : delta ⟨pre.reverse,n⟩ x = x - m := by
        rw [delta,if_neg (h x rfl)];exact congrArg (x - ·) (owner_eq o)
      change m+2 < x at l
      have k : advance ⟨pre.reverse,n⟩ x = ⟨(pre ++ [x]).reverse,0⟩ := by
        rw [advance,if_neg (h x rfl),e,if_neg (by omega)];simp
      rw [render_keep,scan_cons,k,e]
      exact ⟨by omega,ih r (fun _ z => hi _ (.tail _ z)) (by simp [Outer.Y.hidden])⟩
  | @hole pre g m ds v p o s _ ih =>
    cases b with
    | hole q _ _ r =>
      obtain rfl := q.plain rfl
      obtain ⟨a,⟨t,k⟩,_⟩ := p.data
      change emit _ = (m+1) :: t at k
      rw [render_hole,k,List.cons_append] at h ⊢
      rw [k] at a r ih
      have d : delta ⟨pre.reverse,n⟩ (m+1) = 1 := by
        rw [delta,if_neg (h _ rfl)]
        change m+1 - Outer.Y.owner (m+1) pre.reverse = 1
        rw [owner_eq (x:=m+1) o];omega
      have e : advance ⟨pre.reverse,n⟩ (m+1) = ⟨(pre ++ [m+1]).reverse,m⟩ := by
        rw [advance,if_neg (h _ rfl),d];simp
      rw [render_hole,above_append,k] at hi
      have y := hi.1 _ List.mem_cons_self
      rw [scan_cons,d,e]
      refine ⟨by decide,hidden_tail (fun _ z => a _ (.tail _ z)) (by omega) ?_⟩
      simp only [List.append_assoc,List.singleton_append]
      exact ih r hi.2 (fun i j p => (s i j).not_gt p.2)

def High (c : State) (v : Word) := Above 7 v ∧ Scan c v

theorem prefix_high (a : Above 7 v) (s : Scan c (v ++ t)) : High c v := by
  refine ⟨a,?_⟩
  induction v generalizing c with
  | nil => trivial
  | cons x v ih =>
    rw [List.cons_append,scan_cons] at s
    exact scan_cons.mpr ⟨s.1,ih (fun _ m => a _ (.tail _ m)) s.2⟩
end R5ZRaisedY

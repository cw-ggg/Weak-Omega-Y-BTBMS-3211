import R5ZFeeStarCurrent
/-! 复制后的直接底父、主发出次和是否还有后行，直接从原生表恢复。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY Fee OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {x q d i n : ℕ} {g h H P : Addr}
local notation "μ" => push q d

theorem below (s : A.Slide B q d n) (l : x < n) (u : q < x) (i : ℕ) :
    B.BelowCol (μ i) (x+d) ↔ A.BelowCol i x := by
  rw [← push_right u.le]
  constructor
  · rintro ⟨g,b⟩
    have t := s.strict.lt_iff_lt.mp (Table.lt b)
    obtain ⟨_,a,e,_⟩ := s.back l t (.last s.strict i) b
    exact ⟨a,e⟩
  rintro ⟨g,b⟩;exact ⟨_,s.carry l b⟩

theorem direct (s : A.Slide B q d n) (l : x < n) (u : q < x) (i : ℕ) :
    Direct B (μ i) (x+d) ↔ Direct A i x := by
  constructor
  · intro e
    exact ⟨(below s l u i).mp e.1,fun ⦃j⦄ a => s.strict.le_iff_le.mp (e.2 ((below s l u j).mpr a))⟩
  intro e
  refine ⟨(below s l u i).mpr e.1,?_⟩
  rintro j ⟨g,y⟩
  rw [← push_right u.le] at y
  obtain ⟨k,t,r⟩ := Span.push_range u (Table.lt y)
  obtain ⟨_,_,b,_⟩ := s.back l t r y
  exact r.cap.trans (s.strict.monotone (e.2 ⟨_,b⟩))

theorem continues (s : A.Slide B q d n) (l : x < n) (u : q < x) (H : Addr) :
    Continued B (x+d) (H.map (μ)) ↔ Continued A x H := by
  rw [← push_right u.le]
  constructor
  · rintro ⟨j,g,w,y⟩
    obtain ⟨k,t,r⟩ := Span.push_range u (Table.lt y)
    obtain ⟨_,_,b,z⟩ := s.back l t r y
    exact ⟨_,_,(Addr.strict s.strict).lt_iff_lt.mp (w.trans_le z),b⟩
  rintro ⟨j,g,w,y⟩
  exact ⟨_,_,Addr.strict s.strict w,s.carry l y⟩

theorem low_move (v : H ≠ .sky) (i : ℕ) :
    low (H.map (μ)) (μ i) = (low H i).map (μ) := by
  cases H with
  | sky => contradiction
  | tip P j t => by_cases e : j < i <;> simp [Fee.low,(pushMono q d).lt_iff_lt,e]

theorem issued_move (s : A.Slide B q d n) (l : x < n) (u : q < x) (v : h ≠ .sky) :
    Issued B (x+d) (h.map (μ)) (H.map (μ)) ↔ Issued A x h H := by
  rw [← push_right u.le,Issued,Addr.q_map v,slide_pays s l u,Addr.deg_map,Issued]
  exact and_congr_right fun p => and_congr_right fun _ => by
    rw [low_move (Table.pos p.1),(Addr.strict s.strict).injective.eq_iff]

theorem issued_back (s : A.Slide B q d n) (l : x < n) (u : q < x) (v : h ≠ .sky)
    (z : h.deg = 0) (b : Issued B (x+d) (h.map (μ)) g) :
    ∃ H, Issued A x h H ∧ g = H.map (μ) := by
  have e : ∃ H : Addr, g = H.map (μ) := by
    cases h with
    | sky => contradiction
    | tip P i t =>
      change t = 0 at z
      subst t
      rw [Addr.map_tip] at b
      rcases issued_cases b with a|a
      · exact ⟨_,a⟩
      exact ⟨P.tip i g.deg,a⟩
  obtain ⟨H,rfl⟩ := e
  exact ⟨_,(issued_move s l u v).mp b,rfl⟩

theorem main_move (s : A.Slide B q d n) (l : x < n) (u : q < x) (v : h ≠ .sky)
    (z : h.deg = 0) : main B (x+d) (h.map (μ)) = (main A x h).map (Addr.map (μ)) := by
  cases e : main A x h with
  | none =>
    cases k : main B (x+d) (h.map (μ)) with
    | none => rfl
    | some g =>
      obtain ⟨a,y,_⟩ := issued_back s l u v z (main_some.mp k).1
      obtain ⟨H,r,t⟩ := issued_max ⟨a,y⟩
      rw [main_some.mpr ⟨r,t⟩] at e;contradiction
  | some H =>
    obtain ⟨a,y⟩ := main_some.mp e
    apply main_some.mpr
    refine ⟨(issued_move s l u v).mpr a,?_⟩
    intro g t
    obtain ⟨_,b,rfl⟩ := issued_back s l u v z t
    exact (Addr.strict s.strict).monotone (y _ b)

theorem same_main (s : A.Same B n) (l : x < n) (h : Addr) : main B x h = main A x h := by
  have e : ∀ g, Issued B x h g ↔ Issued A x h g := by
    intro g;unfold Issued;rw [s.colEq l]
  apply Option.ext
  intro g
  simp only [main_some,e]

theorem same_cover (s : A.Same B n) (l : x < n) (i : ℕ) : cover B i x = cover A i x := by
  have b : ∀ j, B.BelowCol j x ↔ A.BelowCol j x := fun _ => exists_congr fun _ => (s l).symm
  apply Option.ext
  intro j
  simp only [cover_some,Scope,Inside,b]
  apply and_congr_left
  intro t
  have y : j < n := (t.elim Eq.le (fun a => a.left.le)).trans_lt l
  have k : ∀ r, B.BelowCol r j ↔ A.BelowCol r j := fun _ => exists_congr fun _ => (s y).symm
  simp only [Direct,k]
end R5Z.Failure.FeeStar

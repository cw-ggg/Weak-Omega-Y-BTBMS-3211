import R5ZThinChunks

/-! 续接一个 2 不改变不同单块的首差方向，相等时用下一对。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Thin
open OmegaY.Normalization Scale Table R5Series Ordinal
open OmegaY.Expansion Dynamics
open Letter (Relative)
variable {s t u v y : Expr} {ps : List Expr}

theorem bounded_append {a b c d : List ℕ} (l : a < b) (h : ∀ x ∈ b, 3 ≤ x)
    (k : c = [] ∨ ∃ z, c = 2::z) : a ++ c < b ++ d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact (lt_irrefl _ l).elim
    | cons x b =>
      have := h x List.mem_cons_self
      rcases k with rfl|⟨z,rfl⟩
      · exact List.Lex.nil
      rw [List.nil_append,List.cons_append,List.cons_lt_cons_iff];left;omega
  | cons x a ih =>
    cases b with
    | nil => exact (List.not_lt_nil _ l).elim
    | cons y b =>
      rw [List.cons_append,List.cons_append,List.cons_lt_cons_iff]
      exact (List.cons_lt_cons_iff.mp l).imp_right (fun ⟨e,u⟩ =>
        ⟨e,ih u (fun i m => h i (List.mem_cons_of_mem y m))⟩)

theorem shape_cases (x : Shape s) : s.val.tail = [] ∨ ∃ z, s.val.tail = 2::z := by
  rcases x with x|x
  · simp [x]
  obtain ⟨_,e⟩ := x.start;exact .inr ⟨_,by rw [e];rfl⟩

theorem join_lt (x : Block s) (z : Block y) (u' : Shape u) (l : s.val < y.val) :
    join s u 0 < join y v 0 := by
  obtain ⟨a,h⟩ := x.start
  obtain ⟨b,g⟩ := z.start
  simp [h,g] at l
  have m := bounded_append (d:=v.val.tail) l (z.inside g) (shape_cases u')
  simpa [join,h,g] using m

theorem pair_order (x : Block s) (a : Block y) (g : Shape v) (h : t.val = join s u 0)
    (k : u.val = join y v 0) (m : Relative u) : u.val < t.val ↔ y.val ≤ s.val := by
  have z : Shape u := .inr (join_start a.toThin g k)
  constructor
  · intro l
    by_contra! b
    apply lt_asymm l
    rw [h];conv => rhs;rw [k]
    exact join_lt x a z b
  intro r
  rcases r.eq_or_lt with e|e
  · have l := ((cons_relative a g k).mp m).2.2
    rw [h]
    conv => lhs;rw [k]
    unfold join;rw [e,lex_left,lex_shift]
    obtain ⟨c,f⟩ := g.start
    obtain ⟨w,d⟩ := z.start
    rw [f,d] at l ⊢;simpa using l
  rw [h];conv => lhs;rw [k]
  exact join_lt a x g e

theorem blocks_nil (w : s.val = [1]) : Relative s := by
  intro r d j l h
  have m := h.bound_end
  rw [code_n,len,w] at m
  have := h.start;simp at m;omega

def Descending (ps : List Expr) := ps.Pairwise (fun s t => t.val ≤ s.val)

theorem desc_cons {x : Expr} : Descending (x::s::ps) ↔ s.val ≤ x.val ∧ Descending (s::ps) := by
  unfold Descending;rw [List.pairwise_cons]
  refine ⟨fun h => ⟨h.1 s List.mem_cons_self,h.2⟩,?_⟩
  rintro ⟨m,k⟩;refine ⟨?_,k⟩
  intro t y;rcases List.mem_cons.mp y with rfl|y
  · exact m
  exact ((List.pairwise_cons.mp k).1 t y).trans m

theorem Blocks.relative (v : Blocks t ps) :
    Relative t ↔ (∀ x ∈ ps, Relative x) ∧ Descending ps := by
  induction ps generalizing t with
  | nil => simp [blocks_nil v.word,Descending]
  | cons s ps ih =>
    obtain ⟨x,u,z,h⟩ := v.cons
    rw [cons_relative x z.shape h,List.forall_mem_cons]
    cases ps with
    | nil =>
      have p : u.val = [1] := z.word
      have l : u.val < t.val := by
        obtain ⟨w,e⟩ := (join_start x.toThin z.shape h).start;rw [p,e];simp
      simp [l,blocks_nil p,Descending]
    | cons y ps =>
      obtain ⟨a,r,g,k⟩ := z.cons
      rw [desc_cons]
      constructor
      · rintro ⟨p,m,l⟩
        obtain ⟨j,d⟩ := (ih z).mp m
        exact ⟨⟨p,j⟩,(pair_order x a g.shape h k m).mp l,d⟩
      rintro ⟨⟨p,j⟩,l,d⟩
      have m := (ih z).mpr ⟨j,d⟩
      exact ⟨p,m,(pair_order x a g.shape h k m).mpr l⟩

theorem expo_order (h : Letter.Thin s) (k : Relative s) (l : Letter.Thin t) (m : Relative t) :
    expo s ≤ expo t ↔ s.val ≤ t.val := by
  rw [← not_lt,← not_lt,← opow_lt_opow_iff_right one_lt_omega0,
    ← Shape.power (.inr h),← Shape.power (.inr l),Letter.rank_iff l m h k]
  rfl

theorem Blocks.ordered (v : Blocks t ps) : Relative t ↔
    (∀ x ∈ ps, Relative x) ∧ ps.Pairwise (fun a b => expo b ≤ expo a) := by
  rw [v.relative]
  refine and_congr_right fun k => ⟨?_,?_⟩
  · exact List.Pairwise.imp_of_mem (fun x y =>
      (expo_order (v.each _ y).toThin (k _ y) (v.each _ x).toThin (k _ x)).mpr)
  exact List.Pairwise.imp_of_mem (fun x y =>
    (expo_order (v.each _ y).toThin (k _ y) (v.each _ x).toThin (k _ x)).mp)

theorem rebuild (h : ∀ x ∈ ps, Block x ∧ Relative x)
    (k : ps.Pairwise (fun a b => expo b ≤ expo a)) :
    ∃ t : Expr, t.val = 1 :: bodies ps ∧ Shape t ∧ Relative t ∧ expo t = (ps.map expo).sum := by
  obtain ⟨t,v,x⟩ := Blocks.make (ps:=ps) (fun _ y => (h _ y).1)
  exact ⟨t,v.word,x,v.ordered.mpr ⟨fun _ y => (h _ y).2,k⟩,v.expo_eq⟩
end R5Z.Thin

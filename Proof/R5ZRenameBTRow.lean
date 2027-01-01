import R5ZRenameBTOrder

/-! 先比父，再比附高，单裸与强列在首差即停。 -/
set_option maxHeartbeats 1800000
namespace R5ZRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun

variable {R : Forest → Forest → Prop} {s t : Forward} {f : ℕ → ℕ} {n : ℕ}
  {cs ds : List Column} {vs : List Forest} {c : Column} {z : Back}




variable {p q : ℕ} {x y a b : Forest} {es us : Slots}

theorem slot (w : Link s t f) (l : Live s p) (r : Live s q) (k : Cmp x y a b) :
    Cmp (toLex (p,x)) (toLex (q,y)) (toLex (f p,a)) (toLex (f q,b)) := by
  have h := live_cmp w l r
  constructor
  · simp only [Prod.Lex.lt_iff,ofLex_toLex,h.lt,h.eq,k.lt]
  simp only [Prod.Lex.lt_iff,ofLex_toLex,h.gt,h.flip.eq,k.gt]

theorem rows (w : Link s t f) (l : ∀ e ∈ es, Live s e.1) (r : ∀ e ∈ us, Live s e.1)
    (k : ∀ e ∈ es, ∀ a ∈ us, Cmp e.2.1 a.2.1 e.2.2 a.2.2) :
    Cmp (tokens (src es)) (tokens (src us)) (tokens (dst f es)) (tokens (dst f us)) := by
  induction es generalizing us with
  | nil => cases us with
    | nil => exact ⟨Iff.rfl,Iff.rfl⟩
    | cons => exact .less List.Lex.nil List.Lex.nil
  | cons e es ih =>
    cases us with
    | nil => apply Cmp.flip;exact .less List.Lex.nil List.Lex.nil
    | cons a us =>
      exact (slot w (l _ (.head _)) (r _ (.head _)) (k _ (.head _) _ (.head _))).cons
        (ih (fun _ m => l _ (.tail _ m)) (fun _ m => r _ (.tail _ m))
          (fun _ m _ j => k _ (.tail _ m) _ (.tail _ j)))

theorem bare_lt (v : port ((p,x)::c) = none) : tokens (bare p) < tokens ((p,x)::c) := by
  obtain ⟨cs⟩ := x
  cases cs with
  | nil => cases c with
    | nil => contradiction
    | cons => exact List.Lex.cons List.Lex.nil
  | cons => exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,(board_lt _ _).mpr List.Lex.nil⟩))

theorem mixed (w : Link s t f) (l : Live s p) (r : ∀ e ∈ es, Live s e.1)
    (h : port (src es) = none) (k : port (dst f es) = none) :
    Cmp (tokens (bare p)) (tokens (src es)) (tokens (bare (f p))) (tokens (dst f es)) := by
  cases es with
  | nil => apply Cmp.flip;exact .less List.Lex.nil List.Lex.nil
  | cons e es =>
    have j := r _ (.head _)
    rcases lt_trichotomy p e.1 with a|rfl|a
    · exact .less (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl a)))
        (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (w.lt _ _ l j a))))
    · exact .less (bare_lt h) (bare_lt k)
    apply Cmp.flip
    exact .less (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl a)))
      (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (w.lt _ _ j l a))))

theorem neq (p : ℕ) (h : port c = none) : tokens (bare p) ≠ tokens c := by
  intro e;obtain rfl := tokens_inj e;contradiction
end R5ZRenameBT

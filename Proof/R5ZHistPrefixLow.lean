import R5ZHistPrefixEntry
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

theorem laterMore {α : Type} [LinearOrder α] {X Y : List α} (l : Protect.Later X Y) (T : List α) :
    X ++ T < Y := by
  induction X generalizing Y with
  | nil => exact (l.2 List.nil_prefix).elim
  | cons a X ih =>
    cases Y with
    | nil => exact (List.not_lt_nil _ l.1).elim
    | cons b Y =>
      rcases List.cons_lt_cons_iff.mp l.1 with t|⟨rfl,t⟩
      · exact List.Lex.rel t
      exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,ih ⟨t,fun e => l.2 (List.cons_prefix_cons.mpr ⟨rfl,e⟩)⟩⟩)

theorem lowStop (h : m.good g.x) (low : Below g.x g.s m.z c) : ¬ ahead g m (tokens c) := by
  intro a
  let Q := g.s ++ [Tree.empty]
  have n : Noninc Q := by
    apply List.pairwise_append.mpr
    refine ⟨g.sorted,by simp,?_⟩
    intro u _ b k
    rw [List.mem_singleton.mp k]
    cases u with
    | node P => cases P with
      | nil => exact le_rfl
      | cons => exact le_of_lt (by rfl)
  have l : g.s < Q := by
    unfold Q
    generalize g.s = T
    induction T with
    | nil => exact List.Lex.nil
    | cons a T ih => exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,ih⟩)
  have gt : tokens (bill g.x Q) < tokens (priceRow m.z c) := by
    have y := laterMore a (tokens [(g.x,Tree.empty)])
    rw [← tokens_append,← price_lt m.z,priceRow,List.map_append] at y
    have e := receipt_row h (List.prefix_refl (l := g.s))
    rw [priceRow] at e
    rw [e] at y
    rw [show bill g.x Q = bill g.x g.s ++ [(g.x,Tree.empty)] from List.map_append];exact y
  have pay : Pays (bill g.x Q) g.x Q := ⟨_,List.prefix_refl _,le_rfl⟩
  obtain ⟨i,y,t⟩ := pays_over low.1 (pay.raise gt.le low.2.1) (fun e => List.not_lt_nil _ (e ▸ l))
  exact low.2.2 ⟨i,y,l.trans_le t⟩

theorem trimLow (h : m.good g.x) (P R : Stack)
    (low : Below g.x g.s (m.z+P.length) c) :
    trim g m (board (P ++ c::R)) = trim g m (board P) := by
  induction P generalizing m with
  | nil =>
    change trim g m (tokens c::board R) = []
    rw [trim_cons,if_neg (lowStop h low)]
  | cons a P ih =>
    change trim g m (tokens a::board (P ++ c::R)) = trim g m (tokens a::board P)
    rw [trim_cons,trim_cons]
    split
    · rw [ih (advance_good h _) (by rw [show (advance g m (tokens a)).z+P.length=m.z+(a::P).length by simp [advance];omega];exact low)]
    rfl

theorem betaTop (g : Port) (rows : Rows (g.x+1) (forest R)) :
    beta g (forest R) = beta g (forest (top g.x g.s R)) := by
  let F := forest (top g.x g.s R)
  let n := max (sizeOf (forest R)) (sizeOf F)
  have e (V : Forest) (l : sizeOf V ≤ n) : beta g V = decodeRows (clipped g n g.start (encode V)) := by
    rw [← beta_at g l,unpacked]
  rw [e _ (le_max_left _ _),e F (le_max_right _ _),clipped,clipped]
  obtain ⟨T,t⟩ := show top g.x g.s R <+: R from (read_high _ _ _ _).1
  cases T with
  | nil => rw [List.append_nil] at t;rw [show F = forest R from congrArg forest t]
  | cons c T =>
    have low := fail_low (row_at rows t.symm).2 ((read_high _ _ _ _).2.2 c T t.symm)
    have y := trimLow g.first (top g.x g.s R) T low
    rw [t] at y
    exact congrArg (fun X => decodeRows (finish (firstPass g n g.start).cut X)) y
end R5Z.HistPrefix

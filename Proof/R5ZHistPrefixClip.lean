import R5ZHistPrefixHead
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

/-- 若首截没有保留首次旧号，则它至少盖住投影补全后的首截。 -/
theorem hitClip (n : ℕ) (h : Sync w 1 g j m v)
    (last : q = w ∧ p = w ∧ J = Tree.empty ∨ q = shiftVal w 1 p ∧ Hit w H J)
    (fin : Finish A J K) (P R T : Stack) (l c : Column) :
    let Y := decodeRows (clipped j n v (board (P.map (move w 1) ++ (move w 1 l ++ (q,H)::c)::R)))
    Hit w Y (lastBit P l p J) ∨ shift w 1 (decodeRows (clipped g n m (board (P ++ (l ++ [(p,K)])::T)))) ≤ Y := by
  have eq (a : Column) : Protect.unpack (tokens a) = a := by simp [Protect.unpack,tokens,Function.comp_def]
  induction P generalizing m v with
  | nil =>
    simp only [List.map_nil,List.nil_append]
    by_cases new : ahead g m (tokens (l ++ [(p,K)]))
    · have old := hitAhead h last fin c new
      cases e : (line j v (protect j n v.inner)).cut (tokens (move w 1 l ++ (q,H)::c)) with
      | none =>
        rw [clipSkip old e];left
        rcases last with ⟨rfl,rfl,rfl⟩|⟨rfl,k⟩
        · exact .here [] l H c _
        exact .inside [] l p c _ k
      | some Z =>
        rw [clipStop old e]
        rcases foundRow h last fin (fun k => hitProtect n h.deeper k fin) l c Z e with r|⟨B,rfl,r⟩
        · exact .inl (r [] [])
        right;rw [clipStop new r,eq,eq,Phys.shift_cols,List.map_singleton]
    right;rw [clipOff new];exact empty_le_D3 _
  | cons a P ih =>
    simp only [List.map_cons,List.cons_append]
    by_cases new : ahead g m (tokens a)
    · have old := (aheadShift h a).mpr new
      rcases rowShift h a (protectShift n h.deeper) with ⟨B,e,r⟩|⟨e,r⟩
      · right;rw [clipStop new e,clipStop old r,eq,eq,Phys.shift_cols,List.map_singleton]
      rw [clipSkip old r,clipSkip new e]
      rcases ih (h.after a) with y|y
      · exact .inl (hitCons a y)
      exact .inr (shiftHead a w y)
    right;rw [clipOff new];exact empty_le_D3 _

theorem firstCut (h : Sync w 1 g j g.start j.start) (hit : Hit w H J) (fin : Finish A J K) :
    Hit w (beta j H) J ∨ shift w 1 (beta g K) ≤ beta j H := by
  let n := max (sizeOf H) (sizeOf K)
  have e (g : Port) (F : Forest) (l : sizeOf F ≤ n) :
      beta g F = decodeRows (clipped g n g.start (board F.cols)) := by rw [← show encode F = board F.cols from rfl,← beta_at g l,unpacked]
  rw [e j H (le_max_left _ _),e g K (le_max_right _ _)]
  cases hit with
  | here P l H c R =>
    obtain ⟨B,_,tail,t⟩ := finish_split fin
    obtain ⟨T,rfl,_⟩ := t.split
    apply hitClip n h (q := w) (.inl ⟨rfl,rfl,rfl⟩) tail P R T l c
  | @inside H J P l p c R k =>
    obtain ⟨B,_,tail,t⟩ := finish_split fin
    obtain ⟨T,rfl,_⟩ := t.split
    apply hitClip n h (.inr ⟨rfl,k⟩) tail P R T l c
end R5Z.HistPrefix

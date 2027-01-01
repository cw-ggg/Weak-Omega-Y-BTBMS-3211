import R5ZHistPrefixFound
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

theorem decodeCons (c : Column) (L : Protect.Ledger) :
    decodeRows (tokens c :: L) = forest (c :: (decodeRows L).cols) := by
  simp [decodeRows,Protect.unpack,tokens,Tree.cols,forest,Function.comp_def]

theorem hitSeries (h : Sync w 1 g j m v)
    (last : q = w ∧ p = w ∧ J = Tree.empty ∨ q = shiftVal w 1 p ∧ Hit w H J)
    (fin : Finish A J K)
    (ih : Hit w H J → ∀ {m v}, Sync w 1 g j m v → ∀ Y, (protect j n v).cut H = some Y → Hit w Y J ∨
      ∃ B, Y = shift w 1 B ∧ (protect g n m).cut K = some B)
    (P R T : Stack) (l c : Column) (Y : Protect.Ledger)
    (u : (firstPass j n v).cut (board (P.map (move w 1) ++ (move w 1 l ++ (q,H)::c)::R)) = some Y) :
    Hit w (decodeRows Y) (lastBit P l p J) ∨
    ∃ B, decodeRows Y = shift w 1 B ∧
      ((firstPass g n m).cut (board (P ++ (l ++ [(p,K)])::T))).map decodeRows = some B := by
  let f := fun a : Scope => line g a (protect g n a.inner)
  let t := fun a : Scope => line j a (protect j n a.inner)
  induction P generalizing m v Y with
  | nil =>
    let a := move w 1 l ++ (q,H)::c
    change Series.run t _ _ (tokens a :: board R) = _ at u
    cases e : (t v).cut (tokens a) with
    | none =>
      rw [Series.skipped t _ e] at u
      obtain ⟨L,_,rfl⟩ := Option.map_eq_some_iff.mp u
      rw [decodeCons];left
      rcases last with ⟨rfl,rfl,rfl⟩|⟨rfl,k⟩
      · exact .here [] l H c _
      exact .inside [] l p c _ k
    | some Z =>
      rw [Series.taken t _ e] at u
      obtain rfl := Option.some.inj u
      rcases foundRow h last fin (fun k => ih k h.deeper) l c Z e with r|⟨B,rfl,r⟩
      · exact .inl (r [] [])
      refine .inr ⟨forest [B],?_,?_⟩
      · change decodeRows (board [move w 1 B]) = _;rw [decodeBoard,Phys.shift_cols,List.map_singleton]
      exact (congrArg (Option.map decodeRows) (Series.taken f (advance g) (z := m) (L := board T) r)).trans
        (congrArg some (decodeBoard [B]))
  | cons a P rec =>
    change Series.run t _ _ (tokens (move w 1 a) :: board (P.map (move w 1) ++ (move w 1 l ++ (q,H)::c)::R)) = _ at u
    rcases rowShift h a (protectShift n h.deeper) with ⟨B,e,r⟩|⟨e,r⟩
    · rw [Series.taken t _ r] at u
      obtain rfl := Option.some.inj u
      refine .inr ⟨forest [B],?_,?_⟩
      · change decodeRows (board [move w 1 B]) = _;rw [decodeBoard,Phys.shift_cols,List.map_singleton]
      exact (congrArg (Option.map decodeRows) (Series.taken f (advance g) (z := m)
        (L := board (P ++ (l ++ [(p,K)])::T)) e)).trans (congrArg some (decodeBoard [B]))
    rw [Series.skipped t _ r] at u
    obtain ⟨L,b,rfl⟩ := Option.map_eq_some_iff.mp u
    rw [decodeCons]
    rcases rec (h.after a) L b with y|⟨B,eq,b'⟩
    · left
      have lift (X Y : Forest) (t : Hit w X Y) :
          Hit w (forest (move w 1 a :: X.cols)) (forest (a::Y.cols)) := by
        cases t with
        | here Q d F u W => exact .here (a::Q) d F u W
        | inside Q d i u W hit => exact .inside (a::Q) d i u W hit
      exact lift _ _ y
    obtain ⟨M,k,rfl⟩ := Option.map_eq_some_iff.mp b'
    refine .inr ⟨forest (a::(decodeRows M).cols),?_,?_⟩
    · rw [eq,PhysBT.shift_cols,Phys.shift_cols,List.map_cons]
    change (Series.run f _ _ (tokens a :: board (P ++ (l ++ [(p,K)])::T))).map decodeRows = _
    rw [Series.skipped f _ e,show Series.run f _ _ _ = _ from k,Option.map_some,Option.map_some,decodeCons]
end R5Z.HistPrefix

import R5ZHistPrefixRow
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

theorem decodeBoard (P : Stack) : decodeRows (board P) = forest P := unpacked (forest P)

theorem seriesShift (h : Sync w d g j m v) (P : Stack)
    (r : ∀ {m v}, Sync w d g j m v → ∀ H,
      (protect j n v).cut (shift w d H) = ((protect g n m).cut H).map (shift w d)) :
    ((firstPass j n v).cut (board (P.map (move w d)))).map decodeRows =
    (((firstPass g n m).cut (board P)).map decodeRows).map (shift w d) := by
  let f := fun a : Scope => line g a (protect g n a.inner)
  let t := fun a : Scope => line j a (protect j n a.inner)
  induction P generalizing m v with
  | nil => rfl
  | cons c P ih =>
    change (Series.run t (advance j) v (tokens (move w d c) :: board (P.map (move w d)))).map decodeRows =
      ((Series.run f (advance g) m (tokens c :: board P)).map decodeRows).map (shift w d)
    rcases rowShift h c (r h.deeper) with ⟨u,l,y⟩|⟨l,y⟩
    · rw [Series.taken t _ y,Series.taken f _ l]
      change some (decodeRows (board [move w d u])) = some (shift w d (decodeRows (board [u])))
      rw [decodeBoard,decodeBoard,Phys.shift_cols,List.map_singleton]
    rw [Series.skipped t _ y,Series.skipped f _ l]
    specialize ih (h.after c)
    generalize e : Series.run t (advance j) (advance j v (tokens (move w d c))) (board (P.map (move w d))) = X
    generalize a : Series.run f (advance g) (advance g m (tokens c)) (board P) = Y
    change (Series.run t _ _ _).map decodeRows = ((Series.run f _ _ _).map decodeRows).map (shift w d) at ih
    rw [e,a] at ih
    cases X <;> cases Y <;> simp only [Option.map_none,Option.map_some,Option.some.injEq] at ih ⊢
    · contradiction
    · contradiction
    have u (c : Column) (L : Protect.Ledger) : (decodeRows (tokens c :: L)).cols = c :: (decodeRows L).cols := by
      simp [decodeRows,Protect.unpack,tokens,Tree.cols,forest,Function.comp_def]
    apply cols_inj
    rw [u,ih,PhysBT.shift_cols,PhysBT.shift_cols,u,List.map_cons]

theorem protectShift (n : ℕ) (h : Sync w d g j m v) (H : Forest) :
    (protect j n v).cut (shift w d H) = ((protect g n m).cut H).map (shift w d) := by
  induction n generalizing H m v with
  | zero => rfl
  | succ n ih =>
    rw [protect_succ,protect_succ]
    change ((firstPass j n v).cut (encode (shift w d H))).map decodeRows =
      (((firstPass g n m).cut (encode H)).map decodeRows).map (shift w d)
    rw [encode,PhysBT.shift_cols];exact seriesShift h _ ih
end R5Z.HistPrefix

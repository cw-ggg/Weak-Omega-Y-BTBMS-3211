import R5ZPhysPass

/-! 从带父实收费列恢复原生底体。每个横列都可改变下一列的有效表。 -/
set_option autoImplicit false
namespace R5Z.Phys.Protect
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT R5Z.Guard

abbrev Ledger := List (Fees Forest)
def encode (H : Forest) := board H.cols
def decodeRows (L : Ledger) : Forest := forest (L.map unpack)

theorem roundtrip (L : Ledger) : encode (decodeRows L) = L := by
  simp [encode,decodeRows,forest,Tree.cols,board,unpack,tokens,Function.comp_def]

theorem unpacked (H : Forest) : decodeRows (encode H) = H := by
  cases H
  simp [encode,decodeRows,forest,Tree.cols,board,unpack,tokens,Function.comp_def]

theorem as_board (H K : Forest) : H ≤ K ↔ encode H ≤ encode K := by
  cases H;cases K;exact board_le _ _

def wrap (t : Stop Ledger) (F : Forest) := (t.cut (encode F)).map decodeRows

theorem unwrap (t : Stop Ledger) (H : Forest) :
    encode (finish (wrap t) H) = finish t.cut (encode H) := by
  rw [finish,wrap,finish]
  cases t.cut (encode H) with
  | none => rfl
  | some a => exact roundtrip _

def physical (t : Stop Ledger) : Stop Forest where
  cut := wrap t
  lower H := by rw [as_board,unwrap];exact t.lower _
  kept := by
    intro H K p
    obtain ⟨L,k,rfl⟩ := Option.map_eq_some_iff.mp p
    rw [wrap,roundtrip,t.kept k];rfl
  mono := by
    intro H K h
    rw [as_board,unwrap,unwrap]; exact t.mono ((as_board H K).mp h)

def protect (g : Port) (n : ℕ) : Scope → Stop Forest :=
  (List.replicate n ()).foldr (fun _ (k : Scope → Stop Forest) m =>
    physical (Series.scan (fun v => line g v (k v.inner)) (advance g) m)) (fun _ => Stop.blank _)

theorem protect_succ (g : Port) (n : ℕ) (m : Scope) : protect g (n+1) m =
    physical (Series.scan (fun v => line g v (protect g n v.inner)) (advance g) m) := by
  simp only [protect,List.replicate_succ,List.foldr_cons]

variable {g : Port} {m : Scope} {F : Forest} {p e : ℕ} {Y : Fees Forest} {k : Key}
    {P : Stack} {c : Column} {l : List Atom} {w : Stop Forest}

theorem shield (n : ℕ) (h : m.good g.x) (silent : Silent m (gwordAt e F)) :
    (protect g n m).cut F = none := by
  induction n generalizing F e m with
  | zero => rfl
  | succ n ih =>
    rw [protect_succ]
    apply Option.map_eq_none_iff.mpr
    cases F with
    | node U =>
      change Series.run (fun v => line g v (protect g n v.inner)) (advance g) m (board U) = none
      rw [gwordAt] at silent
      induction U generalizing m with
      | nil => rfl
      | cons a U rec =>
        rw [gwordCols] at silent
        have z := silent_head silent.left
        have s : (line g m (protect g n m.inner)).cut (tokens a) = none :=
          dormant_line z (fun _ y => ih (Scope.deeper h) y) []
        change Series.run _ _ _ (tokens a :: board U) = none
        rw [Series.skipped (fun v => line g v (protect g n v.inner)) (advance g) (z := m) s,z.advance h,rec (Scope.deeper h) silent.right];rfl

theorem paid (n : ℕ) (h : m.good g.x) (c : Column) (p : ℕ) (H : Forest) :
    (inside g m (protect g n m.inner) c p).cut H =
      if (g.gate m).test (priceRow m.z c) (fee p (relKey m.z H)) then some (mount m.z g.lo)
      else (protect g n m.inner).cut H :=
  inside_eq h (shield n (Scope.deeper h) (silent_mount h 0)) c p H

end R5Z.Phys.Protect

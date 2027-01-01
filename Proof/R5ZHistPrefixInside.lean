import R5ZHistPrefixSeries
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

/-- 任意深度的内价。一次首截若删掉了旧号，另一坐标必在同处停笔。 -/
theorem hitProtect (n : ℕ) (h : Sync w 1 g j m v) (hit : Hit w H J) (fin : Finish A J K)
    (Y : Forest) (u : (protect j n v).cut H = some Y) : Hit w Y J ∨
    ∃ B, Y = shift w 1 B ∧ (protect g n m).cut K = some B := by
  induction n generalizing m v H J A K Y with
  | zero => contradiction
  | succ n ih =>
    rw [protect_succ] at u ⊢
    change ((firstPass j n v).cut (encode H)).map decodeRows = some Y at u
    obtain ⟨L,r,rfl⟩ := Option.map_eq_some_iff.mp u
    cases hit with
    | here P l H c R =>
      obtain ⟨B,_,tail,t⟩ := finish_split fin
      obtain ⟨T,rfl,_⟩ := t.split
      exact hitSeries h (q := w) (.inl ⟨rfl,rfl,rfl⟩) tail
        (fun k {_ _} a => ih a k tail) P R T l c L r
    | @inside H J P l p c R k =>
      obtain ⟨B,_,tail,t⟩ := finish_split fin
      obtain ⟨T,rfl,_⟩ := t.split
      exact hitSeries h (.inr ⟨rfl,k⟩) tail (fun b {_ _} a => ih a b tail) P R T l c L r
end R5Z.HistPrefix

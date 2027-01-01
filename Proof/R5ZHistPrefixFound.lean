import R5ZHistPrefixWindow
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

/-- 真正遇号的末槽，退出当前行时保留的形状。 -/
theorem foundRow (h : Sync w 1 g j m v)
    (last : q = w ∧ p = w ∧ J = Tree.empty ∨ q = shiftVal w 1 p ∧ Hit w H J)
    (fin : Finish A J K)
    (ih : Hit w H J → ∀ Y, (protect j n v.inner).cut H = some Y → Hit w Y J ∨
      ∃ B, Y = shift w 1 B ∧ (protect g n m.inner).cut K = some B)
    (l c : Column) (Y : Fees Forest)
    (u : (line j v (protect j n v.inner)).cut (tokens (move w 1 l ++ (q,H)::c)) = some Y) :
    (∀ P R, Hit w (forest (P.map (move w 1) ++ Protect.unpack Y::R)) (lastBit P l p J)) ∨
    ∃ B, Y = tokens (move w 1 B) ∧ (line g m (protect g n m.inner)).cut (tokens (l ++ [(p,K)])) = some (tokens B) := by
  let f := payment g m (protect g n m.inner)
  let t := payment j v (protect j n v.inner)
  have e (a : Column) : Protect.unpack (tokens a) = a := by simp [Protect.unpack,tokens,Function.comp_def]
  rw [tokens_append] at u
  change Pass.scan t [] _ = _ at u
  rcases rowPart h [] l (protectShift n h.deeper) (tokens [(p,K)]) (tokens ((q,H)::c)) with ⟨B,r,z⟩|⟨r,z⟩
  · exact .inr ⟨B,Option.some.inj (u.symm.trans z),by rw [tokens_append];exact r⟩
  rw [List.nil_append] at r z
  have y : (Pass.scan t (move w 1 l) (fee q H :: tokens c)).map (tokens (move w 1 l) ++ ·) = some Y := z.symm.trans u
  have old : (t (move w 1 l)).cut (fee q H) =
      ((inside j v (protect j n v.inner) (move w 1 l) q).cut H).map (fee q) := rfl
  cases o : (inside j v (protect j n v.inner) (move w 1 l) q).cut H with
  | none =>
    rw [o,Option.map_none] at old
    rw [Pass.no old] at y
    obtain ⟨a,r',rfl⟩ := Option.map_eq_some_iff.mp y
    obtain ⟨L,_,rfl⟩ := Option.map_eq_some_iff.mp r'
    left
    rw [show Protect.unpack (tokens (move w 1 l) ++ fee q H :: L) =
      move w 1 l ++ (q,H)::Protect.unpack L by rw [Protect.unpack,List.map_append];exact congrArg (· ++ _) (e _)]
    rcases last with ⟨rfl,rfl,rfl⟩|⟨rfl,k⟩
    · exact fun _ _ => .here _ _ _ _ _
    exact fun _ _ => .inside _ _ _ _ _ k
  | some F =>
    rw [o,Option.map_some] at old
    rw [Pass.yes old,Option.map_some] at y
    obtain rfl := Option.some.inj y
    have u' : Protect.unpack (tokens (move w 1 l) ++ [fee q F]) = move w 1 l ++ [(q,F)] := by
      rw [Protect.unpack,List.map_append];exact congrArg (· ++ _) (e _)
    rcases last with ⟨rfl,rfl,rfl⟩|⟨rfl,k⟩
    · rw [u'];exact .inl fun _ _ => .here _ _ _ [] _
    rcases hitSlot h k fin l p (ih k) F o with b|⟨B,rfl,newCut⟩
    · rw [u'];exact .inl fun _ _ => .inside _ _ _ [] _ b
    right
    refine ⟨l ++ [(p,B)],by rw [move_end_many,tokens_append];rfl,?_⟩
    have o' : (f l).cut (fee p K) = some (fee p B) := congrArg (Option.map (fee p)) newCut
    rw [tokens_append,tokens_append]
    exact r.trans (congrArg (Option.map (tokens l ++ ·)) (Pass.yes o' []))
end R5Z.HistPrefix

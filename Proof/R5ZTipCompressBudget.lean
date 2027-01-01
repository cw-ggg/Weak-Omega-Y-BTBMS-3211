import R5ZTipCompressRank

namespace R5ZTipCompress
open R5Z.Cantor
open R5ZTipStruct (Grade Tip Tree Packet Packed collect tails)
variable {X K : Type} {key : Tip X → K} {n m : ℕ} {p : Packet X} {w : List (Packet X)}
  {ts : List (Named K X)} {C : Codec X} {N : Names X}

theorem shape_total [SizeOf X] (key : Tip X → K) (b : sizeOf p < n) :
    ∃ t, Shape key p t ∧ t.height ≤ n := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    obtain ⟨l,x⟩ := p
    cases l with
    | nil => exact ⟨_,.tail x,Nat.succ_le_succ (Nat.zero_le n)⟩
    | cons t l =>
      obtain ⟨h,q⟩ := t
      rw [Packet.mk.sizeOf_spec,List.cons.sizeOf_spec,Tree.mk.sizeOf_spec] at b
      obtain ⟨s,e,k⟩ := ih (p:=q) (by omega)
      obtain ⟨u,f,j⟩ := ih (p:=.mk l x) (by rw [Packet.mk.sizeOf_spec];omega)
      exact ⟨_,.node h e f,Nat.succ_le_succ (max_le k j)⟩

theorem flatten_total [SizeOf X] (key : Tip X → K) (b : sizeOf w < n) :
    ∃ ts, w.mapM (flattenAt key n) = some ts ∧ List.Forall₂ (Shape key) w ts ∧
      ∀ t ∈ ts, t.height ≤ n := by
  induction w with
  | nil => exact ⟨[],rfl,.nil,by simp⟩
  | cons p w ih =>
    rw [List.cons.sizeOf_spec] at b
    obtain ⟨t,e,h⟩ := shape_total (p:=p) (n:=n) key (by omega)
    obtain ⟨ts,g,i,j⟩ := ih (by omega)
    exact ⟨t::ts,by rw [List.mapM_cons,(e.exec h).1,g];rfl,.cons e i,List.forall_mem_cons.mpr ⟨h,j⟩⟩

theorem bound_from_tails [LinearOrder X] (c : C.Correct N) (s : List.Forall₂ (Shape key) w ts)
    (a : Codec.Native N (ts.flatMap Named.values))
    (f : ∀ x ∈ ts.flatMap Named.values, N.score x < Small.limit)
    (b : ∀ i ∈ tails (fun x => indices C [x]) w, i < m) :
    ∀ x ∈ ts.flatMap Named.values, Bounded C m x := by
  rw [(shape_data s).2] at b
  intro x h y g
  obtain ⟨v,rfl⟩ := a x h
  have l := f _ h
  rw [N.read] at l
  obtain ⟨i,rfl,d⟩ := (c.safe v).mp l _ g
  exact ⟨i,b i (List.mem_flatMap.mpr ⟨_,h,List.mem_filterMap.mpr
    ⟨_,Table.inside.mpr ⟨_,by simp,g⟩,d⟩⟩),rfl⟩

def demand (C : Codec X) (xs : List X) :=
  (xs.map (fun x => (C.read x).budget + 1)).foldl max 0

theorem entry_budget {xs : List X} (v : Codec.Native N xs)
    (f : ∀ x ∈ xs, N.score x < Small.limit) (b : demand C xs ≤ n) : Entry C N n xs :=
  ⟨v,fun _ h => ⟨f _ h,le_trans (Named.fold_bound _
    (List.mem_map_of_mem (f:=fun y => (C.read y).budget+1) h)) b⟩⟩
end R5ZTipCompress

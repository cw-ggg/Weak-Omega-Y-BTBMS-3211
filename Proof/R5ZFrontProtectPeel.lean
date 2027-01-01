import R5ZFrontProtectLog
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFrontProtect
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5Z.Guard R5Z.Phys.Protect
variable {x z i p n : ℕ} {A B P R T U S : Stack} {a b c : Column} {D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {g : Port} {m : Scope}
variable {l : Column} {e : ℕ}

theorem chain_strip (a : Active A P c) (s : Strips A (P ++ [c]) R) :
    Strips A (P ++ [c] ++ closeLevel (A.length+P.length) c) R := by
  induction k : debt (priceRow (A.length+P.length) c) using Nat.strongRecOn generalizing P c with
  | ind n ih =>
    rw [close_eq]
    cases g : nextMin (A.length+P.length) c with
    | none => simpa using s
    | some b =>
      have f : Forced A P c b := ⟨a,g⟩
      have q := ih _ ((debt_min g).trans_eq k) f.next (.trim f s) (by
        rw [List.length_append,List.length_singleton,← Nat.add_assoc])
      rw [List.length_append,List.length_singleton,← Nat.add_assoc,List.append_assoc (P ++ [c])] at q
      exact q

theorem strip_before (h : Horizontal A P c (forest T)) (s : Strips A T R) : Strips A (P ++ [c]) R := by
  obtain ⟨U,u⟩ := strips A (P ++ [c])
  have eq : U = R := by
    generalize e : forest T = F at h
    cases h with
    | off => rw [Tree.node.inj e] at s;exact u.unique s
    | on a => rw [Tree.node.inj e] at s;exact (chain_strip a u).unique s
  exact eq ▸ u

theorem peel_back (hor : Horizontal A P c F) (h : Peels A F G) : Peels A (forest (P ++ [c])) G := by
  cases h with
  | empty =>
    generalize y : Tree.empty = Y at hor
    cases hor <;> simp [Tree.empty,forest,PhysBT.complete] at y
  | flat u k => exact .flat (strip_before hor u) k
  | deep u k a => exact .deep (strip_before hor u) k a

theorem cols_before (p : P <+: R) (e : ℕ) : gwordAt e (forest P) <+: gwordAt e (forest R) := by
  obtain ⟨T,rfl⟩ := p
  rw [forest,forest,gwordAt,gwordAt,gwordCols_append_E3];exact List.prefix_append _ _

theorem peel_word (h : Peels A F G) (e : ℕ) : gwordAt e G <+: gwordAt e F := by
  induction h generalizing e with
  | empty => exact List.prefix_refl _
  | flat u _ => exact cols_before u.prefix _
  | @deep A R P p l F G u _ _ ih =>
    refine List.IsPrefix.trans ?_ (cols_before u.prefix e)
    obtain ⟨B,k⟩ := final_layout e P l
    change _ <+: gwordAt _ (lastBit P l p F)
    rw [k,k]
    obtain ⟨T,t⟩ := ih (e+1)
    exact ⟨T,by rw [List.append_assoc,List.cons_append,t]⟩

theorem remove_one (f : Forced A P c b) (s : Strips A (P ++ [c] ++ [b]) R) : Strips A (P ++ [c]) R := by
  obtain ⟨T,t⟩ := strips A (P ++ [c])
  rw [s.unique (.trim f t)];exact t

theorem pop_peel (f : Forced A P c b) (h : Peels A (forest (P ++ [c] ++ [b])) G) :
    Peels A (forest (P ++ [c])) G := by
  generalize e : P ++ [c] ++ [b] = X at h
  cases h with
  | empty => simp at e
  | flat u k => exact .flat (remove_one f (e.symm ▸ u)) k
  | deep u k a => exact .deep (remove_one f (e.symm ▸ u)) k a

theorem horizontal_skip (h : Horizontal A P c F) (k : Skip z F) :
    (P ++ [c]).head? = some [(z,Tree.empty)] := by
  have y : ∃ T, F = forest (P ++ [c] ++ T) := by
    cases h with
    | off => exact ⟨[],by rw [List.append_nil]⟩
    | on => exact ⟨_,rfl⟩
  obtain ⟨T,rfl⟩ := y
  simpa [Skip,forest,Tree.empty,Tree.cols,List.head?_append_of_ne_nil _ (show P ++ [c] ≠ [] by simp)] using k

theorem close_skip (cl : Closes A H K) (k : Skip z K) : Skip z H := by
  cases cl with
  | empty => exact .inl rfl
  | flat _ h => exact .inr (horizontal_skip h k)
  | @deep A P l p H K G off j h =>
    have r := horizontal_skip h k
    cases P with
    | cons => exact .inr r
    | nil =>
      have y := (List.append_singleton_inj.mp (show l ++ [(p,K)] = [] ++ [(z,Tree.empty)] from Option.some.inj r)).2
      exact (off (.inl (le_antisymm (j.ext.trans_eq (Prod.mk.inj y).2) (empty_le_D3 _)))).elim
theorem same_forced (d : Agree A B) (f : Forced A P a b) : Forced B P a b :=
  ⟨same_active d f.1,by rw [← d.size];exact f.2⟩

theorem same_strips (d : Agree A B) (u : Strips A P R) : Strips B P R := by
  induction u with
  | done k =>
    apply Strips.done
    rintro ⟨_,_,_,e,f⟩;exact k ⟨_,_,_,e,same_forced (agree_converse d) f⟩
  | trim f _ ih => exact .trim (same_forced d f) ih

theorem same_peel (d : Agree A B) (h : Peels A F G) : Peels B F G := by
  induction h generalizing B with
  | empty => exact .empty
  | flat u s => rw [d.size] at s;exact .flat (same_strips d u) s
  | deep u s _ ih => rw [d.size] at s;exact .deep (same_strips d u) s (ih ((d.append _).append _))

/-- 对任意闭合操作，去链不可能越过原来的最后一笔。 -/
theorem strip_word (h : Peels A F G) (c : Closes A D F) (e : ℕ) : gwordAt e G <+: gwordAt e D := by
  induction c generalizing G e with
  | empty => rw [peel_empty h]
  | flat _ hor => exact peel_word (peel_back hor h) _
  | @deep A P l p H K F sk cl hor ih =>
    have y := peel_back hor h
    by_cases u : Pop A (P ++ [l ++ [(p,K)]])
    · obtain ⟨B,a,c,eq,f⟩ := u
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp eq
      exact (peel_word (pop_peel f y) e).trans (cols_before (List.prefix_append _ _) _)
    obtain ⟨_,J,r,rfl⟩ := (split_peel y (.done u)).resolve_left (fun t => sk (close_skip cl t.1))
    have same := public_send (A ++ P).length p l [] (Forest.empty_lt (fun e => sk (.inl e))) cl.ext
    have j := ih (G:=J) (by
      have eq := (Agree.refl (A ++ P)).snoc same
      exact same_peel (agree_converse eq) r) (e+1)
    obtain ⟨B,k⟩ := final_layout e P l
    change _ <+: gwordAt _ (lastBit P l p H)
    rw [k,k]
    obtain ⟨T,t⟩ := j
    exact ⟨T,by rw [List.append_assoc,List.cons_append,t]⟩
end R5ZFrontProtect

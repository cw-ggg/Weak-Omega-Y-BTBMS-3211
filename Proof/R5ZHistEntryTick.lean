import R5ZHistEntryTrial
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare
variable {m : ℕ} {L : List Patch}

/-- 记录实际写出的整棵和保留段。 -/
def Written (n k : ℕ) (t : Patch) : Prop :=
  t.fee = fee (n+3) ∧ t.kept = [[(0,forest [bar 1 1])]] ∧ t.result 0 = t.new ∧ Blocks 0 (n+1) k t.new.cols

theorem Blocks.tick (h : Blocks 0 n (k+2) R) :
    ∃ t, attempt [] [] (forest R) (fee (n+3)) = some (some t) ∧ Written n (k+1) t := by
  obtain ⟨U,rfl,u⟩ := blocks_step.mp h
  obtain ⟨B,v⟩ := existsBlocks 1 (n+1) (k+1)
  obtain ⟨T,z⟩ := existsBlocks 0 (n+1) (k+1)
  let t : Patch := ⟨fee (n+3),forest ([(0,forest [bar 1 1])]::bar 0 (n+3)::U),
    [[(0,forest [bar 1 1])]],U,forest B,forest T,forest B,Tree.empty⟩
  have child : t.child 0 = U := by
    change top 2 (fee (n+3)) U ++ (PhysBT.body 2 (bottom 2 (fee (n+3)) U)).cols = _
    rw [bottom,u.high,List.drop_length];exact List.append_nil _
  have cut : t.cut 0 [] = t.before.cols := by
    have eq : (shift 1 t.kept.length t.trial).cols = t.child 0 := by
      rw [child];exact congrArg Tree.cols (v.lift (d := 1) u le_rfl)
    rw [Patch.cut,if_pos eq,child]
    exact congrArg (fun c => [(0,forest [bar 1 1])] :: c :: U) (leafCrown _)
  have grow : forest [[(0,forest [bar 1 1])]] < forest T := by
    obtain ⟨_,rfl,_⟩ := blocks_step.mp z
    exact lt_of_le_of_ne (forest_prefix (List.prefix_append [[(0,forest [bar 1 1])]] _)) (by simp [forest])
  have w : Write [] [] t := by
    refine ⟨u.draw v,z.close v,grow,?_,z.trial v,?_⟩
    · obtain ⟨g,x,e⟩ := port_exists (key_fee 0 n)
      exact ⟨g,x,e,squeeze (leafFixed rfl g x e) (z.beta g x e).le grow.le⟩
    rw [List.length_nil,cut];exact (List.append_nil _).symm
  exact ⟨t,from_tick (.grow rfl rfl w) (by rintro _ e;obtain rfl := Option.some.inj e;exact z.good.1),
    rfl,rfl,congrArg forest (List.append_nil _),z⟩

theorem Blocks.idle (h : Blocks 0 n (k+1) R) (ok : KeyOK 0 s) (off : ¬ (s=fee (n+3) ∧ 0<k)) :
    attempt [] [] (forest R) s = some none := by
  apply from_tick _ (by simp)
  by_cases m : Matched 0 [] s (forest R)
  · obtain ⟨P,T,f,b,e⟩ := match_layout m
    have bill := Bill.crown (by simp [Earlier] : Earlier 0 []) ok P
    have y := bill.first
    have z := bill.pays ok.2.1
    obtain ⟨i,_,⟨l,c,V,rfl,_⟩|⟨l,c,u⟩⟩ := h.slot e
    · rw [c] at z
      obtain rfl : i=0 := by have : 0+2*i=0 := Option.some.inj z;omega
      refine Tick.flat (P := P) (V := Tree.empty) (G := Tree.empty) ⟨m.1,f,b,?_⟩ .empty (empty_le_D3 _)
      rw [l]
      have no : test 1 s 2 (bar 0 (n+3)) = false := by
        rw [← Bool.not_eq_true,test_spec,TestHigh,charge_over]
        rintro (⟨p,e,l⟩|⟨i,y,_⟩)
        · have : 0=p := Option.some.inj e;omega
        have : 0=1 := Option.some.inj (y 0 (Nat.zero_le i));omega
      change [] = top 1 s (bar 0 (n+3)::V)
      simp [top,spanHigh,no]
    rw [c] at z y
    obtain rfl : i=0 := by have : 0+2*i=0 := Option.some.inj z;omega
    rw [row_eq,← row_eq _ _ 1] at y
    have eq : s = fee (n+3) := y.symm.trans (bill_eq _ _)
    obtain rfl : k=0 := by by_contra! g;exact off ⟨eq,by omega⟩
    obtain rfl := blocks_zero.mp u
    exact Tick.flat (P := P) (V := Tree.empty) (G := Tree.empty) ⟨m.1,f,b,rfl⟩ .empty (empty_le_D3 _)
  exact .skip m
end R5Z.HistEntry

import R5ZSelfPassBTGuard
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZSelfPassBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5ZStableBT R5ZFullBTPair

abbrev logStep : Patch := ⟨due2,splitBody,[],[pay 2],movedBody,old,movedBody,Tree.empty⟩

/-- 逆向全取正文时，按同一保护额复算整棵，保留段与外余段皆空。 -/
theorem guard_retract {A : Stack} {b a : Column} {Q R : Stack} {s : List Key}
    (g : Protect.Port) (x : g.x = A.length) (y : g.s = s)
    (v : Above g.x g.s g.start.z a) (hit : bill g.x g.s <+: priceRow g.start.z a)
    (gate : Allowed A.length b (forest (History.crown A.length b s [] :: R)) s)
    (stop : top A.length s (History.crown A.length b s [] :: R) = [])
    (high : top (A.length+1) s R = R)
    (close : Closes (A ++ [b]) (project A.length (forest R)) (forest (a::Q)))
    (put : Introduce A b s (forest (a::Q)) (forest R)) :
    HistRun.Write A b ⟨s,forest (History.crown A.length b s [] :: R),[],R,
      forest R,forest (a::Q),forest R,Tree.empty⟩ := by
  let t : Patch := ⟨s,forest (History.crown A.length b s [] :: R),[],R,
    forest R,forest (a::Q),forest R,Tree.empty⟩
  have low : bottom (A.length+1) s R = [] := by
    have e := divide (A.length+1) s R
    rw [high] at e
    exact List.append_cancel_left (e.trans (List.append_nil _).symm)
  have child : t.child A.length = R := by
    change top (A.length+1) s R ++ (PhysBT.body (A.length+1) (bottom (A.length+1) s R)).cols = R
    rw [high,low];exact List.append_nil _
  have eq : (shift (A.length+1) t.kept.length t.trial).cols = t.child A.length := by
    rw [child,show t.kept = [] by rfl,List.length_nil,shift_zero];rfl
  change HistRun.Write A b t
  refine ⟨⟨gate,stop.symm,?_,?_⟩,close,Forest.empty_lt (by simp [t,forest,Tree.empty]),
    ⟨g,x,y,cut_paid v hit⟩,put,?_⟩
  · have e := divide A.length s (History.crown A.length b s [] :: R)
    rw [stop,List.nil_append] at e;exact e
  · rw [show t.kept = [] by rfl,List.length_nil,Nat.add_zero,shift_zero];exact high.symm
  rw [Patch.cut,if_pos eq,child]
  exact (List.append_nil _).symm

theorem reverse_write : HistRun.Write [[]] cap logStep := by
  have e : History.crown 1 cap due2 [] = pairRow := match_long 0 true
  have q := guard_retract (A:=[[]]) (b:=cap) (Q:=[]) (R:=[pay 2]) (s:=due2)
    guardPort rfl rfl paid_high paid_prefix (by rw [List.length_singleton,e];exact long_gate.2)
    (by decide +kernel) (by decide +kernel) projected trial
  rw [List.length_singleton,e] at q;exact q

theorem attempted_eq {A : Stack} {b : Column} {F : Forest} {s : List Key} {o : Option Patch}
    (t : Tick A b F s o) (fit : ∀ u, o = some u → Fit (A.length+1) u.new) :
    attempt A b F s = some o := by
  have ex : ∃ u, Tick A b F s u := ⟨_,t⟩
  rw [attempt,dif_pos ex]
  exact congrArg some (t.unique ex.choose_spec fit).symm

theorem reverse_guard : execute [[]] cap splitBody = some [logStep] := by
  have t : Tick [[]] cap splitBody (short 0) none := .skip (fun m => no_short _ m.1)
  have g : Tick [[]] cap splitBody due2 (some logStep) := .grow rfl rfl reverse_write
  have a := attempted_eq g (by rintro u h;cases h;exact fit_old)
  rw [execute,List.length_singleton,split_menu,keys3,exec_step,attempted_eq t (by simp)]
  change exec [[]] cap [due2,due3] splitBody = _
  rw [exec_step,a]
  have e : logStep.result 1 = old := by decide +kernel
  simp only [Option.bind_eq_bind,Option.bind_some,List.length_singleton,e]
  rw [exec_step,attempted_eq last_flat (by simp)];rfl

theorem advance_guard : Descend [[]] cap old (menu 1 old) splitBody := by
  rw [old_menu]
  refine ⟨splitBody,⟨old,⟨old,rfl,.inl ⟨?_,rfl⟩⟩,rise⟩,.inl ⟨.inl (no_short _),rfl⟩⟩
  have m : due3 ∈ menu 1 old := by rw [old_menu];simp [keys3]
  exact fixed_idle (menu_ok m) (fun _ ne => (ne (by decide +kernel)).elim)

theorem active_guard : PutGuard [[]] cap [pay 1] [pairRow,pay 2] ∧
    ReadGuard [[]] cap [pairRow,pay 2] [pay 1] := by
  refine ⟨.inr ⟨pub1,splitBody,Tree.empty,advance_guard,rfl,rfl⟩,
    .inr ⟨pub1,old,Tree.empty,⟨[logStep],reverse_guard,?_⟩,rfl,rfl⟩⟩
  decide +kernel

theorem unchanged {A : Stack} {b : Column} (pub : Public (A ++ [b]) A.length)
    {R : Stack} (e : PhysBT.body A.length R = forest R) (s : GuardSkip A b (forest R)) :
    PutGuard A b R R ∧ ReadGuard A b R R := by
  have r : R = (forest R).cols ++ (shift (A.length+1) (forest R).cols.length Tree.empty).cols := by
    rw [PhysBT.shift_cols];simp [Tree.empty,Tree.cols]
  unfold PutGuard ReadGuard AtRoot
  rw [e]
  exact ⟨.inr ⟨pub,_,_,idle_descend s,r,r⟩,.inr ⟨pub,_,_,⟨[],s.run,rfl⟩,r,r⟩⟩
end R5ZSelfPassBT

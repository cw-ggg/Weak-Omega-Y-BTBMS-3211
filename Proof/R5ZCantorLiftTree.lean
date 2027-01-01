import R5ZCantorLiftSupport
/-! Transport in finite mode works directly on head names. No intermediate
    compression or inverse of a head translation is needed to graft a tree. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads height values mapAt mapStep Admissible books Equivalent SmallTails Rising)
variable {α β : Type} {A : Site α} {D : Site β} {f k : α → Option β}
variable {s : Named α α} {t : Named β β} {n m : ℕ}

theorem fixed_map (l : height s ≤ n) (u : height s ≤ m) :
    mapAt f k n s = mapAt f k m s := by
  induction s generalizing n m with
  | tail x =>
    change 1 ≤ n at l
    change 1 ≤ m at u
    cases n <;> cases m <;> first | rfl | omega
  | node h a b ia ib =>
    change max (height a) (height b) + 1 ≤ n at l
    change max (height a) (height b) + 1 ≤ m at u
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        change mapStep f k (mapAt f k n) (.node h a b) = mapStep f k (mapAt f k m) (.node h a b)
        rw [mapStep,mapStep,ia (n:=n) (m:=m) (by omega) (by omega),
          ib (n:=n) (m:=m) (by omega) (by omega)]

theorem one_map (o : A.Single s) (e : k A.empty = some D.empty) (p : mapAt f k n s = some t) :
    D.Single t := by
  obtain ⟨h,z,rfl⟩ := o
  cases n with
  | zero => contradiction
  | succ n =>
    change (f h).bind (fun v => (mapAt f k n z).bind fun y =>
      (mapAt f k n (.tail A.empty)).bind fun r => some (.node v y r)) = some t at p
    simp only [Option.bind_eq_some_iff] at p
    obtain ⟨a,_,b,_,r,q,u⟩ := p
    cases n with
    | zero => contradiction
    | succ n =>
      change (k A.empty).map Named.tail = some r at q
      rw [e,Option.map_some] at q
      obtain rfl := Option.some.inj q
      exact ⟨_,_,(Option.some.inj u).symm⟩

variable [LinearOrder α] [LinearOrder β] {N : Names α} {M : Names β}
variable {S H : α → Prop} {T J : β → Prop} {ts : List (Named α α)} {rs : List (Named β β)}

structure Together (A : Site α) (N : Names α) (D : Site β) (M : Names β)
    (f : α → Option β) (n : ℕ) (ts : List (Named α α)) (rs : List (Named β β)) : Prop where
  good : Admissible M n rs
  paired : (books A.c n ts).translate f (A.c.moveSmall D.c) = some (books D.c n rs)
  common : Equivalent A.c N D.c M (books A.c n ts) (books D.c n rs) ts rs

theorem together (a : A.Source N S H) (b : D.Source M T J) (p : Admissible N n ts)
    (l : SmallTails N ts) (u : Rising f (ts.flatMap heads))
    (e : ts.mapM (mapAt f (A.c.changeSmall D.c) n) = some rs) : Together A N D M f n ts rs := by
  have c := Named.covers a.ready p.toInput
  have r : Rising f (books A.c n ts).high :=
    fun v j w i => u v ((c.high _).mp j) w ((c.high _).mp i)
  obtain ⟨k,_,o⟩ := Named.finite_names a.ready b.ready p.toInput l r
  have x : Named.across A.c D.c f (A.c.moveSmall D.c) n ts = some rs :=
    (Named.across_eq a.ready b.ready a.raw b.raw p k).trans e
  change ((books A.c n ts).translate f (A.c.moveSmall D.c)).bind _ = _ at x
  obtain ⟨w,j,t⟩ := Option.bind_eq_some_iff.mp x
  obtain ⟨vs,i,g,m,_,y,_⟩ := Named.switch_to a.ready b.ready a.raw b.raw p
    (k.replacement b.ready c.valid c.high_order j)
  obtain rfl := Option.some.inj (i.symm.trans t)
  exact ⟨g,by rw [m];exact j,by rw [m];exact y⟩
end R5Z.Cantor.Queries.LiftRun

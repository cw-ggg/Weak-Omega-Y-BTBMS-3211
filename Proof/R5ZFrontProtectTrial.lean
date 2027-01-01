import R5ZFrontProtectPeel
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFrontProtect
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5Z.Guard R5Z.Phys.Protect
variable {x z i p n : ℕ} {A B P R T U S : Stack} {a b c : Column} {D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {g : Port} {m : Scope}

def OldPayment (x z : ℕ) (D : Forest) (s : List Key) :=
  ∀ B c F, Place z D B c F → ∀ l H r, c = l ++ (x,H)::r → amount (priceRow (z+B.length) l) < s

theorem least_next (n : Noninc s) (l : Q < s) : OY.credit Q [Tree.empty] ≤ s := by
  have eq := OY.credit_debit l.le n
  cases e : OY.debit Q s with
  | nil => rw [e,OY.credit_nil] at eq;exact (l.ne eq).elim
  | cons a T =>
    rw [e] at eq
    exact ((OY.credit_strict Q).monotone (one_min (by simp : a::T ≠ []))).trans_eq eq

theorem shift_bit (P : Stack) (l : Column) (x p : ℕ) (H : Forest) :
    shift x 1 (lastBit P l p H) = lastBit (P.map (move x 1)) (move x 1 l) (shiftVal x 1 p) (shift x 1 H) := by
  simp only [lastBit,Phys.shift_cols,List.map_append,List.map_singleton,move,mapCol_eq_map];rfl

theorem hit_nudge (hit : Hit x D J) (paid : OldPayment x z D s) (n : Noninc s) :
    ∃ U, Nudge x s z (shift x 1 J) U := by
  induction hit generalizing z with
  | here P l H c R =>
    rw [shift_bit,shiftVal,if_pos le_rfl]
    refine ⟨_,Nudge.bare ?_⟩
    have k := paid _ _ _ (History.here _ _ _ _) _ _ _ rfl
    rw [amount,priceRow,List.map_append,List.map_singleton,keys_append,keys,keys,List.map_singleton,nu_credit]
    exact least_next n k
  | @inside H K P l p c R hit ih =>
    rw [shift_bit]
    have y : OldPayment x (z+(P.map (move x 1)).length+1) H s := by
      intro B a F v
      have m : (shiftVal x 1 p,H) ∈ move x 1 l ++ (shiftVal x 1 p,H)::c := by simp
      have u := paid _ _ _ (History.inside R m v)
      rw [List.length_append,List.length_append,List.length_singleton,← Nat.add_assoc,← Nat.add_assoc] at u
      exact u
    obtain ⟨U,k⟩ := ih y
    exact ⟨_,.inner k⟩

theorem hit_lower {U : Forest} (hit : Hit x D J) (d : Nudge x s z (shift x 1 J) U) : U ≤ D := by
  obtain ⟨B,a,T,l,e,f⟩ := hit.layout 0
  obtain ⟨P,b,h,y,v⟩ := d.layout 0
  change gword J = _ at e
  change gword D = _ at f
  change gword U = _ at v
  change gword _ = _ at y
  rw [gword_shift,e,List.map_append,List.map_singleton] at y
  obtain ⟨rfl,q⟩ := List.append_singleton_inj.mp y
  obtain ⟨i,j,p⟩ := a
  obtain ⟨u,r,k⟩ := b
  change p = ↑x at l
  change k = ↑x at h
  subst p k
  obtain ⟨rfl,w⟩ := Prod.mk.inj (show (i,j,(↑(shiftVal x 1 x) : WithBot ℕ)) = (u,r,↑(shiftVal x 1 x)) from q)
  obtain ⟨rfl,_⟩ := Prod.mk.inj w
  rw [← not_lt,Forest.lt_iff_cmp,← gword_lt_iff,v,f]
  exact List.IsPrefix.le ⟨T,by rw [List.append_assoc];rfl⟩

theorem trial_le (h : Host A b) (w : Write A b t) (o : Current A b t.before)
    (debit : (∃ J, Hit A.length t.read J) → Peels (A ++ [b]) t.new (project A.length t.read) →
      OldPayment A.length (receive A b t.fee).length t.read t.fee) : t.trial ≤ t.read := by
  rcases crop A.length (w.read.formed o.fit.1) with img|⟨J,hit⟩
  · exact plain_trial h w o img
  obtain ⟨B,U,p,d,cl⟩ := w.introduce
  apply (cl.le_iff (w.read.closed h.sound w.key.1 o.closed)).mpr
  have pre : gword B <+: gword (project A.length t.read) := strip_word p w.close 0
  have le : B ≤ project A.length t.read := by
    rw [← not_lt,Forest.lt_iff_cmp,← gword_lt_iff];exact pre.le
  rcases le.lt_or_eq with l|rfl
  · have q : shift A.length 1 B < t.read := lt_of_not_ge (fun v => l.not_ge ((project_le _ _ _).mpr v))
    exact ((project_le _ _ _).mp d.landing.cancel.le).trans q.le
  obtain ⟨Y,v⟩ := hit_nudge hit (debit ⟨_,hit⟩ p) w.key.2.1
  rw [hit.project] at d
  exact hit_lower hit (d.resolve_right (fun e => e.1 ⟨Y,v⟩))
end R5ZFrontProtect

import R5ZStableManyBTLow
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

theorem plain_trial (h : Host A b) (w : Write A b t) (o : Current A b t.before)
    (img : ∃ F, t.read = shift A.length 1 F) : t.trial ≤ t.read := by
  obtain ⟨F,e⟩ := img
  have se := w.read.closed h.sound w.key.1 o.closed
  have k := insertion h.sound w.key.1 w.key.2.1 w.key.2.2
  have gap : Gap A.length 1 (A ++ [b]) (receive A b t.fee) := ⟨k.size.le,k.len,k.active⟩
  have f := w.read.formed o.fit.1
  have cl := w.close
  rw [e] at se f cl
  rw [project_shift] at cl
  have u := gap.seal.mp se
  have y := Protect.close_same cl (sealed_close u (formed_back f))
  obtain ⟨B,V,p,d,v⟩ := w.introduce
  rw [y] at p
  rw [e]
  exact land_upper d (p.close u) v se

theorem port_same {g j : Protect.Port} (x : g.x = j.x) (s : g.s = j.s) : g = j := by
  cases g;cases j;dsimp only [Protect.Port.s] at x s
  obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp s
  subst_vars;rfl

theorem restore_same (f : Formed D) (u : Restore A b s D E) (v : Restore A b s D F) : E = F := by
  obtain ⟨_,g,x,y,P,V,W,d,_,p,i,u⟩ := u
  obtain ⟨_,j,n,m,R,H,J,e,_,q,k,v⟩ := v
  obtain rfl := port_same (x.trans n.symm) (y.trans m.symm)
  obtain rfl := Tree.node.inj (Protect.close_same p q)
  obtain rfl := shift_inj _ _ (cols_inj (List.append_cancel_left (d.symm.trans e)))
  have form : Formed (forest (top A.length s D.cols)) :=
    Protect.shorter_formed f (read_high _ _ _ _).1.subset
  obtain rfl := (introduce_unique A b s form).unique i k
  rcases u with ⟨a,z⟩|⟨a,z⟩
  · exact cols_inj (z.trans (v.resolve_right (fun l => l.1 a)).2.symm)
  exact cols_inj (z.trans (v.resolve_left (fun l => a l.1)).2.symm)

def Idle (A : Stack) (b : Column) (s : List Key) (D : Forest) : Prop :=
  ¬ Allowed A.length b D s ∨ ∃ g : Protect.Port, g.x = A.length ∧ g.s = s ∧
    Protect.Protected g (A ++ [b]) (forest (top A.length s D.cols)) (forest (top A.length s D.cols))

theorem exclusive (a : Idle A b s D) (u : Restore A b s D E) : False := by
  obtain ⟨l,g,x,y,_,_,_,_,lt,p,_⟩ := u
  obtain ⟨j,n,m,q⟩ := a.resolve_left (fun t => t l)
  obtain rfl := port_same (x.trans n.symm) (y.trans m.symm)
  exact lt.ne (Protect.close_same p q)

def ApplyFee (A : Stack) (b : Column) (s : List Key) (D E : Forest) : Prop :=
  (Idle A b s D ∧ E = D) ∨ (Formed D ∧ Restore A b s D E)

theorem apply_unique (u : ApplyFee A b s D E) (v : ApplyFee A b s D F) : E = F := by
  rcases u with ⟨i,rfl⟩|⟨f,h⟩ <;> rcases v with ⟨j,rfl⟩|⟨_,k⟩
  · rfl
  · exact (exclusive i k).elim
  · exact (exclusive j h).elim
  exact restore_same f h k

/-- 对正向入场表一次取键，逆序处理中间态。 -/
def Descend (A : Stack) (b : Column) (D : Forest) (M : Menu) (F : Forest) : Prop :=
  M.foldr (fun s (h : Forest → Prop) Y => ∃ G, h G ∧ ApplyFee A b s G Y) (fun G => G = D) F

theorem descend_unique (u : Descend A b D M E) (v : Descend A b D M F) : E = F := by
  induction M generalizing E F with
  | nil => exact Eq.trans (show E=D from u) (Eq.symm v)
  | cons s M ih =>
    obtain ⟨G,a,h⟩ := u
    obtain ⟨J,b,k⟩ := v
    obtain rfl := ih a b
    exact apply_unique h k
end R5ZStableManyBT

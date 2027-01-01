import R5ZYZoneInternal
import R5ZCantorDirect
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
open R5Z.Cantor
variable {w z l c : Word} {bs cs : Blocks}

theorem log_strict {f : Word → Word} (hp : Weak.Primitive f) (ε : Epsilon s)
    (h : Entry s bs) (mem : w ∈ bs) (a : (m,l) ∈ SupportY.scan w)
    (r : t.val = 1 :: 2 :: unbias m l) (y : u.val ∈ leaves (Weak.thinLog f t.val).term) :
    Epsilon u ∧ rank u < rank s ∧ ∀ cs, Entry u cs → Before cs bs :=
  SupportY.log_strict hp ε h mem a r (relative (entry_spec ε h).2.2.2 mem a r) y

theorem cnf_log (p : R5Z.Thin.Shape t) (q : Relative t) :
    (Cantor.Direct.cnf (normal t).val).term = put (Weak.thinLog CrownThin.primitive t.val).term .zero := by
  have h := (Weak.read_log CrownThin.primitive_ok p q).1
  obtain ⟨k,e⟩ := Cantor.Direct.read ⟨_,(spec t).1⟩
  apply Normal.unique Y.identify k (h.fold .empty (by simp [parts]))
  rw [h.put_val,val_zero,add_zero,Weak.log_power CrownThin.primitive_ok p q]
  exact e.trans (position t)

theorem cnf_leaves (p : R5Z.Thin.Shape t) (q : Relative t) :
    leaves (Cantor.Direct.cnf (normal t).val).term = leaves (Weak.thinLog CrownThin.primitive t.val).term := by
  rw [cnf_log p q,Weak.leaves_put];exact List.append_nil _

def Descends (bs : Blocks) (w : Word) (s : Expr) (z : Word) :=
  (∃ u : Expr, u.val = z ∧ Epsilon u ∧ rank u < rank s) ∧
  Before (LetterRun.entry z) bs ∧ (StrongRun.strong z).length ≤ w.length ∧
  ∀ c ∈ LetterRun.entry z, c.length < w.length

theorem log_descent (ε : Epsilon s) (h : Entry s bs) (mem : w ∈ bs)
    (a : (m,l) ∈ SupportY.scan w) (r : t.val = 1 :: 2 :: unbias m l)
    (y : z ∈ leaves (Weak.thinLog CrownThin.primitive t.val).term) : Descends bs w s z := by
  have q := relative (entry_spec ε h).2.2.2 mem a r
  have b : t.val.length ≤ w.length := by
    rw [r,List.length_cons,List.length_cons,unbias,List.length_map];exact (scan_zone a).size
  obtain ⟨u,rfl,k,f,g⟩ := Cantor.Direct.thin_support (shape a r) q y
  obtain ⟨_,v,i⟩ := log_strict CrownThin.primitive_ok ε h mem a r (u:=u) y
  exact ⟨⟨u,rfl,k,v⟩,i _ (LetterRun.correct k),f.trans b,fun c m => (g c m).trans_le b⟩

theorem cnf_descent (ε : Epsilon s) (h : Entry s bs) (mem : w ∈ bs)
    (a : (m,l) ∈ SupportY.scan w) (r : t.val = 1 :: 2 :: unbias m l)
    (y : z ∈ leaves (Cantor.Direct.cnf (normal t).val).term) : Descends bs w s z := by
  rw [cnf_leaves (shape a r) (relative (entry_spec ε h).2.2.2 mem a r)] at y
  exact log_descent ε h mem a r y

def Permitted (w : Word) := ∃ bs, Admissible bs ∧ w ∈ bs

def Actual (w z : Word) := ∃ m l, (m,l) ∈ SupportY.scan w ∧
  z ∈ leaves (Weak.thinLog CrownThin.primitive (1 :: 2 :: unbias m l)).term

theorem restore (p : Permitted w) (a : (m,l) ∈ SupportY.scan w) :
    ∃ t : Expr, t.val = 1 :: 2 :: unbias m l ∧ Relative t := by
  obtain ⟨_,b,k⟩ := p
  exact (member_internal b k).zone (scan_zone a)

theorem actual_iff (p : Permitted w) : Actual w z ↔ ∃ t, InZone w t ∧ (normal t).val = z := by
  constructor
  · rintro ⟨m,l,a,h⟩
    obtain ⟨u,e,q⟩ := restore p a
    rw [←e] at h
    obtain ⟨t,g,k⟩ := (Weak.occurrence CrownThin.primitive_ok (shape a e) q).mp h
    rw [CrownThin.primitive_ok g.bound.1 g.bound.2.1] at k
    exact ⟨t,⟨_,_,a,_,e,g⟩,k⟩
  rintro ⟨t,⟨m,l,a,u,e,g⟩,rfl⟩
  obtain ⟨_,h,b⟩ := p
  refine ⟨_,_,a,?_⟩;rw [←e]
  exact (Weak.occurrence CrownThin.primitive_ok (shape a e) (relative h b a e)).mpr
    ⟨_,g,CrownThin.primitive_ok g.bound.1 g.bound.2.1⟩

theorem actual_entry (h : InZone w t) : Letters t (LetterRun.entry (normal t).val) := by
  obtain ⟨a,k⟩ := used_entry (bs:=[w]) ⟨_,List.mem_cons_self,h⟩
  exact (k _).mpr (LetterRun.correct a)

def Strict (bs : Blocks) := ∀ w ∈ bs, ∀ z, Actual w z → Before (LetterRun.entry z) bs

theorem strict_iff (p : ∀ w ∈ bs, Permitted w) : Strict bs ↔ Below bs := by
  constructor
  · rintro k t cs ⟨w,m,h⟩ f
    have y := k w m _ ((actual_iff (p w m)).mpr ⟨_,h,rfl⟩)
    have g := actual_entry h
    obtain ⟨_,_,_,_,_,a⟩ := h
    rwa [(letters_total a.bound.1).unique f g]
  intro k w m z y
  obtain ⟨_,h,rfl⟩ := (actual_iff (p w m)).mp y
  exact k ⟨_,m,h⟩ (actual_entry h)

end R5ZYZone

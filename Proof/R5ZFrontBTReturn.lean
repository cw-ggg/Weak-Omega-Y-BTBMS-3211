import R5ZFrontBTReturnCriterion
import R5ZFrontBTReturnTable
import R5ZFrontBTReturnWrite

/-! §11.3–5。分开发生位置、同表读法和先前段的序。这里只处理两种外根低额。 -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5Z.BT R5ZFrontBTGate
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZStableBT (decodeHead)
open R5ZZoneBTRun (supportLeaves)
open R5ZHeadWF (yFace bFace)
open R5ZTipDepth (Machine limit)
open R5ZTipDescent (Entry)
open Frontier (Earlier Trees First Paired Trace)
open Weak (Word)
variable {H X Y F G f : Forest} {c o : ColAddr} {k z : ℕ} {S T V : Forest → Prop}
  {U : Word → Prop} {P : Machine Word Forest} {Q : Machine Forest Word} {x : Word}
  {l : Trees Word} {r : Trees Forest} {log : List (Word × Forest)}

theorem Source.below (s : Shape H) (t : Tagged Codec.forests (supportLeaves H))
    (e : Earlier bRun bFace V H) (i : Prior V f) (r : Source H f X) : X < tail (decodeHead H) := by
  obtain ⟨Y,g,u⟩ := r
  have l := g.below s t i.1.1 (i.lt e)
  exact u.elim (fun a => a.trans_lt l) (fun a => a.strict s l)

def Traced (H : Forest) (S : Forest → Prop) (X : Forest) := ∃ f Y, S f ∧ Source H f Y ∧ Before X Y

theorem Traced.take (a : Traced H S Y) (b : Before X Y) : Traced H S X := by
  obtain ⟨f,Z,i,r,h⟩ := a;exact ⟨_,_,i,r,b.trans h⟩

theorem Traced.origin (a : Traced H S X) : ∃ f Y, S f ∧ Source H f Y ∧ (X = Y ∨ Proper X Y) := by
  obtain ⟨_,_,i,r,h⟩ := a;exact ⟨_,_,i,r,h.split⟩

/-- 分片调用时只对实付表给来源，然后沿实际执行向原生表传回。 -/
def Pieces (H : Forest) (S : Forest → Prop) (z : ℕ) (F : Forest) :=
  ∀ X, At z F X → X ≠ Tree.empty → Traced H S X

theorem Pieces.transfer (a : Pieces H S z G) (p : Contains z F G) : Pieces H S z F := by
  intro X v ne
  obtain ⟨Y,d,h⟩ := p X v ne
  exact (a Y d (fun e => ne (le_antisymm (h.le.trans_eq e) (empty_le_D3 _)))).take h

open R5Z.HistRun (Host Current Check execute finalBody Patch)

theorem Pieces.execute {A : R5Z.PhysBT.Stack} {b : Column} {L : List Patch}
    (a : Pieces H S (A.length+1) F) (s : Host A b) (d : Current A b F)
    (e : execute A b F = some L) (check : ∀ t ∈ L, Check A b t) :
    Pieces H S (A.length+1) (finalBody A.length F L) := a.transfer (execute_from s d e check)

/-- 唯一需向装配端索取的对应。空出口、重复发送者不需供给实头。 -/
def Entries (H : Forest) (S : Forest → Prop) := ∀ c, Entrance (decodeHead H) c →
    outlet (decodeHead H) c ≠ Tree.empty → Traced H S (outlet (decodeHead H) c)

theorem Pieces.entries (a : Pieces H S 0 (decodeHead H)) : Entries H S := by
  rintro c ⟨u,p,b,_⟩;exact a _ (place_at 0 b.get)

theorem Entries.map (a : Entries H S) (g : ∀ f, S f → T f) : Entries H T := by
  intro c b ne
  obtain ⟨f,Y,i,r,h⟩ := a c b ne
  exact ⟨f,Y,g f i,r,h⟩

theorem entrance_lt (s : Shape H) (t : Tagged Codec.forests (supportLeaves H))
    (e : Earlier bRun bFace V H) (a : Entries H (Prior V)) (m : Entrance (decodeHead H) c) :
    R5ZBTMaterial.mat (decodeHead H) c < decodeHead H := by
  apply back s
  by_cases h : outlet (decodeHead H) c = Tree.empty
  · exact h.trans_lt (empty_outlet s)
  obtain ⟨_,_,i,r,g⟩ := a c m h
  exact g.le.trans_lt (r.below s t e i)

theorem two_strict (s : Provisional H) (t : Tagged Codec.forests (supportLeaves H))
    (e : Earlier bRun bFace V H) (a : Entries H (Prior V))
    (up : IsUpward (decodeHead H) c k 0) (path : Along (decodeHead H) c k 0)
    (r : c.resolve 0 0 = some o) (q : query (decodeHead H) c k = two) :
    suffix (decodeHead H) c k < shift 0 (c.num 0-0)
      (suffix (decodeHead H) o (pos (row (decodeHead H) o) (query (decodeHead H) c k))) := by
  obtain ⟨_,_,m⟩ := paid_of_two up q path
  obtain ⟨_,b,h⟩ := first_entry s m
  exact budget up r (h.trans_lt (entrance_lt s.toShape t e a b))

theorem deferred (s : Provisional H) (t : Tagged Codec.forests (supportLeaves H))
    (e : Earlier bRun bFace V H) (a : Entries H (Prior V)) : Deferred H := by
  rintro c o k p up _ path r ⟨rfl,q|q⟩
  · exact one s t up path r q
  exact (two_strict s t e a up path r q).le

theorem matched (p : Paired yRun bRun yFace bFace P Q U V)
    (h : First (yRun.Level yFace 0) U x) (i : Entry yFace P x)
    (u : P.read x = some l) (g : Logged P x l r log) (a : Entries H (Used log)) : Entries H (Prior V) := by
  apply a.map
  rintro f ⟨_,m⟩;exact (log_pair p h i u g m).1

theorem deferred_log (p : Paired yRun bRun yFace bFace P Q U V)
    (h : First (yRun.Level yFace 0) U x) (i : Entry yFace P x)
    (u : P.read x = some l) (g : Logged P x l r log) (a : Entries H (Used log))
    (s : Provisional H) (t : Tracks yFace bFace x H) (e : Earlier bRun bFace V H) : Deferred H :=
  deferred s (R5ZTipTails.move_indices Codec.words_ok Codec.forests_ok h.live.fin.2 t).1 e (matched p h i u g a)

/-- 比较结果只在更早的配对上使用。这里不需 Window。 -/
theorem from_prior (p : Paired yRun bRun yFace bFace P Q U V)
    (h : First (yRun.Level yFace 0) U x) (i : Entry yFace P x)
    (u : P.read x = some l) (g : Logged P x l r log) (a : Entries H (Used log))
    (s : Provisional H) (t : Tracks yFace bFace x H)
    (lt : ∀ z, U z → ∀ y, limit yRun bRun P z = some y → y < H) : Deferred H :=
  deferred_log p h i u g a s t (fun _ => paired p h s.toShape t lt)

theorem pending (p : Paired yRun bRun yFace bFace P Q U V)
    (h : First (yRun.Level yFace 0) U x) (i : Entry yFace P x)
    (u : P.read x = some l) (g : Logged P x l r log) (a : Entries H (Used log))
    (s : Provisional H) (t : Tracks yFace bFace x H)
    (window : Earlier bRun bFace V H → Window H) : Frontier.Pending bRun bFace V H :=
  Frontier.pendingB h.live.fin s t (fun e => ⟨deferred_log p h i u g a s t e,window e⟩)

theorem step (p : Paired yRun bRun yFace bFace P Q U V)
    (h : First (yRun.Level yFace 0) U x) (i : Entry yFace P x)
    (g : Trace yRun bRun P x H l r) (a : ∀ log, Logged P x l r log → Entries H (Used log))
    (s : Provisional H) (t : Tracks yFace bFace x H) (window : Earlier bRun bFace V H → Window H)
    (cmp : ∀ y, U y → ∀ b c d, Trace yRun bRun P y b c d → Frontier.Compared y x b H c l d r) :
    Frontier.Candidate yRun bRun yFace bFace P U x H := by
  obtain ⟨u,m⟩ := g.move
  have q : Frontier.LocalStep yRun bRun yFace bFace P U V x H l r :=
    ⟨i,g,t,pending p h i g.read m (a u m) s t window,cmp⟩
  exact q.candidate R5ZTipDepth.liftY R5ZTipDescent.weak R5ZTipDepth.crownY p h

variable {J : Forest}

theorem Pieces.prepared (s : Provisional H) (d : Prepared H J) (a : Pieces H S 1 (tail J)) : Entries H S := by
  apply Pieces.entries
  intro X v
  exact a.transfer (d.contains s) _ ((tail_at _ _).mp v)

theorem flat_entries (s : Provisional H) (d : Prepared H J) (a : PaidRows FlatFee 1 J.cols.tail) :
    Entries H S := Pieces.prepared s d (fun _ v n => (n (flat_table a v)).elim)

theorem deferred_flat (s : Provisional H) (t : Tagged Codec.forests (supportLeaves H))
    (d : Prepared H J) (a : PaidRows FlatFee 1 J.cols.tail) : Deferred H := by
  apply (criterion s t).mpr
  intro c i
  by_cases e : outlet (decodeHead H) c = Tree.empty
  · exact e.trans_lt (empty_outlet s.toShape)
  obtain ⟨_,_,h,_⟩ := flat_entries (S:=fun _ => False) s d a c i e
  exact h.elim

theorem deferred_domain (s : Provisional H) (t : Tagged Codec.forests (supportLeaves H))
    (d : Prepared H J) (a : R5ZStableCrownBT.PacketDomain J) : Deferred H :=
  deferred_flat s t d (domain_rows a)

theorem deferred_packet (s : Provisional H) (t : Tagged Codec.forests (supportLeaves H))
    (d : Prepared H J) (a : R5ZSelfPacketBT.readBT J = some r) : Deferred H :=
  deferred_flat s t d (read_rows a)

abbrev level (P : Machine Word Forest) (x : Word) := R5ZTipStruct.fresh (P.src.headLeaves x)

def Assembly (P : Machine Word Forest) (x : Word) (H : Forest) (r : Trees Forest) :=
  Covers P.dst (level P x) ∧ ∃ J, Prepared H J ∧ Layout H P.dst (level P x) r 1 J.cols.tail

theorem Assembly.entries (p : Paired yRun bRun yFace bFace P Q U V)
    (h : First (yRun.Level yFace 0) U x) (i : Entry yFace P x) (u : P.read x = some l)
    (g : Logged P x l r log) (s : Provisional H) (a : Assembly P x H r) : Entries H (Used log) := by
  obtain ⟨w,J,d,y⟩ := a
  apply Pieces.prepared s d
  intro X v ne
  obtain ⟨_,_,_,o,j⟩ := y.locate v ne
  obtain ⟨f,ns,⟨b,e⟩,q⟩ := g.expansion w o
  obtain ⟨Y,c,k⟩ := j f ns (log_pair p h i u g e).1.1.1 q
  exact ⟨_,_,⟨b,e⟩,c,k⟩

theorem Assembly.origin (p : Paired yRun bRun yFace bFace P Q U V)
    (h : First (yRun.Level yFace 0) U x) (i : Entry yFace P x) (u : P.read x = some l)
    (g : Logged P x l r log) (s : Provisional H) (a : Assembly P x H r)
    (m : Entrance (decodeHead H) c) (ne : outlet (decodeHead H) c ≠ Tree.empty) :
    ∃ b f Y, (b,f) ∈ log ∧ Prior V f ∧ limit yRun bRun P b = some f ∧ limit bRun yRun Q f = some b ∧
      Source H f Y ∧ (outlet (decodeHead H) c = Y ∨ Proper (outlet (decodeHead H) c) Y) := by
  obtain ⟨f,Y,⟨b,t⟩,v,j⟩ := (a.entries p h i u g s _ m ne).origin
  obtain ⟨w,z,q⟩ := log_pair p h i u g t
  exact ⟨_,_,_,t,w,z,q,v,j⟩

theorem assembled (p : Paired yRun bRun yFace bFace P Q U V)
    (h : First (yRun.Level yFace 0) U x) (i : Entry yFace P x)
    (g : Trace yRun bRun P x H l r) (a : Assembly P x H r)
    (s : Provisional H) (t : Tracks yFace bFace x H) (e : Earlier bRun bFace V H) : Deferred H := by
  obtain ⟨_,m⟩ := g.move
  exact deferred_log p h i g.read m (a.entries p h i g.read m s) s t e

theorem assembled_step (p : Paired yRun bRun yFace bFace P Q U V)
    (h : First (yRun.Level yFace 0) U x) (i : Entry yFace P x)
    (g : Trace yRun bRun P x H l r) (a : Assembly P x H r)
    (s : Provisional H) (t : Tracks yFace bFace x H) (window : Earlier bRun bFace V H → Window H)
    (cmp : ∀ y, U y → ∀ b c d, Trace yRun bRun P y b c d → Frontier.Compared y x b H c l d r) :
    Frontier.Candidate yRun bRun yFace bFace P U x H :=
  step p h i g (fun _ m => a.entries p h i g.read m s) s t window cmp

theorem deferred_write (s : Provisional H) (t : Tagged Codec.forests (supportLeaves H))
    (d : Prepared H J) (w : R5ZSelfPacketBT.writeBT k r = some J) (a : ChargedRows r) : Deferred H :=
  deferred_flat s t d (wrote_rows w a)

theorem deferred_charged (h : First (yRun.Level yFace 0) U x) (g : Trace yRun bRun P x H l r)
    (s : Provisional H) (t : Tracks yFace bFace x H) (d : Prepared H J)
    (w : R5ZSelfPacketBT.writeBT k r = some J) (a : ChargedRows l) : Deferred H := by
  obtain ⟨_,e⟩ := g.move
  have log : Logged P x l r _ := e
  intro c o i p up
  exact deferred_write s (R5ZTipTails.move_indices Codec.words_ok Codec.forests_ok h.live.fin.2 t).1 d w (log.charged a) up
end R5ZFrontBTReturn

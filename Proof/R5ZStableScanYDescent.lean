import R5ZStableScanYCall
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
namespace R5ZStableScanY
open R5Z R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZTipStruct
open R5ZRenameBT (least)
open BTBMS (Forest)
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
variable {w : Y} {m n x : ℕ} {r : Y → Option Forest}
  {log : List (Y × Forest)} {t : YTree} {b : Tree Forest}

abbrev S (r : Y → Option Forest) (m n : ℕ) := stage yCodec bCodec (go r) m n

theorem plain_children {v : List (Tree Forest)} {d : ℕ}
    (e : batch (S r m n).cross (List.replicate d (.mk .dual empty)) = some (log,v)) : log = [] := by
  induction d generalizing log v with
  | zero => exact (Prod.mk.inj (Option.some.inj e)).1.symm
  | succ d ih =>
    rw [List.replicate_succ] at e
    obtain ⟨u,z,a,c,g,h,rfl,_⟩ := unbatch e
    rw [ih h,List.append_nil]
    cases n with
    | zero => contradiction
    | succ n => cases n with
      | zero => contradiction
      | succ n =>
        have l : (S r m (n+2)).cross (.mk .dual empty) =
          some ([], .mk .dual (.mk [] .empty)) := rfl
        exact (Prod.mk.inj (Option.some.inj (g.symm.trans l))).1

theorem no_call {a : ℕ × ℕ} {v : List (ℕ × Packet Forest)}
    (e : batch (S r m n).price [(0,up a)] = some (log,v)) : log = [] := by
  obtain ⟨u,z,y,c,g,h,rfl,_⟩ := unbatch e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
  obtain ⟨⟨l,p⟩,b,w⟩ := Option.map_eq_some_iff.mp g
  obtain ⟨rfl,_⟩ := Prod.mk.inj w.symm
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨k,_,_,f,_,eq⟩ := read_change (f:=go r) (s:=S r m n) (kids:=List.replicate a.1 (.mk .dual empty))
      (x:=List.replicate a.2 1) b
    rw [(Prod.mk.inj eq).1,plain_children f];rfl

theorem inner_call (e : (S r m n).cross evenTree = some (log,b)) : log = [([4],least)] := by
  cases n with
  | zero => contradiction
  | succ n => cases n with
    | zero => contradiction
    | succ n =>
      have t : (S r m (n+2)).cross evenTree =
          some ([([4],least)], .mk (.even two (R5ZTipCompress.BT.frame.body least) []) (.mk [] .empty)) := rfl
      exact (Prod.mk.inj (Option.some.inj (e.symm.trans t))).1

theorem root_call {y : Y} (a : child y x = some t) (e : (S r m n).cross t = some (log,b)) :
    log = [] ∨ log = [([4],least)] := by
  simp only [child,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at a
  obtain ⟨u,_,p,k,rfl⟩ := a
  have z : p = empty ∨ p = .mk [evenTree] [] := by
    rw [lower] at k
    split at k
    · exact .inl (Option.some.inj k).symm
    split at k
    · exact .inr (Option.some.inj k).symm
    contradiction
  obtain ⟨ts,bottom,d⟩ : ∃ ts, charged 0 (charges [u]) p =
      .mk (.odd 0 [(0,up u)] ts) empty ∧ (ts = [] ∨ ts = [evenTree]) := by
    rcases z with rfl|rfl
    · exact ⟨[],rfl,.inl rfl⟩
    exact ⟨[evenTree],rfl,.inr rfl⟩
  rw [bottom] at e
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨i,j,k,l,c,w,eq⟩ := read_cross (s:=S r m n) e
    cases n with
    | zero => contradiction
    | succ n =>
      have low : (S r m (n+1)).change empty = some ([],.mk [] .empty) := rfl
      obtain ⟨v,_,f,_,left,right,q⟩ := read_odd (a:=yCodec) (b:=bCodec) (m:=m) (f:=go r)
        (s:=S r m n) c
      rw [(Prod.mk.inj eq).1,(Prod.mk.inj (Option.some.inj (w.symm.trans low))).1,
        (Prod.mk.inj q).1,no_call left,List.nil_append,List.append_nil]
      rcases d with rfl|rfl
      · exact .inl (Prod.mk.inj (Option.some.inj right)).1.symm
      obtain ⟨_,_,_,_,g,h,rfl,_⟩ := unbatch right
      right;rw [inner_call g,(Prod.mk.inj (Option.some.inj h)).1.symm];rfl

theorem calls {xs : List ℕ} {ts : List YTree} {bs : List (Tree Forest)} {y : Y}
    (a : xs.mapM (child y) = some ts) (e : batch (S r m n).cross ts = some (log,bs)) :
    log = List.replicate log.length ([4],least) ∧ log.length ≤ xs.length := by
  induction xs generalizing ts log bs with
  | nil =>
    obtain rfl := (Option.some.inj a).symm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e).symm
    exact ⟨rfl,le_rfl⟩
  | cons i xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,
      Option.some.injEq] at a
    obtain ⟨t,g,ts,a,rfl⟩ := a
    obtain ⟨u,z,_,_,p,q,rfl,_⟩ := unbatch e
    obtain ⟨b,c⟩ := ih a q
    rcases root_call g p with rfl|rfl
    · exact ⟨b,le_trans c (Nat.le_succ _)⟩
    simp only [List.singleton_append,List.length_cons,List.replicate_succ,List.cons.injEq]
    exact ⟨⟨trivial,b⟩,Nat.succ_le_succ c⟩

theorem small_head : yFace.Fin [4] := by
  have sh : Letter.Double [4] := ⟨[],rfl,by simp⟩
  obtain ⟨s,e,_⟩ := R5ZRenameY.expr sh
  refine ⟨⟨⟨sh,s,e,?_⟩,[],rfl,by intro a i;contradiction⟩,?_⟩
  · intro i d j l t
    have := t.start;have := t.width
    have k := t.bound_end;rw [code_n,len,e] at k
    change j+d < 3 at k;omega
  intro z k
  change z ∈ supportLeaves [4] at k
  exact (List.not_mem_nil k).elim

theorem descent (f : yFace.Fin w) (h : stable w = true) {ts : List YTree} {bs : List (Tree Forest)}
    (a : read w = some ts) (e : resolveTrees yCodec bCodec (go r) w n ts = some (log,bs)) :
    log.length ≤ (R5ZStableEntryY.visibleRoots w).length ∧
    ∀ pair ∈ log, pair = ([4],least) ∧ yFace.Fin pair.1 ∧ pair.1 < w ∧ pair.1.length < w.length := by
  obtain ⟨b,c⟩ := calls (r:=r) (n:=n) (m:=fresh (yCodec.headLeaves w)) a e
  refine ⟨c,?_⟩
  intro pair k
  rw [b] at k
  obtain rfl := (List.mem_replicate.mp k).2
  obtain ⟨v,rfl,_⟩ := f.1.2
  obtain ⟨l,_,_⟩ := stable_iff.mp h
  cases v with
  | nil => contradiction
  | cons => exact ⟨rfl,small_head,List.Lex.cons List.Lex.nil,Nat.succ_lt_succ (Nat.succ_pos _)⟩
end R5ZStableScanY

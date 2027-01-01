import R5ZChargeLabelRead

/-! 对每一个正规整数标签的反向恢复，及与抽象计价器的共同图。 -/
set_option autoImplicit false
namespace R5Z.ChargeLabel
open Cantor Cantor.Form
open Cantor.Small (Label score increase epsilon)
open Ordinal hiding zero
open scoped Ordinal
variable {m i j n : ℕ} {a e t : Term} {x y : Label} {u v : Layer}

theorem split_high (p : Normal score a) (b : score m ≤ val score a) :
    ∃ i e t, a = put e t ∧ Normal score e ∧ Normal score t ∧ first e = some (m+i) ∧
      ∀ k ∈ parts t, val score k ≤ val score e := by
  obtain ⟨j,f,k⟩ := p.find (epsilon m) b
  have l := increase.le_iff_le.mp k
  refine ⟨j-m,?_⟩
  rw [Nat.add_sub_of_le l]
  cases p with
  | empty => contradiction
  | leaf h => exact ⟨_,zero,rfl,.leaf h,.empty,f,by simp [parts]⟩
  | @add e t h q bound s =>
    refine ⟨e,t,?_,h,q,f,bound⟩
    cases e <;> cases t <;> first | rfl | exact (s _ rfl rfl).elim

theorem from_parts (h : Normal score e) (f : first e = some (m+i))
    (b : ∀ k ∈ parts t, val score k ≤ val score e)
    (pu : Valid m u) (eu : (promote m u).term = strip e)
    (pv : Valid m v) (ev : (promote m v).term = t) :
    Valid m (.tree i u v) ∧ (promote m (.tree i u v)).term = put e t := by
  have cap : ∀ j ∈ Charge.trace u, j ≤ i := by
    intro j r
    have z := (pu.high j).mpr r
    rw [pu.written,eu] at z
    have l := (supported (divide h).1 _ z).2
    have w := (divide h).2
    have ne : val score e < score (m+i+1) := (low_iff h).mp
      (fun j m => Nat.lt_succ_of_le ((maximum h f).2 j m))
    have lt := increase.lt_iff_lt.mp (l.trans_lt ((le_add_self.trans_eq w).trans_lt ne))
    omega
  have eq : score (m+i) + (table m).val u = val score e := by
    have w := (divide h).2
    rw [price,f,Option.map_some,Option.getD_some] at w
    rw [← pu.spec.2.1,eu,w]
  have le : score m ≤ val score e := by
    rw [← eq];exact (increase.monotone (Nat.le_add_right _ _)).trans le_self_add
  have sorted := (pv.spec.2.2 _ le).mpr (by rw [ev];exact b)
  refine ⟨.tree pu pv cap (by rw [eq];exact sorted),?_⟩
  obtain ⟨p,k⟩ := prefix_spec (m+i) pu.spec.1
  rw [pu.spec.2.1,eq] at k
  rw [tree_eq,p.unique (fun _ _ _ s => increase.injective s) h k,ev]

theorem readAt_spec (p : Normal score a) (b : Enough n a) :
    Valid m (readAt m n a) ∧ (promote m (readAt m n a)).term = a := by
  induction n generalizing a with
  | zero =>
    obtain rfl := b.resolve_left (depth_pos _).not_ge
    exact ⟨.low .empty (by simp [number,leaves]),by change (promote m (.low [])).term = _;rw [promote];rfl⟩
  | succ n ih =>
    rcases lt_or_ge (val score a) (score m) with l|g
    · have q := (low_iff p).mpr l
      rw [read_low b.next p q,promote]
      exact ⟨.low (by rw [p.rebuild];exact p) (by rw [p.rebuild];exact q),p.rebuild⟩
    obtain ⟨i,e,t,rfl,h,q,f,s⟩ := split_high p g
    obtain ⟨k,w⟩ := enough_children b
    obtain ⟨pu,eu⟩ := ih (divide h).1 k
    obtain ⟨pv,ev⟩ := ih q w
    rw [read_high b h f]
    exact from_parts h f s pu eu pv ev

theorem read_spec (m : ℕ) (p : Normal score x.term) :
    Valid m (read m x) ∧ (write m (read m x)).term = x.term := by
  obtain ⟨h,e⟩ := readAt_spec (m:=m) p (.inl x.bound)
  exact ⟨h,h.written.trans e⟩

/-- `write` 与 `read` 的同一张图。 -/
theorem graph (m : ℕ) (x : Label) (u : Layer) :
    (Valid m u ∧ (write m u).term = x.term) ↔ (Normal score x.term ∧ read m x = u) := by
  constructor
  · rintro ⟨p,q⟩
    exact ⟨by rw [← q,p.written];exact p.spec.1,p.read_eq q.symm⟩
  rintro ⟨p,rfl⟩
  exact read_spec m p

theorem Valid.rank (p : Valid m u) : val score (write m u).term = (table m).val u := by
  rw [p.written,p.spec.2.1]

theorem Valid.normal (p : Valid m u) : Normal score (write m u).term := by
  rw [p.written];exact p.spec.1

theorem Valid.compare (p : Valid m u) (q : Valid m v) :
    before lt (write m u) (write m v) = true ↔ (table m).val u < (table m).val v := by
  rw [before_iff accurate p.normal q.normal,p.rank,q.rank]

theorem Valid.unique (p : Valid m u) (q : Valid m v) :
    (table m).val u = (table m).val v ↔ u = v := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  have w := p.normal.unique (fun _ _ _ e => increase.injective e) q.normal
    (p.rank.trans (h.trans q.rank.symm))
  exact p.inverse.symm.trans (q.read_eq w)

theorem read_render {c : Code} (r : Charge.Reduced c) (p : Valid m (Charge.read c))
    (w : x.term = render m c) (b : codeCost c ≤ n) :
    Normal score x.term ∧ read m x = Charge.decode n c := by
  rw [Charge.decode_ok b]
  exact (graph _ _ _).mp ⟨p,by rw [p.written,p.render_pack,Charge.pack_read r,w]⟩

theorem read_encode (p : Valid m u) (b : layerCost u ≤ n)
    (w : x.term = render m (Charge.encode n u)) :
    read m x = Charge.decode (3*n) (Charge.encode n u) := by
  rw [Charge.decode_encode b]
  exact p.read_eq (w.trans (p.encode b).symm)

theorem Valid.absorption (p : Valid m u) (cap : ∀ j ∈ Charge.trace u, j ≤ i) :
    skip (m+i) ((packet m u).1 ++ pieces (packet m u).2) = Charge.absorbs i (Charge.pack u) := by
  rw [← Charge.dropHead_eq,← p.skip_eq cap]
  exact skip_prefix _ _ _ _ p.sequence p.spec.1

theorem Valid.step_graph (p : Valid m u) (cap : ∀ j ∈ Charge.trace u, j ≤ i) :
    let e := (step (m+i) (packet m u).1 (packet m u).2).term
    Normal score e ∧ val score e = score (m+i) + (table m).val u ∧
      highest e = some (m+i) ∧ erase (m+i) e = (write m u).term ∧
      e = render m (Charge.charge i (Charge.pack u)) := by
  dsimp only
  rw [step_prefix (m+i) _ _ _ p.sequence p.spec.1]
  obtain ⟨h,q⟩ := prefix_spec (m+i) p.spec.1
  have b : val score (promote m u).term < score (m+i+1) :=
    p.spec.2.1.trans_lt (p.bound (i:=i+1) (fun j k => Nat.lt_succ_of_le (cap j k)))
  rw [p.spec.2.1] at q
  refine ⟨h,q,(highest_eq h).trans (prefix_first p.spec.1 b),
    (prefix_erase p.spec.1 b).trans p.written.symm,?_⟩
  rw [prefix_eq _ p.spec.1,p.skip_eq cap,Charge.dropHead_eq,p.render_pack,Charge.charge]
  split
  · rfl
  rw [render_put];rfl

def project (m j : ℕ) : Option ℕ := if m ≤ j then some (j-m) else none

theorem Valid.traces (p : Valid m u) :
    (leaves (write m u).term).filter (· < m) = oldLeaves u ∧
    (leaves (write m u).term).filterMap (project m) = Charge.codeTrace (Charge.pack u) := by
  rw [p.written]
  induction p with
  | @low l _ q =>
    rw [promote,oldLeaves,Cantor.Table.collect_eq (height_eq _).le]
    change (leaves (number l)).filter _ = _ ∧ (leaves (number l)).filterMap _ = []
    exact ⟨List.filter_eq_self.mpr (fun j k => decide_eq_true (q j k)),
      List.filterMap_eq_nil_iff.mpr (fun j k => if_neg (q j k).not_ge)⟩
  | @tree i u v pu _ c _ iu iv =>
    rw [tree_eq,leaves_put,oldLeaves,List.filter_append,List.filterMap_append,iv.1,iv.2,
      Charge.pack_tree,Charge.trace_put,prefix_eq _ pu.spec.1,pu.skip_eq c,Charge.dropHead_eq,
      Charge.charge]
    split
    · rw [iu.1,iu.2]; exact ⟨rfl,rfl⟩
    rw [leaves_put,Charge.trace_put]
    have q : leaves (atom (m+i)) = [m+i] := rfl
    have b := Nat.le_add_right m i
    simp only [q,List.singleton_append,List.filter_cons,decide_eq_true_eq,if_neg b.not_gt,
      List.filterMap_cons,project,if_pos b,Nat.add_sub_cancel_left,iu.1]
    rw [iu.2]
    exact ⟨trivial,rfl⟩

theorem Valid.first_high (p : Valid m u) (f : ℕ → Bool) :
    ((leaves (write m u).term).filterMap (project m)).find? f = (Charge.trace u).find? f := by
  rw [p.traces.2,Charge.first]

/-- 给低尾重建可执行的预算。保留原构造子，单项折叠已在 `number` 内完成。 -/
def copyMore (a b : Label) : Label :=
  ⟨more a.term b.term,max a.budget b.budget + 1,
    Nat.succ_le_succ (max_le_max a.bound b.bound)⟩

def copyStep (prev : Term → Label) : Term → Label
  | zero => Sized.nil
  | atom j => Sized.single j
  | more e t => copyMore (prev e) (prev t)

def copyAt : ℕ → Term → Label :=
  Nat.rec (motive:=fun _ => Term → Label) (fun _ => Sized.nil) (fun _ => copyStep)

theorem copy_exact (b : depth a ≤ n) : copyAt n a = sized a := by
  induction n generalizing a with
  | zero => exact ((depth_pos _).not_ge b).elim
  | succ n ih =>
    change copyStep (copyAt n) a = _
    cases a with
    | zero | atom => rfl
    | more e t =>
      change max (depth e) (depth t) + 1 ≤ n+1 at b
      rw [copyStep,ih (a:=e) (by omega),ih (a:=t) (by omega)]
      rfl

def packetStep (m n : ℕ) (prev : Layer → List Label × Label) : Layer → List Label × Label
  | .low l => ([],copyAt (n+1) (number l))
  | .tree i u v =>
    let kids := prev u
    let rest := prev v
    (step (m+i) kids.1 kids.2 :: rest.1, rest.2)

def packetAt (m : ℕ) : ℕ → Layer → List Label × Label :=
  Nat.rec (motive:=fun _ => Layer → List Label × Label) (fun _ => ([],Sized.nil)) (packetStep m)

def writeAt (m n : ℕ) (u : Layer) : Label :=
  let w := packetAt m n u
  Sized.collect (w.1 ++ pieces w.2)

noncomputable def budget : Layer → ℕ
  | .low l => depth (number l)
  | .tree _ u v => max (budget u) (budget v) + 1

theorem packet_exact (b : budget u ≤ n) : packetAt m n u = packet m u := by
  induction u generalizing n with
  | low l =>
    rw [budget] at b
    cases n with
    | zero => exact ((depth_pos _).not_ge b).elim
    | succ n =>
      change ([],copyAt (n+1) (number l)) = _
      rw [copy_exact b,packet]
  | tree i u v iu iv =>
    rw [budget] at b
    cases n with
    | zero => omega
    | succ n =>
      change packetStep m n (packetAt m n) (.tree i u v) = _
      rw [packetStep,iu (n:=n) (by omega),iv (n:=n) (by omega),packet]

theorem write_exact (b : budget u ≤ n) : writeAt m n u = write m u := by
  simp only [writeAt,packet_exact b,write]

theorem graphAt (m : ℕ) (x : Label) (b : budget u ≤ n) :
    (Valid m u ∧ (writeAt m n u).term = x.term) ↔ (Normal score x.term ∧ read m x = u) := by
  rw [write_exact b,graph]

theorem restoreAt (m : ℕ) (p : Normal score x.term) (b : budget (read m x) ≤ n) :
    (writeAt m n (read m x)).term = x.term :=
  ((graphAt m x b).mpr ⟨p,rfl⟩).2

theorem read_budget (p : Normal score a) (b : Enough n a) : budget (readAt m n a) ≤ n+1 := by
  induction n generalizing a with
  | zero =>
    change budget (.low []) ≤ 1
    rw [budget]; exact le_rfl
  | succ n ih =>
    rcases lt_or_ge (val score a) (score m) with l|g
    · rw [read_low b.next p ((low_iff p).mpr l),budget,p.rebuild]
      exact b.next.trans (Nat.le_succ _)
    obtain ⟨i,e,t,rfl,h,q,f,_⟩ := split_high p g
    obtain ⟨k,w⟩ := enough_children b
    rw [read_high b h f,budget]
    exact Nat.succ_le_succ (max_le (ih (divide h).1 k) (ih q w))

theorem restore (m : ℕ) (p : Normal score x.term) :
    (writeAt m (x.budget+1) (read m x)).term = x.term :=
  restoreAt m p (read_budget p (.inl x.bound))

theorem front_parts (h : Normal score a) :
    front a = some (e,t) ↔ parts a = e :: parts t ∧ Normal score t := by
  constructor
  · intro g
    cases h with
    | empty => contradiction
    | leaf => cases g;exact ⟨rfl,.empty⟩
    | add _ p _ _ => cases g;exact ⟨rfl,p⟩
  rintro ⟨g,p⟩
  have eq : a = put e t := by
    calc
      _ = number (parts a) := h.rebuild.symm
      _ = number (e :: parts t) := congrArg number g
      _ = put e t := congrArg (put e) p.rebuild
  rw [eq,front_put]

end R5Z.ChargeLabel

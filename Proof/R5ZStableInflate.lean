import R5ZStableInflateWord

/-! 稳定实头到单高链的逐项输入、正逆与履历。 -/
set_option maxHeartbeats 1700000
namespace R5ZStableInflate
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {R : Stack} {k n : ℕ} {ts : List BTree}

theorem read_once {d : Forest} {us : List BTree} (a : ReadHead d ts) (b : ReadHead d us) : ts = us := by
  obtain ⟨J,q,w⟩ := a
  obtain ⟨K,t,v⟩ := b
  obtain rfl := inflate_once q t
  exact w.2.1.unique v.2.1

theorem back_iff (a : ReadHead (letter k) ts) (d : Forest) : BackHead ts d ↔ d = letter k := by
  obtain ⟨J,q,w⟩ := a
  obtain ⟨R,rfl,u,l⟩ := (classified k).mp q
  obtain ⟨L,y,_⟩ := u.native_result (by intro g;rw [g] at l;contradiction)
  have e := deflate u l y
  have r : encodeHead (decodeHead (letter k)) = letter k := by rw [decoded,encoded]
  constructor
  · rintro ⟨K,F,M,f,b,rfl⟩
    obtain rfl := (read_write w K).mp f
    rw [(deflate_once b e).1,r]
  rintro rfl;exact ⟨_,_,_,(read_write w _).mpr rfl,e,r⟩

theorem roundtrip (k : ℕ) : RealHead (letter k) ∧ stable (letter k) = true ∧ FiniteLeaves (letter k) ∧
    ∃! ts, ReadHead (letter k) ts ∧ Spine 0 (k+1) ts ∧
      (∀ d, BackHead ts d ↔ d = letter k) ∧ (∀ j, ReadHead (letter j) ts ↔ j = k) := by
  obtain ⟨R,u,l⟩ := exists_ladder 0 0 (k+1)
  obtain ⟨ts,⟨q,_⟩,_⟩ := packet u
  have a : ReadHead (letter k) ts := ⟨_,inflate u l,q⟩
  refine ⟨real _,letter_stable _,finite _,ts,⟨a,read_size a,back_iff a,?_⟩,fun _ b => read_once b.1 a⟩
  intro j;exact ⟨fun b => Nat.succ.inj ((read_size b).size (read_size a)),by rintro rfl;exact a⟩

theorem spine_unique {x : ℕ} {us : List BTree} (a : Spine x k ts) (b : Spine x k us) : ts = us := by
  induction a generalizing us with
  | nil => cases b;rfl
  | cons _ ih => cases b with | cons t => rw [ih t]

theorem read_iff : ReadHead (letter k) ts ↔ Spine 0 (k+1) ts := by
  refine ⟨read_size,fun b => ?_⟩
  obtain ⟨_,_,_,_,⟨a,c,_⟩,_⟩ := roundtrip k
  rw [spine_unique b c];exact a

theorem write_spine (b : Spine 0 (k+1) ts) (d : Forest) : BackHead ts d ↔ d = letter k :=
  back_iff (read_iff.mpr b) d

/-- 初态及每次写回新段都给出所有实槽的时点判据，不要求 Needed、Eligible。 -/
theorem history_slots (a : Ladder 0 0 R) (l : R.length = k+1) :
    Inflate (decodeHead (letter k)) (forest ([]::R)) ∧ (∀ i ≤ R.length, Public ([]::R) i) ∧
    ∃ L, Deflate (forest ([]::R)) (decodeHead (letter k)) L ∧ L.length = k ∧
      Finished [] [] (forest R) L ∧ Complete 0 (k+1) L ∧
      ∀ G, G = forest R ∨ (∃ t ∈ L, G = t.new) →
        ∀ B c F i, Place 1 G B c F → i < c.length →
          (Exit ([[]] ++ B) c i 0 ↔ B = [] ∧ i+1 = c.length) ∧
          (PhysBT.Bound 0 (forest R) (log 0 L) ([[]] ++ B) c i F ↔ F = Tree.empty ∨ i+1 = c.length) := by
  obtain ⟨L,y,f,v,_⟩ := a.native_result (by intro g;rw [g] at l;contradiction)
  rw [Nat.zero_add,l] at v
  refine ⟨inflate a l,fun _ le => public_chain a le,L,deflate a l y,by have := v.count;omega,f,v,?_⟩
  intro G m B c F i p b
  rcases m with rfl|⟨t,h,rfl⟩
  · exact ⟨exit_iff a p,bound_iff v f.trace a (by omega) p b⟩
  obtain ⟨_,_,_,r⟩ := v.writes _ h
  rw [← unpack t.new] at p
  exact ⟨exit_iff r.shape p,bound_iff v f.trace r.shape r.length p b⟩

end R5ZStableInflate

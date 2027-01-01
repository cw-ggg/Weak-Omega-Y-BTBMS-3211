import R5ZStableCrownBTNative
set_option maxHeartbeats 1800000
namespace R5ZStableCrownBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5ZStableInflate
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {d D W V J H K : Forest} {s : List Key} {R P T B : Stack} {a c l : Column} {z p q x : ℕ}
open R5ZStableBT (decodeHead stable decode_std)
open R5Z.HistStart.Bare
variable {z u j : ℕ} {path ns : List ℕ} {ts : List BTree} {Y : Column} {r : Charges}

/-- 直接在实表上检查付款父名和双宿主段。 -/
def FeesAt (z : ℕ) (path : List ℕ) (Y : Column) : Prop :=
  ∀ e ∈ Y, e.1 ∈ path ∧ e.2 = forest (List.replicate e.2.cols.length (bar z 2))

/-- 名次从补裸后的第二父取得。高低分段只查孩子的名次数列，不依赖已读出的包。 -/
inductive PacketRows : ℕ → ℕ → List ℕ → Stack → List ℕ → Prop where
  | nil {z u : ℕ} {path : List ℕ} : PacketRows z u path [] []
  | node {z u p j : ℕ} {path high low tail : List ℕ} {c Y : Column} {T B S : Stack} :
      Pad u c p Y → Noninc (tokens (priceRow z c)) → p ∈ path → j = path.idxOf p →
      FeesAt z (path.take (j+1)) Y → B = (PhysBT.body z T).cols → T = B ++ S →
      PacketRows (z+1) z (path.take (j+1) ++ [z]) B (high ++ low) →
      (∀ k ∈ high, 2*j+1 < k) → (∀ k ∈ low, k ≤ 2*j+1) →
      PacketRows (z+1+B.length) u path S tail → PacketRows z u path (c::T) ((2*j+1)::tail)

def Numbers (ts : List BTree) (ns : List ℕ) : Prop :=
  ts.map (fun t => match t with | .mk tip _ => tip.k) = ns

theorem fee_domain : FeesAt z path Y ↔ ∃ r, List.Forall₂ (ReadFee z path) Y r := by
  induction Y with
  | nil => exact ⟨fun _ => ⟨[],.nil⟩,fun _ => by simp [FeesAt]⟩
  | cons e Y ih =>
    rw [FeesAt,List.forall_mem_cons]
    constructor
    · rintro ⟨⟨m,t⟩,l⟩
      obtain ⟨r,p⟩ := ih.mp l
      exact ⟨(path.idxOf e.1,_)::r,.cons ⟨m,rfl,t,rfl⟩ p⟩
    rintro ⟨_,p⟩;cases p with
    | cons h y => exact ⟨⟨h.1,h.2.2.1⟩,ih.mpr ⟨_,y⟩⟩

theorem number_test (a : Numbers ts ns) (Q : ℕ → Prop) :
    (∀ n ∈ ns, Q n) ↔ (∀ t ∈ ts, ∀ tip low, t = .mk tip low → Q tip.k) := by
  unfold Numbers at a;subst ns
  constructor
  · rintro h _ m tip low rfl;exact h _ (List.mem_map_of_mem m)
  intro h n m
  obtain ⟨⟨tip,low⟩,u,rfl⟩ := List.mem_map.mp m
  exact h _ u _ _ rfl

theorem PacketRows.read (a : PacketRows z u path R ns) : ∃ ts, Reads z u path R ts ∧ Numbers ts ns := by
  induction a with
  | nil => exact ⟨[],.nil,rfl⟩
  | @node z u p j path high low tail c Y T B S pad ord m idx fees b eq _ hi lo _ down rest =>
    obtain ⟨r,y⟩ := fee_domain.mp fees
    obtain ⟨ls,g,d⟩ := down
    obtain ⟨us,v,e⟩ := rest
    obtain ⟨H,L,rfl,t,l⟩ := List.map_eq_append_iff.mp d
    have h : R5ZStableInflate.Higher j H := (number_test t (fun n => 2*j+1 < n)).mp hi
    have o : Lower j L := (number_test l (fun n => n ≤ 2*j+1)).mp lo
    exact ⟨_,.node pad ord m idx y b eq g h o v,congrArg (List.cons (2*j+1)) e⟩

theorem Reads.rows (a : Reads z u path R ts) : ∃ ns, PacketRows z u path R ns ∧ Numbers ts ns := by
  induction a with
  | nil => exact ⟨[],.nil,rfl⟩
  | @node z u p j path c Y T B S r hs ls us pad ord mem idx pay body eq _ hi lo _ down tail =>
    obtain ⟨_,v,e⟩ := tail
    obtain ⟨ns,g,d⟩ := down
    unfold Numbers at d;subst ns;rw [List.map_append] at g
    have h := (number_test (ts:=hs) rfl (fun n => 2*j+1 < n)).mpr hi
    have l := (number_test (ts:=ls) rfl (fun n => n ≤ 2*j+1)).mpr lo
    exact ⟨_,.node pad ord mem idx (fee_domain.mpr ⟨_,pay⟩) body eq g h l v,
      congrArg (List.cons (2*j+1)) e⟩

/-- 外层枚举只用 [0] 作祖先，第二父在表已保证所有外根标号为 1。 -/
theorem outer_ones (a : PacketRows z 0 [0] R ns) : ∀ k ∈ ns, k = 1 := by
  generalize eq : [0] = path at a
  generalize eu : 0 = u at a
  induction a with
  | nil => simp
  | node _ _ mem idx _ _ _ _ _ _ _ _ ih =>
    cases eq
    rw [List.mem_singleton.mp mem] at idx
    rw [List.forall_mem_cons,idx]
    exact ⟨by decide,ih rfl eu⟩

def PacketDomain (D : Forest) : Prop := D.cols.head? = some [] ∧ ∃ ns, PacketRows 1 0 [0] D.cols.tail ns

theorem packet_domain : PacketDomain D ↔
    ∃! ts, ReadBT D ts ∧ (∀ J, WriteBT ts J ↔ J = D) := by
  constructor
  · rintro ⟨h,ns,r⟩
    obtain ⟨ts,b,n⟩ := r.read
    have a : ReadBT D ts := ⟨h,b,(number_test n (fun i => i = 1)).mp (outer_ones r)⟩
    exact ⟨ts,⟨a,read_write a⟩,fun _ t => t.1.2.1.unique b⟩
  rintro ⟨_,⟨b,_⟩,_⟩
  obtain ⟨ns,r,_⟩ := b.2.1.rows
  exact ⟨b.1,ns,r⟩

theorem head_domain (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d) :
    (∃ J, Inflate (decodeHead d) J ∧ PacketDomain J) ↔
      ∃! ts, ReadHead d ts ∧ ∀ E, BackHead ts E ↔ E = d := by
  constructor
  · rintro ⟨J,i,t⟩
    obtain ⟨ts,⟨r,_⟩,_⟩ := packet_domain.mp t
    have g : ReadHead d ts := ⟨J,i,r⟩
    have a := recovered u h f g
    exact ⟨_,⟨g,a.2⟩,fun _ j => (a.1 _).mp j.1⟩
  rintro ⟨_,⟨⟨J,i,r⟩,_⟩,_⟩
  obtain ⟨n,v,_⟩ := r.2.1.rows
  exact ⟨J,i,r.1,n,v⟩
end R5ZStableCrownBT

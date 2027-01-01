import R5ZGraftBTSupply

/-! 从各头、各值的资格与 Named.Ordered 递归恢复整片的逐项供应与同胞序。 -/
set_option maxHeartbeats 1800000
namespace R5ZGraftBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZTreeBT
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
open R5ZBTAdmit
variable {d e h v A F G E : Forest} {b : Column} {cs ds bs ts : List Column} {r p n q i j k : ℕ}
variable {c o a z : ColAddr} {x y : Cut} {es : List Forest}
variable {s t : T} {w : Layer}

def Form (t : T) := (∀ h ∈ Named.heads t, RealHead h) ∧ Codec.Native B (Named.values t)

theorem Form.parts (f : Form (.node h s t)) : RealHead h ∧ Form s ∧ Form t := by
  obtain ⟨u,y⟩ := List.forall_mem_cons.mp f.1
  obtain ⟨a,b⟩ := List.forall_mem_append.mp y
  obtain ⟨i,j⟩ := List.forall_mem_append.mp f.2
  exact ⟨u,⟨a,i⟩,b,j⟩

theorem Form.last (f : Form (.tail v)) : Native v := by
  obtain ⟨x,r⟩ := f.2 _ (.head _);exact ⟨x,r.symm⟩

theorem Form.shape (f : Form t) : Shape t := by
  induction t with
  | tail => exact .tail (base f.last)
  | node _ _ _ a b =>
    obtain ⟨v,x,y⟩ := f.parts
    exact .node (clean v) (a x) (b y)

theorem Form.mem (f : Form t) (m : e ∈ (unpack t).kids) : head e ∈ Named.heads t := by
  induction t with
  | tail => contradiction
  | node h s t _ b =>
    obtain ⟨v,x,y⟩ := f.parts
    change e ∈ join h (unpack s) :: (unpack t).kids at m
    rcases List.mem_cons.mp m with rfl|m
    · rw [(split_join (clean v) x.shape.blocks).1];exact .head _
    exact .tail _ (List.mem_append_right _ (b y m))

def Prepared (w : Layer) := Desc w.kids ∧ Native w.val ∧ ∀ e ∈ w.kids, Supplied e

theorem Prepared.data (v : Prepared w) : R5ZTreeBT.Ready w :=
  ready v.1 v.2.1 (fun e m => R5ZTreeBT.data (v.2.2 e m))

theorem Prepared.form (v : Prepared w) : Form (packet w) :=
  ⟨packet_real (fun e m => ⟨v.2.2 e m,all_real (v.2.2 e m)⟩),v.data.native⟩

theorem following (u : RealHead h) (f : Form s) (g : Form t) (r : Named.Next h s t)
    (v : Desc (unpack t).kids) : Desc (join h (unpack s) :: (unpack t).kids) := by
  cases t with
  | tail => exact List.pairwise_singleton _ _
  | node j t b =>
    obtain ⟨y,a,_⟩ := g.parts
    have z : join j (unpack t) ≤ join h (unpack s) := by
      rcases r with k|⟨rfl,k⟩
      · exact ((single_lt (clean y) (clean u) a.shape f.shape).mpr (.inl k)).le
      rcases k with rfl|k
      · exact le_rfl
      exact ((single_lt (clean y) (clean u) a.shape f.shape).mpr (.inr ⟨rfl,k⟩)).le
    refine List.pairwise_cons.mpr ⟨?_,v⟩
    intro d m
    rcases List.mem_cons.mp m with rfl|m
    · exact z
    exact ((List.pairwise_cons.mp v).1 _ m).trans z

theorem prepared (f : Form t) (l : Named.Ordered t) : Prepared (unpack t) := by
  induction t with
  | tail => exact ⟨.nil,f.last,fun _ m => (List.not_mem_nil m).elim⟩
  | node h s t a b =>
    obtain ⟨v,x,y⟩ := f.parts
    cases l with
    | node i j k r =>
      obtain ⟨d,e,g⟩ := a x i
      obtain ⟨ds,es,gs⟩ := b y j
      exact ⟨following v x y r ds,es,List.forall_mem_cons.mpr
        ⟨put v d g (fun _ m => k _ (x.mem m)) e,gs⟩⟩

theorem inverse (f : Form t) (o : Named.Ordered t) (b : Named.height t ≤ n) :
    back n t = w ↔ Prepared w ∧ packet w = t := by
  rw [back_eq b]
  constructor
  · rintro rfl;exact ⟨prepared f o,f.shape.inverse⟩
  rintro ⟨v,rfl⟩;exact v.data.back
end R5ZGraftBT

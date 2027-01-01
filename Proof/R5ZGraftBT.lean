import R5ZGraftBTForm

/-! 普通 BTBMS 单节点反向图。步数界只用于可执行的回装。 -/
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

def singleNode (h : Forest) (s : T) : T := .node h s nilT

theorem single_inverse (f : Form (singleNode h s)) (o : Named.Ordered (singleNode h s))
    (b : Named.height (singleNode h s) ≤ n) :
    R5ZTreeBT.pack n (singleNode h s) = d ↔ Supplied d ∧ tree d = singleNode h s := by
  have p := (prepared f o).2.2 _ (.head _)
  change Supplied (join h (unpack s)) at p
  obtain ⟨a,y,_⟩ := f.parts
  unfold singleNode at *
  rw [pack_eq b]
  constructor
  · rintro rfl;exact ⟨p,by rw [← pack_eq b,tree_pack (clean a) y.shape b]⟩
  rintro ⟨u,e⟩
  have q := (data u).single
  rw [tree_eq u.1] at e
  obtain ⟨rfl,rfl,_⟩ := Named.node.inj e;exact q

theorem image : (∃ d, Supplied d ∧ tree d = t) ↔
    Form t ∧ Named.Ordered t ∧ ∃ h s, t = singleNode h s := by
  constructor
  · rintro ⟨d,u,rfl⟩;exact ⟨⟨all_real u,native_tree u⟩,ordered u,_,_,tree_eq u.1⟩
  rintro ⟨f,o,h,s,rfl⟩;exact ⟨_,(single_inverse f o le_rfl).mp rfl⟩

theorem graph (l : width d+1 ≤ n) : Supplied d ∧ tree d = t ↔
    Form t ∧ Named.Ordered t ∧ (∃ h s, t = singleNode h s) ∧ Named.height t ≤ n ∧ R5ZTreeBT.pack n t = d := by
  constructor
  · rintro ⟨u,rfl⟩;exact ⟨⟨all_real u,native_tree u⟩,ordered u,⟨_,_,tree_eq u.1⟩,
      (height_tree u.1).trans l,(data u).pack_tree l⟩
  rintro ⟨f,o,⟨h,s,rfl⟩,b,r⟩;exact (single_inverse f o b).mp r

theorem packet_image : (∃ w, Prepared w ∧ packet w = t) ↔ Form t ∧ Named.Ordered t := by
  constructor
  · rintro ⟨w,v,rfl⟩;exact ⟨v.form,v.data.ordered⟩
  rintro ⟨f,o⟩;exact ⟨_,prepared f o,f.shape.inverse⟩
end R5ZGraftBT

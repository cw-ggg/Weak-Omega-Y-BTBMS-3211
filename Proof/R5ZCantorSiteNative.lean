import R5ZCantorSiteReverse
import R5ZTreeSY
import R5ZTreeSB
import R5ZGraftBT
/-! Actual §3.2 letter trees, including the converse ordinary graft theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Cantor.Queries.Site
open Weak (Word)
open BTBMS (Forest)

def ySite : Site Word :=
  ⟨weak,Codec.words,[],R5ZTreeY.tree,R5ZTreeY.pack,fun d => d.length+1⟩

def bSite : Site Forest :=
  ⟨ordinary,Codec.forests,.empty,R5ZTreeBT.tree,R5ZTreeBT.pack,BTBMS.Scan.mu⟩

theorem weak_source : ySite.Source Y R5ZYFirst.Native R5ZZoneYRun.RealHead where
  ready := Codec.word_ready
  raw := Named.words_order
  one _ v := ⟨_,_,R5ZTreeSY.single_node v⟩
  good _ v := (R5ZTreeY.native_tree v).1
  real _ v := R5ZTreeSY.heads v
  recover _ v _ k := (R5ZTreeSY.recover v k).2
  order _ _ v w := (R5ZTreeY.tree_order (R5ZYFirst.native_iff.mp v) (R5ZYFirst.native_iff.mp w)).symm

theorem ordinary_source : bSite.Source B R5ZSupportBT.Supplied R5ZZoneBTRun.RealHead where
  ready := Codec.forest_ready
  raw := Named.forests_order
  one _ v := R5ZTreeSB.single v
  good d v := by
    have h := R5ZTreeBT.admissible v
    exact ⟨⟨List.forall_mem_singleton.mpr (R5ZTreeSB.height_mu v),h.native⟩,h.ordered⟩
  real _ v := R5ZTreeSB.all_real v
  recover _ v _ k := R5ZTreeSB.recover v k
  order _ _ v w := R5ZTreeBT.order v w

theorem weak_support : ySite.Support R5ZYFirst.Native := fun _ v _ => R5ZTreeSY.support_iff v

theorem ordinary_support : bSite.Support R5ZSupportBT.Supplied := fun _ v _ => R5ZTreeSB.support_iff v

theorem weak_graft : ySite.Graft Y R5ZYFirst.Native R5ZZoneYRun.RealHead := by
  intro t h r n a
  have v : Codec.Native Y (Named.values t) := by simpa using a.native
  exact (R5ZTreeSY.recover_iff r v (a.ordered _ List.mem_cons_self) h (a.depth _ List.mem_cons_self)).mp rfl

theorem ordinary_graft : bSite.Graft B R5ZSupportBT.Supplied R5ZZoneBTRun.RealHead := by
  intro t h r n a
  obtain ⟨k,s,rfl⟩ := h
  have v : Codec.Native B (Named.values (.node k s (.tail bSite.empty))) := by simpa using a.native
  exact (R5ZGraftBT.single_inverse (h:=k) (s:=s) ⟨r,v⟩ (a.ordered _ List.mem_cons_self)
    (a.depth _ List.mem_cons_self)).mp rfl

theorem weak_empty : ySite.Empty bSite := by intro f;rfl

theorem ordinary_empty : bSite.Empty ySite := by intro f;rfl

abbrev Heads (g : WeakMap) (j : OrdinaryMap) :=
  Pair weak Y R5ZZoneYRun.RealHead ordinary B R5ZZoneBTRun.RealHead g j

def transportY (g : WeakMap) : WeakMap := ySite.letter bSite g
def transportB (j : OrdinaryMap) : OrdinaryMap := bSite.letter ySite j

theorem Heads.letters {g : WeakMap} {j : OrdinaryMap} (p : Heads g j) :
    Letters (transportY g) (transportB j) :=
  pair weak_source ordinary_source weak_support ordinary_support ordinary_graft weak_empty
    weak_graft ordinary_empty p

end R5Z.Cantor.Queries.Site

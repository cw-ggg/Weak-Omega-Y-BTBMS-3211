import R5ZFrontBTGateBook

/-! 候选只读局部形状、重挂安全性和普通片的标准值。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontBTGate
open BTBMS R5Z R5Z.Cantor R5ZFan R5ZSupportBT R5ZBTZone R5ZRaisedBT
open R5ZZoneBTRun hiding cut
open R5Z.Cantor.Codec (forests forests_ok)
open R5ZStableBT (decodeHead encodeHead Original stable stable_iff)
open R5ZRaiseImageBT (SafeHead)
open R5ZTreeBT (CleanHead book)
variable {H x f : Forest} {n : ℕ}

structure Shape (H : Forest) : Prop where
  clean : CleanHead H
  literal : stable H = true
  safe : SafeHead H
  standard : Standard H

theorem of_real (a : RealHead H) (s : stable H = true) : Shape H :=
  ⟨R5ZTreeSB.clean a,s,promo_safe a.1,R5ZBTMaterial.standard a.1⟩

theorem Shape.layers (s : Shape H) : (lifted H).2 = (values H).map plain := by
  change (read true [none,some 0] 1 H.cols.tail).2 = _
  obtain ⟨cs,k⟩ := s.clean.1.start
  rw [R5ZStableBT.ordinary (stable_iff.mp s.literal).2.2.2,read_names,values_eq,names_eq k,k];rfl

theorem original (s : Shape H) : pack H (values H) = some (decodeHead H) ∧
    AtRoot (Original H) H (decodeHead H) ∧ encodeHead (decodeHead H) = H := by
  have a : Paired (Original H) (lifted H).2 (values H) := by
    rw [s.layers,Paired,List.forall₂_map_left_iff]
    exact List.forall₂_iff_get.mpr ⟨rfl,fun _ i _ => ⟨⟨rfl,List.getElem_mem i⟩,positive H _ (List.getElem_mem i)⟩⟩
  have i : Inverse [some 0] [0] := empty_inverse.push
  obtain ⟨ds,b,w⟩ := written s.safe start_link rfl i a
  specialize w []
  rw [List.append_nil,List.length_singleton] at w
  let y : Forest := .node ([]::ds)
  have g : pack H (values H) = some y := by
    change finish ((write [0] 1 (read true [none,some 0] 1 H.cols.tail).1 ((values H).map plain)).bind
      (fun q => some ([]::q.1,q.2))) = _
    rw [w];rfl
  have al : AtRoot (Original H) H y := b
  have eq : encodeHead y = H := by
    have next : R5ZRaisedBT.Next [none,some 0] (·-1) := by
      intro j m;have l : j < 2 := m.lt
      by_cases z : j = 0
      · subst j;obtain ⟨_,e⟩ := m;simp at e
      change j-1+1 = j;omega
    obtain ⟨cs,k⟩ := s.clean.1.start
    rw [encodeHead,R5ZStableBT.original_cols al next rfl,k,List.tail_cons,← k,R5ZPaste.node_cols]
  have j := R5ZStableBT.decode_encode (y:=y) rfl
  rw [eq] at j
  rw [j];exact ⟨g,al,eq⟩

theorem plain_price (p : Native x) (h : leaves (forests.read x).term ⊆ old n)
    (o : (book f).high.Pairwise (· < ·)) : Charged (table n f) (plain x) x := by
  have ready : R5ZTreeBT.Ready (plain x) := R5ZTreeBT.ready .nil p (by simp [plain])
  obtain ⟨z,rfl⟩ := p
  obtain ⟨a,k⟩ := Table.accepts_iff.mpr h
  have v := validity n
  have g := ChargeLabel.Valid.common v (forests_ok.read z).1 k
  have r : forests.Encoded (B.raw z) a := by
    apply (Across.change k).reverse.sub
    intro i y u
    obtain ⟨l,e⟩ := List.getElem?_eq_some_iff.mp ((Table.lookup v.order).mp u)
    rw [←e];simp [old,R5ZRaiseImageBT.labels]
  have y : forests.Encoded (B.raw z) (ChargeLabel.write (old n).length (.low (Cantor.parts a.term))) := by
    rw [Codec.Encoded,g.written];change Across _ (number (Cantor.parts a.term)) _
    rw [(Table.compressed v (forests_ok.read z).1 k).1.rebuild];exact r
  obtain ⟨u,w,b,_⟩ := forests_ok.place g le_rfl
  have m : Named.Matched forests B (table n f) (.tail (B.raw z)) (.low (Cantor.parts a.term)) :=
    ⟨.tail k,List.forall_mem_singleton.mpr ⟨_,rfl⟩⟩
  have back := Named.recover forests_ok m g v o le_rfl w
  rw [Codec.writeLayer,ChargeLabel.write_exact le_rfl,forests_ok.build_tag y] at w
  obtain rfl := B.inject (Option.some.inj w)
  exact ⟨ready,back,_,_,m,g,rfl,b⟩

theorem local_trace (s : Shape H) (h : supportLeaves H ⊆ old n)
    (o : (book f).high.Pairwise (· < ·)) : AtRoot (Charged (table n f)) H (decodeHead H) := by
  have p : Paired (Charged (table n f)) (lifted H).2 (values H) := by
    rw [s.layers,Paired,List.forall₂_map_left_iff]
    refine List.forall₂_iff_get.mpr ⟨rfl,fun _ i _ => ⟨?_,positive H _ (List.getElem_mem i)⟩⟩
    have m := List.getElem_mem i
    apply plain_price (s.standard _ (by rw [←values_eq];exact m)) _ o
    intro x j
    apply h
    exact Table.inside.mpr ⟨_,List.mem_map_of_mem m,j⟩
  obtain ⟨_,g,_,r⟩ := R5ZRaiseImageBT.safe_pack s.safe p
  obtain rfl := Option.some.inj (g.symm.trans (original s).1)
  exact r
end R5ZFrontBTGate

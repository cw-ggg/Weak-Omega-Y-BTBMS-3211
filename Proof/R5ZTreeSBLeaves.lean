import R5ZTreeSBNames

/-! 拆开普通支撑中的两种叶来源。所有等价均逐叶陈述，允许来源重合。 -/
set_option maxHeartbeats 1800000
namespace R5ZTreeSB
open BTBMS R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZTreeBT
open R5Z.Cantor (Named Codec leaves)
open R5Z.Cantor.Codec (forests)
variable {x d v : Forest} {vs ws : List Forest} {t : T}

theorem mem_directory : x ∈ forests.directory vs ↔
    ∃ v ∈ vs, x ∈ leaves (R5Z.Cantor.BT.cnf v).term := by
  change x ∈ R5Z.Cantor.Table.names (vs.map R5Z.Cantor.BT.cnf) ↔ _
  rw [R5Z.Cantor.Table.inside];simp

theorem dir_append : x ∈ forests.directory (vs ++ ws) ↔
    x ∈ forests.directory vs ∨ x ∈ forests.directory ws := by
  simp only [mem_directory,List.mem_append];grind

theorem dir_empty : x ∉ forests.directory [Tree.empty] := by
  simp [mem_directory,show leaves (R5Z.Cantor.BT.cnf .empty).term = [] by rfl]

theorem dir_tail (v : Forest) : x ∈ forests.directory (tailNames v) ↔ x ∈ forests.directory [v] := by
  rw [tailNames];split
  · next e => rw [e];exact iff_of_false (by rw [mem_directory];simp) dir_empty
  rfl

theorem dir_names (d : Forest) : forests.directory (names d) = supportLeaves d := by
  rw [support_exact];rfl

theorem packet_iff (a : Shape t) :
    x ∈ forests.directory ((unpack t).kids.flatMap names ++ tailNames (unpack t).val) ↔
    x ∈ forests.directory (Named.values t) ∨ ∃ h ∈ Named.heads t, x ∈ supportLeaves h := by
  induction a with
  | @tail v b =>
    change x ∈ forests.directory (tailNames v) ↔ x ∈ forests.directory [v] ∨ ∃ h ∈ ([] : List Forest), _
    rw [dir_tail];simp
  | @node h s t k a _ i j =>
    change x ∈ forests.directory (((join h (unpack s) :: (unpack t).kids).flatMap names) ++
      tailNames (unpack t).val) ↔ x ∈ forests.directory (Named.values s ++ Named.values t) ∨
      ∃ q ∈ h :: (Named.heads s ++ Named.heads t), x ∈ supportLeaves q
    rw [List.flatMap_cons,List.append_assoc,names_join k a.blocks,dir_append,dir_append,dir_names,
      i,j,dir_append]
    simp only [List.mem_cons,List.mem_append];grind

theorem support_iff (a : Supplied d) :
    x ∈ supportLeaves d ↔ x ∈ Codec.forests.directory (Named.values (tree d)) ∨
      ∃ h ∈ Named.heads (tree d), x ∈ supportLeaves h := by
  have y := data a
  have e := packet_iff (x:=x) y.shape
  rw [y.back] at e
  rw [← dir_names d,names_tree a,dir_append,dir_names,e,tree_eq a.1]
  change _ ↔ x ∈ forests.directory (Named.values (packet (layer d)) ++ [Tree.empty]) ∨
    ∃ h ∈ head d :: (Named.heads (packet (layer d)) ++ []), x ∈ supportLeaves h
  rw [dir_append,List.append_nil]
  simp only [List.mem_cons,dir_empty];grind
end R5ZTreeSB

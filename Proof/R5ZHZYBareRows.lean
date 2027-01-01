import R5ZHZYBareBridge
/-! 中间点每一次普通复制的根正是前一列。整支的每个新增列只有一处接缝。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZHZYBare
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5ZHZYCut
open R5PointAnchor (code child)
noncomputable section

def rootRow : ℕ → Row
  | 0 => []
  | n+1 => [(n,S)]

def bridgeRow (n i : ℕ) : Row := (n+i,d (n+i)) :: rootRow n

theorem donor (n : ℕ) : ∃ p, (code (A n)).columns = p ++ [physical n (rootRow n)] ∧
    p.length = n ∧ Good n (rootRow n) := by
  cases n with
  | zero =>
    refine ⟨[],?_,rfl,by simp [Good,rootRow]⟩
    rw [code,rawA,R5ZFullPairRank.array,R4Validity.enc_node];rfl
  | succ n =>
    refine ⟨_,by rw [code_succ,Expr.columns];rfl,len n,?_⟩
    intro z h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨Nat.lt_succ_self _,validS _⟩

theorem remain (n : ℕ) : survivors (rootRow n) (padRow n) = rootRow n := by
  cases n with
  | zero => simp [survivors,rootRow]
  | succ n =>
    unfold survivors
    change (rootRow (n+1)).drop (WordPrice.cursor [S] [d (n+1)]) = _
    simp [WordPrice.cursor,(dS (n+1)).not_gt,(dS (n+1)).ne']

theorem block_eq (n i : ℕ) : block n 1 (padRow n) (rootRow n) [] i =
    [physical (n+i+1) (bridgeRow n i)] := by
  simp [R5ZHZYCut.block,bridgeRow,padRow,shift,bump,Nat.add_assoc]

theorem bridge_rows (n k : ℕ) : (code (child (Q n) k)).columns = (code (A n)).columns ++
    (List.range k).map (fun i => physical (n+i+1) (bridgeRow n i)) := by
  obtain ⟨p,e,l,h⟩ := donor n
  have run := fs_blocks (L:=1) p [] e l rfl h (pad_read n).good k
  rw [←middle_code,←codeQ] at run
  rw [R5PointAnchor.next_code run,TBMSY.Band.list_columns,remain,List.range_eq_range']
  have eq (xs : List ℕ) : xs.flatMap (block n 1 (padRow n) (rootRow n) []) =
      xs.map (fun i => physical (n+i+1) (bridgeRow n i)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih => rw [List.flatMap_cons,block_eq,ih,List.map_cons];rfl
  rw [eq]

theorem bridge_size (n k : ℕ) : (code (child (Q n) k)).columns.length = n+1+k := by
  rw [bridge_rows,List.length_append,len,List.length_map,List.length_range]
end
end R5ZHZYBare

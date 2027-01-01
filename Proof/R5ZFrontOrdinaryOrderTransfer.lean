import R5ZFrontOrdinaryOrderMenu
/-! 单链三遍中必须发生保护写入才可能走到低接。由正反检查共用同一分解。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontOrdinaryOrder
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5Z.PhysBT
open R5Z.BT (lowColumn)
open R5ZStableInflate (BTree)
open R5ZStableBT (encodeHead decodeHead)
open R5ZTipOrder (Same ordinary forestLT)
open R5ZSelfPassBT (inflate deflate inverse checked_spec inflateHead head_in)
open R5ZFullBTPair (firstRow)
open R5ZSelfPacketBT (ReadBT readBT writeBT readBT_spec)
variable {i j n : ℕ} {a b c u v : Column} {J K X Y : Forest} {r s : List BTree}

abbrev original (i : ℕ) (u : Column) := forest [[],start i u]

def width (J : Forest) := (J.cols[2]?.getD []).length

def transfer (n : ℕ) : Plan := .thenDo (.cap 1) (.inside (.thenDo (.lift 0 1)
  (.thenDo (.cap n) (.thenDo (.inside (.lift 1 1)) (.turn 2)))))

theorem layout (e : inflate (original i u) = some J) :
    ∃ c, c <+: copy 0 (start i u) ∧ J = forest [[],firstRow i,c,lowColumn 2 c,
      copy 2 (copy 1 (copy 0 (start i u)))] := by
  simp only [inflate,Option.bind_eq_bind,Option.bind_eq_some_iff,checked_spec] at e
  obtain ⟨_,⟨a,_⟩,_,⟨b,_⟩,c,_⟩ := e
  obtain ⟨rfl,t⟩ := highest a
  rcases protected_rows t b with rfl|⟨w,k,rfl⟩
  · contradiction
  exact ⟨w,k,low_rows c⟩

theorem arranged (d : ∃ c, c <+: copy 0 (start i u) ∧ J = forest [[],firstRow i,c,
    lowColumn 2 c,copy 2 (copy 1 (copy 0 (start i u)))]) (w : width J = n) :
    ∃ R, J = forest ([]::R) ∧ Rows (transfer n) [start i u] R := by
  obtain ⟨c,k,rfl⟩ := d
  change c.length = n at w
  have l := List.prefix_iff_eq_take.mp k
  rw [w] at l;subst c
  exact ⟨_,rfl,.thenDo .cap (.inside (.thenDo .lift (.thenDo .cap (.thenDo (.inside .lift) .turn))))⟩

theorem three (e : inflate (original i u) = some J) (w : width J = n) :
    ∃ R, J = forest ([]::R) ∧ Rows (transfer n) [start i u] R := arranged (layout e) w

theorem fromInflate (e : inflate (original i u) = some J) (w : width J = n)
    (h : readBT J = some r) : Source (transfer n) (encodeHead (original i u)) r := by
  obtain ⟨R,rfl,a⟩ := three e w
  exact ⟨_,_,rfl,a,readBT_spec.mp h⟩

theorem fromDeflate {fuel : ℕ} (e : deflate J = some (original i u)) (w : width J = n)
    (h : writeBT fuel r = some J) (img : ∃ L, ReadBT L r) :
    Source (transfer n) (encodeHead (original i u)) r := by
  obtain ⟨R,rfl,a⟩ := three (inverse.mpr e) w
  exact candidate img h rfl a

theorem cross (x : inflate (original i u) = some J) (y : inflate (original j v) = some K)
    (e : i ≠ j) : Same (· < ·) (· < ·) (encodeHead (original i u)) (encodeHead (original j v)) J K := by
  obtain ⟨a,_,rfl⟩ := layout x;obtain ⟨b,_,rfl⟩ := layout y
  have neq : R5ZFullBTPair.pureH 1 i ≠ R5ZFullBTPair.pureH 1 j := by
    intro h
    have t := congrArg (fun H : Forest => H.cols.length) h
    simp [Tree.cols] at t;exact e t
  apply Same.linear <;> rw [original,original,enc_lt,root_lt,cons_lt,cons_lt] <;>
    simp [start,firstRow,List.cons_lt_cons_iff,toLex.injective.eq_iff,neq,Ne.symm neq]

/-- 首价相同才需核保护冠宽度。写出头无需实头、稳定或返回资格。 -/
theorem physical {fuel : ℕ} (img : ∃ L, ReadBT L r)
    (wr : writeBT fuel r = some J) (x : deflate J = some (original i u))
    (y : inflate (original j v) = some K) (rd : readBT K = some s)
    (w : i = j → width J = width K) :
    Same (· < ·) (forestLT ordinary) (encodeHead (original i u)) (encodeHead (original j v)) r s := by
  by_cases eq : i = j
  · exact dst (fromDeflate x (w eq) wr img) (fromInflate y rfl rd)
  have k := cross (inverse.mpr x) y eq
  have f := write_read img wr rd
  exact ⟨k.1.trans f.1,k.2.trans f.2⟩

open R5Z.HistRun R5Z.HistStart R5Z.BT

/-- 逆向履历恰好一次真变动。该时点旧体只有一列，故非空闭合物必须占全列。
    空保留段使保护首截也为空，从而从高根取出完整账单。 -/
theorem archived {t : Patch} {D : Forest}
    (run : execute [[]] (firstRow i) D = some [t])
    (atKey : history D (log 1 [t]) t.fee = forest [copy 0 (start i u)])
    (empty : t.kept = []) (copyRow : t.rest = [copy 1 (copy 0 (start i u))])
    (high : Above 1 t.fee 2 (copy 0 (start i u)))
    (low : R5ZSelfPassBT.pushLow (forest ([]::firstRow i::D.cols)) = some J)
    (rd : ReadBT J r) : Source (transfer (width J)) (encodeHead (original i u)) r := by
  obtain ⟨m,wr⟩ := written run t List.mem_cons_self
  have key : KeyOK 1 t.fee := menu_ok m
  have old : t.result 1 = forest [copy 0 (start i u)] := by
    change history D [(t.fee,t.result 1)] t.fee = _ at atKey
    rw [R5Z.History.history_take _ _ _ le_rfl] at atKey
    exact atKey
  have pre := t.starts 1
  rw [old] at pre
  have whole : t.new = forest [copy 0 (start i u)] := by
    apply R5Z.HistRun.cols_inj
    apply pre.eq_of_length
    exact le_antisymm pre.length_le (List.length_pos_iff.mpr wr.present)
  obtain ⟨g,x,y,cut⟩ := wr.cover
  change g.x = 1 at x
  rw [empty,whole] at cut
  have high' : Above g.x g.s g.start.z (copy 0 (start i u)) := by
    change Above g.x g.s (g.x+1) _;rw [x,y];exact high
  have hit := (R5Z.HistGrowth.zero_cut g high' []).mp
    (le_antisymm (Closes.ext cut) (empty_le_D3 _))
  change bill g.x g.s <+: priceRow (g.x+1) _ at hit
  rw [x,y] at hit
  have shape := wr.read.layout
  rw [R5Z.HistRun.first run,empty,copyRow,List.nil_append] at shape
  rw [shape] at low
  obtain ⟨R,h,a⟩ := arranged (J:=J) (i:=i) (u:=u) ⟨_,paid key hit,low_rows low⟩ rfl
  exact ⟨_,R,rfl,a,h ▸ rd⟩

end R5ZFrontOrdinaryOrder

import R5ZFrontFreshLow
import R5ZFrontFreshProject

/-! 回读保留水平表及递归附件内的非空列。只使用实际成功的操作。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontFresh
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5ZStableProtectBT (LowPre Unwrap match_slot)
variable {A P R T U : Stack} {a b l : Column} {z n p : ℕ} {F G H J K V : Forest}

theorem form_append : Formed (forest (P ++ R)) ↔ Formed (forest P) ∧ Formed (forest R) := by
  constructor
  · intro h
    exact ⟨Protect.shorter_formed h (fun _ m => List.mem_append_left _ m),
      Protect.shorter_formed h (fun _ m => List.mem_append_right _ m)⟩
  rintro ⟨⟨u,v⟩,⟨x,y⟩⟩
  exact .node (fun _ m => (List.mem_append.mp m).elim (u _) (x _))
    (fun _ m => (List.mem_append.mp m).elim (v _) (y _))

theorem form_cons : Formed (forest (a::R)) ↔
    a ≠ [] ∧ (∀ e ∈ a, Formed e.2) ∧ Formed (forest R) := by
  refine ⟨?_,fun ⟨m,y,h⟩ => Protect.formed_cons m y h⟩
  rintro ⟨u,v⟩
  exact ⟨u _ (.head _),v _ (.head _),.node (fun _ m => u _ (.tail _ m)) (fun _ m => v _ (.tail _ m))⟩

theorem form_split : Formed (forest (P ++ (shift z P.length F).cols)) ↔ Formed (forest P) ∧ Formed F := by
  rw [form_append,unpack]
  exact and_congr Iff.rfl ⟨formed_back,shifted_formed _ _⟩

theorem form_chain (z : ℕ) (v : ∀ e ∈ a, Formed e.2) : Formed (forest (closeLevel z a)) := by
  refine .node ?_ ?_
  · intro c m
    obtain ⟨i,k⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨_,h⟩ := chain_step k
    have g := next_public h
    rintro rfl;simp [BT.g,rest,priceRow] at g
  rintro c m ⟨p,H⟩ y
  obtain ⟨i,k⟩ := List.mem_iff_getElem?.mp m
  rcases chain_height k y with ⟨_,_,b,rfl⟩|⟨q,j,_,_,e⟩
  · exact shifted_formed _ _ (v _ b)
  have eq : H = mount (z+(i+1)) (floorFee j q) := by
    rw [←e];exact ((mount_relative _ 0 H).trans (shift_zero _ H)).symm
  rw [eq];exact Protect.floor_formed _ _ _

theorem form_horizontal (h : Horizontal A P a G) (f : Formed (forest (P ++ [a]))) : Formed G := by
  cases h with
  | off => exact f
  | on =>
    rw [PhysBT.complete]
    exact form_append.mpr ⟨f,form_chain _ (form_cons.mp (form_append.mp f).2).2.1⟩

theorem form_close (h : Closes A F G) (f : Formed F) : Formed G := by
  induction h with
  | empty => exact f
  | flat _ u => exact form_horizontal u f
  | deep _ _ u ih =>
    obtain ⟨a,b,c⟩ := bit_formed.mp f
    exact form_horizontal u (bit_formed.mpr ⟨a,b,ih c⟩)

theorem form_write {t : Patch} (r : Write A b t) (f : Formed t.before) : Formed (t.result A.length) := by
  have g := form_close r.close (project_form _ (r.read.formed f))
  rw [← unpack t.before,r.tail,form_split] at f
  exact form_split.mpr ⟨by rw [unpack];exact g,f.2⟩

theorem exec_table {M : Menu} {L : List Patch} (e : exec A b M F = some L) (f : Formed F)
    (h : Table (A.length+1) F.cols) : Formed (finalBody A.length F L) ∧
    Table (A.length+1) (finalBody A.length F L).cols ∧
    ∀ t ∈ L, Write A b t ∧ Table (A.length+1) t.before.cols ∧ Table (A.length+1+1) t.read.cols := by
  induction M generalizing F L with
  | nil => obtain rfl := (Option.some.inj e).symm;exact ⟨f,h,by simp⟩
  | cons s M ih =>
    rcases exec_cons e with ⟨_,g⟩|⟨t,T,rfl,k,g⟩
    · exact ih g f h
    obtain ⟨rfl,_,r⟩ := tick_write k
    obtain ⟨v,out,each⟩ := ih g (form_write r f) (write_table r f h)
    refine ⟨v,out,?_⟩
    intro u m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨r,h,read_table r h⟩
    exact each _ m

theorem source_each {L : List Patch} (e : execute [] [] F = some L) (f : Formed F)
    (h : Table 1 F.cols) : ∀ t ∈ L, R5ZFrontBTWindow.fromRow t = true := by
  intro t m
  obtain ⟨r,_,v⟩ := (exec_table e f h).2.2 t m
  exact (R5ZFrontBTWindow.from_row r).mpr v.first

theorem form_unwrap {v : Bool} (action : Unwrap z a v R T) (h : Formed (forest R)) : Formed (forest T) := by
  unfold Unwrap at action
  split at action
  · rename_i hit
    dsimp only at action
    split at action
    · rwa [action]
    obtain ⟨P,W,j,y,rfl⟩ := action
    obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp hit
    have tail := (form_cons.mp h).2.2
    refine form_split.mpr ⟨formed_back (w:=z) (d:=1) (Protect.shorter_formed tail ?_),?_⟩
    · rw [j];exact (read_high _ _ _ _).1.subset
    split at y
    · rw [List.tail_cons] at y
      rw [y,form_append,unpack] at tail
      exact formed_back tail.2
    rw [y];exact h
  rwa [action.2]

theorem form_low (r : LowPre A R T) (f : Formed (forest R)) : Formed (forest T) := by
  induction r with
  | nil => exact f
  | @cons A R T U b c action e _ _ ih it =>
    obtain ⟨ne,ok,t⟩ := form_cons.mp f
    refine form_cons.mpr ⟨fun q => ne (List.map_eq_nil_iff.mp (e.trans (by rw [q];rfl))),?_,it ?_⟩
    · rintro ⟨p,K⟩ m
      obtain ⟨i,k⟩ := List.mem_iff_getElem?.mp m
      obtain ⟨H,g⟩ := match_slot e.symm k
      have a := ih i p K H g k
      rw [unpack,unpack] at a
      exact a (ok _ (List.mem_of_getElem? g))
    rcases action with ⟨_,rfl⟩|⟨_,_,a⟩
    · exact t
    exact form_unwrap a t

end R5ZFrontFresh

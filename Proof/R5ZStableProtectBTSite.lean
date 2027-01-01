import R5ZStableProtectBTLedger
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

abbrev Step := Stack → Column → Stack → Stack → Prop

def AtRoot (moveBody : Stack → Column → Forest → Forest → Prop) (A : Stack) (b : Column) (R T : Stack) :=
  let D := PhysBT.body A.length R
  (¬ Public (A ++ [b]) A.length ∧ T = R) ∨
  (Public (A ++ [b]) A.length ∧ ∃ J F, moveBody A b D J ∧
    R = D.cols ++ (shift (A.length+1) D.cols.length F).cols ∧
    T = J.cols ++ (shift (A.length+1) J.cols.length F).cols)

def ReadGuard : Step := AtRoot (fun A b D J => ∃ L, execute A b D = some L ∧ J = finalBody A.length D L)

def PutGuard : Step := AtRoot (fun A b D J => Descend A b D (menu A.length D) J)

def Single (r : Step) := ∀ {A b R T U}, r A b R T → r A b R U → T = U

theorem root_single {r : Stack → Column → Forest → Forest → Prop}
    (h : ∀ {A b D E F}, r A b D E → r A b D F → E = F) : Single (AtRoot r) := by
  rintro A b R T U (⟨off,rfl⟩|⟨on,J,F,f,e,rfl⟩) (⟨off',rfl⟩|⟨on',K,G,g,i,rfl⟩)
  · rfl
  · contradiction
  · contradiction
  rw [h f g,shift_inj _ _ (cols_inj (List.append_cancel_left (e.symm.trans i)))]

theorem read_single : Single ReadGuard := by
  apply root_single
  rintro _ _ _ _ _ ⟨_,e,rfl⟩ ⟨_,g,rfl⟩;rw [Option.some.inj (e.symm.trans g)]

theorem put_single : Single PutGuard := root_single (fun u v => descend_unique u v)

theorem body_twice (x : ℕ) (T : Stack) : PhysBT.body x (PhysBT.body x T).cols = PhysBT.body x T := by
  exact segmentSmall le_rfl T

def VisitCheck (A : Stack) (b : Column) (D : Forest) :=
  SurfaceRows A b D ∧ ∀ L, execute A b D = some L → Checks A b D L

theorem site (rows : RowsOK A (forest (b::R))) (pub : Public (A ++ [b]) A.length)
    (check : VisitCheck A b (PhysBT.body A.length R)) :
    let D := PhysBT.body A.length R
    ∃! L, execute A b D = some L ∧ Finished A b D L ∧ Versions A b D L ∧
      ∃! T, ReadGuard A b R T ∧ PutGuard A b T R ∧ RowsOK (A ++ [b]) (forest T) ∧
        PhysBT.body A.length T = finalBody A.length D L := by
  obtain ⟨st,en,store,_⟩ := rows.enter pub
  have tab := exact_rows st.host st.entry.fit check.1
  obtain ⟨L,⟨e,f,y,F,⟨split,ok,back⟩,_⟩,_⟩ := visit_versions rows pub tab
  have rank := rows.inside.legal.2.2
  rw [List.length_append,List.length_singleton] at rank
  have ph := HistLocal.physical st en rank store e
  have g := local_rebuild st.host ph e (by
    intro s m
    have k := (check.1 s m [] _ A b (List.nil_append _).symm (List.append_nil _) pub).2
    rw [body_twice] at k;exact k) (check.2 L e)
  let T := (finalBody A.length (PhysBT.body A.length R) L).cols ++
    (shift (A.length+1) (finalBody A.length (PhysBT.body A.length R) L).cols.length F).cols
  have a : ReadGuard A b R T := .inr ⟨pub,_,F,⟨L,e,rfl⟩,split,rfl⟩
  refine ⟨L,⟨e,f,y,T,⟨a,?_,ok,back⟩,fun _ v => read_single v.1 a⟩,fun _ v => Option.some.inj (v.1.symm.trans e)⟩
  right;refine ⟨pub,PhysBT.body A.length R,F,?_,?_,split⟩
  · rw [back];exact (g _).mpr rfl
  rw [back]

/-- 由一次实际读入扩展 ScanTo。连非公用跳过也唯一。 -/
theorem next_guard (first : RowsOK A (forest R)) (tr : ScanTo A R B (c::T))
    (check : Public (B ++ [c]) B.length → VisitCheck B c (PhysBT.body B.length T)) :
    ∃! V, ReadGuard B c T V ∧ PutGuard B c V T ∧ ScanTo A R (B ++ [c]) V := by
  by_cases pub : Public (B ++ [c]) B.length
  · obtain ⟨_,⟨_,_,_,V,⟨a,f,_,_⟩,_⟩,_⟩ := site (scan_rows first tr) pub (check pub)
    refine ⟨V,⟨a,f,?_⟩,fun _ v => read_single v.1 a⟩
    obtain ⟨_,_,_,⟨_,e,rfl⟩,split,rfl⟩ := a.resolve_left (fun t => t.1 pub)
    exact .apply tr pub e split
  exact ⟨T,⟨.inl ⟨pub,rfl⟩,.inl ⟨pub,rfl⟩,.pass tr pub⟩,fun _ v => read_single v.1 (.inl ⟨pub,rfl⟩)⟩
end R5ZStableProtectBT
